use generic_array::{
	ArrayLength,
	GenericArray,
	sequence::{GenericSequence as _, Remove, Shorten},
	typenum::{
		Prod,
		Sum,
		U1, U2, U3, U4, U14,
	},
};

use crate::{
	extract_bits32,
	HandMeld,
	KanKouToiTile,
	NumberTile,
	ScorableHandMeld, ScorableHandPair, ScorableHandRegularPair, ScorableHandRegularPairTag, ScorableHandRegularWait, ShunTile,
	Tile, Tile27Set, Tile34MultiSet, Tile34Set, Tile37CountedMultiSet, Tile37MultiSet, Tile37Set, Tile37SetIntoIter, TsumoOrRon,
};

#[derive(Copy, Debug)]
struct Meld<M> {
	len: u8,
	ms: [core::mem::MaybeUninit<M>; 4],
}

#[expect(clippy::expl_impl_clone_on_copy)] // TODO(rustup): Replace with `#[derive_const(Clone)]` when `[T; N]: [const] Clone`
const impl<M> Clone for Meld<M>
where
	M: Copy,
{
	fn clone(&self) -> Self {
		*self
	}
}

#[derive(Copy, Debug)]
#[derive_const(Clone)]
#[repr(u8)]
#[expect(
	clippy::eq_op,
	unused, // Constructed via `transmute`
)]
enum Honor {
	E = t!(E) as u8 - t!(E) as u8,
	S = t!(S) as u8 - t!(E) as u8,
	W = t!(W) as u8 - t!(E) as u8,
	N = t!(N) as u8 - t!(E) as u8,
	P = t!(Wh) as u8 - t!(E) as u8,
	F = t!(G) as u8 - t!(E) as u8,
	C = t!(R) as u8 - t!(E) as u8,
}

#[derive(Copy, Debug)]
#[derive_const(Clone)]
struct LookupHonors {
	pair: Option<Honor>,
	// Every third bit corresponds to an honor tile offset.
	//
	// Micro-optimization: Extracting and packing the bits into a u8 generates worse assembly.
	ankous: u32,
}

impl LookupHonors {
	const BIT_MASK: u32 = ((0b1 << (3 * 7)) - 1) / 7;

	fn new(key: u32) -> Option<Self> {
		let b0 = key & Self::BIT_MASK;
		let b1 = (key >> 1) & Self::BIT_MASK;
		let b2 = (key >> 2) & Self::BIT_MASK;

		let eq1 = !b1 & b0;
		let eq4 = b2;
		if eq1 | eq4 != 0 {
			return None;
		}

		let eq2 = b1 & !b0;
		let pair =
			if let Some(offset) = eq2.lowest_one() {
				if !eq2.is_power_of_two() {
					return None;
				}

				#[expect(clippy::cast_possible_truncation)]
				let h = ((offset / 3) as u8) << 2;
				Some(unsafe { core::mem::transmute::<u8, Honor>(h) })
			}
			else {
				None
			};

		let ankous = b1 & b0;

		Some(Self { pair, ankous })
	}

	fn waits(key: u32) -> u32 {
		let b0 = key & Self::BIT_MASK;
		let b1 = (key >> 1) & Self::BIT_MASK;
		let b2 = (key >> 2) & Self::BIT_MASK;
		let eq1 = !b1 & b0;
		let eq2 = b1 & !b0;
		let eq4 = b2;

		// If there is even a single tile with count 4, then the hand is not in tenpai so there are no waits.
		// Otherwise, the wait is either a tile with count 1 (that could become a toitsu) or a tile with count 2 (that could become a koutsu).
		let waits =
			if eq4 != 0 {
				return 0;
			}
			else if eq2.count_ones() <= 2 && eq1 == 0 {
				eq2
			}
			else if eq1.is_power_of_two() && eq2 == 0 {
				eq1
			}
			else {
				return 0;
			};

		extract_bits32::<0, 1, 3, 7>(waits)
	}
}

#[derive(Copy, Debug)]
#[derive_const(Clone)]
#[repr(u8)]
#[expect(clippy::eq_op)]
enum NumberMeld {
	/// Ankou 111 / Pair 11
	K1 = t!(1m) as u8 - t!(1m) as u8,
	/// Ankou 222 / Pair 22
	K2 = t!(2m) as u8 - t!(1m) as u8,
	/// Ankou 333 / Pair 33
	K3 = t!(3m) as u8 - t!(1m) as u8,
	/// Ankou 444 / Pair 44
	K4 = t!(4m) as u8 - t!(1m) as u8,
	/// Ankou 555 / Pair 55
	K5 = t!(5m) as u8 - t!(1m) as u8,
	/// Ankou 666 / Pair 66
	K6 = t!(6m) as u8 - t!(1m) as u8,
	/// Ankou 777 / Pair 77
	K7 = t!(7m) as u8 - t!(1m) as u8,
	/// Ankou 888 / Pair 88
	K8 = t!(8m) as u8 - t!(1m) as u8,
	/// Ankou 999 / Pair 99
	K9 = t!(9m) as u8 - t!(1m) as u8,

	/// Anjun 123
	S1 = (t!(1m) as u8 - t!(1m) as u8) | (1 << 7),
	/// Anjun 234
	S2 = (t!(2m) as u8 - t!(1m) as u8) | (1 << 7),
	/// Anjun 345
	S3 = (t!(3m) as u8 - t!(1m) as u8) | (1 << 7),
	/// Anjun 456
	S4 = (t!(4m) as u8 - t!(1m) as u8) | (1 << 7),
	/// Anjun 567
	S5 = (t!(5m) as u8 - t!(1m) as u8) | (1 << 7),
	/// Anjun 678
	S6 = (t!(6m) as u8 - t!(1m) as u8) | (1 << 7),
	/// Anjun 789
	S7 = (t!(7m) as u8 - t!(1m) as u8) | (1 << 7),
}

/// The offset from the base tile for honor melds / pair. This is `0`, because the base tile for honor melds / pair is the actual honor tile.
/// See the comment on the `Lookup::meld_ptr` field.
static HONOR_MELD: NumberMeld = NumberMeld::K1;

mod numbers;

pub(crate) struct Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	has_more: bool,
	// The first NM elements are melds, and the NM + 1'th element is the pair.
	//
	// Honor melds / pair are stored as `meld_ptr` == `&HONOR_MELD` (which has value 0) and `meld_base` == the honor tile.
	// This way, `meld_ptr` holds offsets from `meld_base` to the real meld / pair representative tile regardless of whether it's a number or honor meld / pair.
	//
	// Based on the number of tiles being used for the lookup, the lookup will overwrite some of the elements and leave the remaining untouched.
	meld_ptr: GenericArray<*const NumberMeld, Sum<NM, U1>>,
	meld_base: GenericArray<Tile, Sum<NM, U1>>,
	// Maps each `meld_ptr` element to the index of its source decomposition parameters in `meld_source_len` and `meld_source_i`.
	meld_source: GenericArray<u8, Sum<NM, U1>>,
	meld_source_len: GenericArray<u8, Sum<NM, U1>>,
	meld_source_i: GenericArray<u8, Sum<NM, U1>>,
	reds: [u8; 3],
}

impl<NM> Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength> + core::ops::Mul<U3, Output: core::ops::Add<U2>>,
{
	pub(crate) fn new(ts: &Tile37CountedMultiSet<Sum<Prod<NM, U3>, U2>>) -> Self {
		unsafe { Self::new_unchecked(ts.as_ref()) }
	}

	/// # Safety
	///
	/// `ts` must contain `3 * N + 2` tiles where `N <= NM`.
	pub(crate) unsafe fn new_unchecked(ts: &Tile37MultiSet) -> Self {
		// Common implementation independent of `NM` to combat monomorphization bloat.
		fn inner(
			ts: &Tile37MultiSet,
			meld_ptr: &mut [*const NumberMeld],
			meld_base: &mut [Tile],
			meld_source: &mut [u8],
			meld_source_len: &mut [u8],
			reds: &mut [u8; 3],
		) -> bool {
			unsafe { core::hint::assert_unchecked(meld_ptr.len() == meld_base.len()); }
			unsafe { core::hint::assert_unchecked(meld_ptr.len() == meld_source.len()); }
			unsafe { core::hint::assert_unchecked(meld_ptr.len() == meld_source_len.len()); }

			let Some((pair_ptr, meld_ptr)) = meld_ptr.split_last_mut() else { return false; };
			let Some((pair_base, meld_base)) = meld_base.split_last_mut() else { return false; };
			let Some((pair_source, meld_source)) = meld_source.split_last_mut() else { return false; };

			*reds = t![0m, 0p, 0s].map(|t| ts.get(t));

			let ts = Tile34MultiSet::from(ts.clone());
			let man = ts.man();
			let pin = ts.pin();
			let sou = ts.sou();
			let ji = ts.ji();

			let mut meld_source_slots = meld_source_len.iter_mut().enumerate().rev();
			let mut meld_slots = meld_ptr.iter_mut().zip(meld_base).zip(meld_source);

			// If any lookup failed, then the hand as a whole cannot be decomposed, so we can just terminate early.
			let Some(ji) = LookupHonors::new(ji.0) else { return false; };
			let mut has_pair =
				if let Some(h) = ji.pair {
					let pair_representative = t!(E) as u8 + h as u8;
					*pair_base = unsafe { core::mem::transmute::<u8, Tile>(pair_representative) };
					true
				}
				else {
					false
				};
			for ((key, len), base) in [(man, tn!(1m)), (pin, tn!(1p)), (sou, tn!(1s))] {
				if len % 3 == 1 {
					return false;
				}
				for (start, decomposition) in numbers::lookup(key) {
					let Some((pair, melds)) = decomposition.first() else { return false; };

					let base = base as u8 + (start << 2);
					let base = unsafe { core::mem::transmute::<u8, NumberTile>(base) };

					// More decompositions than meld source slots means this hand as a whole cannot have a valid decomposition.
					let Some((meld_source_i, slot_meld_source_len)) = meld_source_slots.next() else { return false; };

					#[expect(clippy::cast_possible_truncation)]
					{
						*slot_meld_source_len = decomposition.len() as u8;
					}

					if let Some(pair) = pair {
						// All elements of each slice have the same shape. Eg if the first element is `(Some(_), m2(..))`,
						// then the other elements will also be `(Some(_), m2(..))`. This means that if we find one combination of elements
						// that produces zero or more than two pairs, then every combination will also do that, so we can just terminate early.
						if core::mem::replace(&mut has_pair, true) {
							return false;
						}

						// This is equivalent to `*pair_ptr = pair;`, but miri complains that that pointer's provenance is limited to `pair`,
						// whereas we want to use the pointer to walk through all elements of `decomposition`.
						// So we need to retain the original provenance of `decomposition` by dealing only with pointers throughout.
						let offset = unsafe { core::ptr::from_ref(pair).byte_offset_from(decomposition.as_ptr()) };
						*pair_ptr = <*const (Option<NumberMeld>, Meld<NumberMeld>)>::cast::<NumberMeld>(decomposition.as_ptr().wrapping_byte_offset(offset));

						*pair_base = base.into();

						#[expect(clippy::cast_possible_truncation)]
						{
							*pair_source = meld_source_i as u8;
						}
					}

					let ms = unsafe { core::ptr::addr_of!((*decomposition.as_ptr()).1.ms) };
					let melds_len = usize::from(melds.len);
					unsafe { core::hint::assert_unchecked(melds_len <= melds.ms.len()); }
					for i in 0..melds_len {
						// More melds than meld slots means this hand cannot have a valid decomposition.
						let Some(((slot_meld_ptr, slot_meld_base), slot_meld_source)) = meld_slots.next() else { return false; };

						// This is equivalent to `*slot_meld_ptr = unsafe { (*ms)[i].assume_init_ref() };`, but miri complains that that pointer's provenance is limited to `ms[i]`,
						// whereas we want to use the pointer to walk through all elements of `decomposition`.
						// So we need to retain the original provenance of `decomposition` by dealing only with pointers throughout.
						*slot_meld_ptr = unsafe { <*const core::mem::MaybeUninit<NumberMeld>>::cast::<NumberMeld>(&raw const (*ms)[i]) };

						*slot_meld_base = base.into();

						#[expect(clippy::cast_possible_truncation)]
						{
							*slot_meld_source = meld_source_i as u8;
						}
					}
				}
			}

			let mut ji_ankous = ji.ankous;
			while let Some(offset) = ji_ankous.lowest_one() {
				ji_ankous &= !(0b1 << offset);

				// More melds than slots means this hand as a whole cannot have a valid decomposition.
				let Some(((_, slot_base), _)) = meld_slots.next() else { return false; };

				#[expect(clippy::cast_possible_truncation)]
				let base = t!(E) as u8 + (((offset / 3) as u8) << 2);
				*slot_base = unsafe { core::mem::transmute::<u8, Tile>(base) };
			}

			has_pair
		}

		let mut result = Self::default();
		result.has_more = inner(ts, &mut result.meld_ptr, &mut result.meld_base, &mut result.meld_source, &mut result.meld_source_len, &mut result.reds);
		result
	}
}

impl<NM> Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength> + ArrayLength,
{
	fn next_into(&mut self, out_ms: &mut [ScorableHandMeld]) -> Option<ScorableHandPair> {
		fn inner<const NM_: usize, const NM_PLUS_ONE: usize>(
			self_has_more: &mut bool,
			self_meld_ptr: &mut [*const NumberMeld; NM_PLUS_ONE],
			self_meld_base: &[Tile; NM_PLUS_ONE],
			self_meld_source: &[u8; NM_PLUS_ONE],
			self_meld_source_len: &[u8; NM_PLUS_ONE],
			self_meld_source_i: &mut [u8; NM_PLUS_ONE],
		) -> ([ScorableHandMeld; NM_], ScorableHandPair) {
			const { assert!(NM_PLUS_ONE == NM_ + 1); }

			let meld_ptr = core::simd::Simd::from_array(*self_meld_ptr);
			let meld_ptr = core::simd::ptr::SimdConstPtr::cast::<u8>(meld_ptr);
			let melds_and_pair = unsafe { core::simd::Simd::gather_ptr(meld_ptr) };

			let meld_base = unsafe { &*<*const [Tile; NM_PLUS_ONE]>::cast::<[u8; NM_PLUS_ONE]>(self_meld_base) };
			let tiles = core::simd::Simd::from_array(*meld_base) + (melds_and_pair & core::simd::Simd::splat(!(0b1 << 7)));

			let pair = {
				let pair_representative = unsafe { core::mem::transmute::<u8, KanKouToiTile>(tiles[NM_]) };
				ScorableHandPair(pair_representative)
			};

			let melds = {
				// 0b00______ => Ankou (2)
				// 0b10______ => Anjun (4)
				let melds = melds_and_pair.extract::<0, NM_>();
				let ds = (melds >> core::simd::Simd::splat(6)) + core::simd::Simd::splat(2);
				let (lo, hi) = ds.interleave(tiles.extract::<0, NM_>());
				let melds = [lo.to_array(), hi.to_array()];
				unsafe { core::mem::transmute_copy::<[[u8; NM_]; 2], [ScorableHandMeld; NM_]>(&melds) }
			};

			let meld_ptr_offset = cfg_select! {
				// TODO(rustup): Use `core::simd` once `Mask` stops sucking on RISC-V.
				all(target_arch = "riscv64", target_feature = "v") => unsafe {
					let to_increment: isize;
					let mut meld_ptr_offset = core::simd::Simd::<i8, NM_PLUS_ONE>::splat(0);
					let meld_ptr_offset_raw: u64;

					core::arch::asm!(
						"vsetivli zero, {nm_plus_one}, e8, m1, ta, ma",
						// let meld_source_i_previous /* : v8:v8 */ = core::simd::Simd::from_array(*self_meld_source_i);
						"vle8.v v8, ({meld_source_i})",
						// let meld_source_len /* : v9:v9 */ = core::simd::Simd::from_array(*self_meld_source_len);
						"vle8.v v9, ({meld_source_len})",
						// let meld_source_i_plus_one /* : v10:v10 */ = meld_source_i_previous + core::simd::Simd::splat(1);
						"vadd.vi v10, v8, 1",
						// let to_increment /* : v1:v1 */ = core::simd::cmp::SimdPartialOrd::simd_lt(meld_source_i_plus_one, meld_source_len);
						"vmsltu.vv v1, v10, v9",
						// if let Some(to_increment) = to_increment.first_set() {
						"vfirst.m {to_increment}, v1",
						"bltz {to_increment}, 1f",
						//     let to_increment = 0b1_u64 << to_increment;
						//     let to_reset /* : v0:v0 */ = core::simd::Mask::<i8, { NM + 1 }>::from_bitmask(to_increment - 1);
						"vmsbf.m v0, v1",
						//     let meld_source_i = core::simd::num::SimdUint::cast::<i8>(meld_source_i_previous);
						//     let meld_ptr_offset /* : v9:v9 */ = core::simd::Select::Select(to_reset, -core::simd::num::SimdUint::cast::<i8>(meld_source_i), core::simd::Simd::splat(0));
						"vrsub.vi v9, v8, 0",
						"vmv.v.i v10, 0",
						"vmerge.vvm v9, v10, v9, v0",
						//     let to_increment /* : v0:v0 */ = core::simd::Mask::<i8, { NM + 1 }>::from_bitmask(to_increment);
						"vmsof.m v0, v1",
						//     let meld_ptr_offset /* : v9:v9 */ = core::simd::Select::select(to_increment, core::simd::Simd::splat(1), meld_ptr_offset);
						"vmerge.vim v9, v9, 1, v0",
						//     let meld_source_i /* : v8:v8 */ = core::num::SimdInt::cast::<u8>(core::simd::num::SimdUint::cast::<i8>(meld_source_i) + meld_ptr_offset);
						"vadd.vv v8, v8, v9",
						//     *self_meld_source_i = meld_source_i.to_array();
						"vse8.v v8, ({meld_source_i})",
						//     let meld_source /* : v10:v10 */ = core::simd::Simd::from_array(*self_meld_source);
						"vle8.v v10, ({meld_source})",
						//     let meld_ptr_offset = core::simd::num::SimdInt::cast::<u8>(meld_ptr_offset);
						//     let meld_ptr_offset /* :v8:v8 */ = meld_ptr_offset.swizzle_dyn(meld_source);
						"vrgather.vv v8, v9, v10",
						"vsetivli zero, 1, e64, m1, ta, ma",
						"vmv.x.s {meld_ptr_offset_raw}, v8",
						// }
						"1:",

						nm_plus_one = const NM_ + 1,
						meld_source_i = in(reg) self_meld_source_i.as_mut_ptr(),
						meld_source_len = in(reg) self_meld_source_len.as_ptr(),
						to_increment = out(reg) to_increment,
						meld_source = in(reg) self_meld_source.as_ptr(),
						meld_ptr_offset_raw = lateout(reg) meld_ptr_offset_raw,
						out("v0") _,
						out("v1") _,
						out("v8") _,
						out("v9") _,
						out("v10") _,
						options(nostack),
					);

					if to_increment < 0 {
						*self_has_more = false;
					}

					let meld_ptr_offset_raw = &meld_ptr_offset_raw.to_le_bytes().map(u8::cast_signed)[..meld_ptr_offset.len()];
					meld_ptr_offset.as_mut_array().copy_from_slice(meld_ptr_offset_raw);
					meld_ptr_offset
				},

				_ => {{
					let meld_source_i_previous = core::simd::Simd::from_array(*self_meld_source_i);
					let meld_source_i_plus_one = meld_source_i_previous + core::simd::Simd::splat(1);
					let meld_source_len = core::simd::Simd::from_array(*self_meld_source_len);
					let to_increment = core::simd::cmp::SimdPartialOrd::simd_lt(meld_source_i_plus_one, meld_source_len);
					if let Some(to_increment) = to_increment.first_set() {
						#[expect(clippy::cast_possible_truncation)]
						let id = core::simd::Simd::from_array(core::array::from_fn(|i| i as i8));

						#[expect(clippy::cast_possible_truncation)]
						let to_increment = core::simd::Simd::splat(to_increment as i8);

						let to_reset = core::simd::cmp::SimdPartialOrd::simd_lt(id, to_increment);
						let meld_source_i = core::simd::num::SimdUint::cast::<i8>(meld_source_i_previous);
						let meld_ptr_offset = core::simd::Select::select(to_reset, -meld_source_i, core::simd::Simd::splat(0));

						let to_increment = core::simd::cmp::SimdPartialEq::simd_eq(id, to_increment);
						let meld_ptr_offset = core::simd::Select::select(to_increment, core::simd::Simd::splat(1), meld_ptr_offset);
						let meld_source_i = core::simd::num::SimdInt::cast::<u8>(meld_source_i + meld_ptr_offset);

						*self_meld_source_i = meld_source_i.to_array();

						let meld_source = core::simd::Simd::from_array(*self_meld_source);
						let meld_ptr_offset = core::simd::num::SimdInt::cast::<u8>(meld_ptr_offset);
						let meld_ptr_offset = meld_ptr_offset.swizzle_dyn(meld_source);
						core::simd::num::SimdUint::cast::<i8>(meld_ptr_offset)
					}
					else {
						*self_has_more = false;
						core::simd::Simd::splat(0_i8)
					}
				}},
			};

			if *self_has_more {
				let meld_ptr_offset = core::simd::num::SimdInt::cast::<isize>(meld_ptr_offset);
				let stride = core::mem::size_of::<(Option<NumberMeld>, Meld<NumberMeld>)>().cast_signed();
				let meld_ptr_offset = meld_ptr_offset * core::simd::Simd::splat(stride);

				let meld_ptr = core::simd::ptr::SimdConstPtr::wrapping_offset(meld_ptr, meld_ptr_offset);
				let meld_ptr = core::simd::ptr::SimdConstPtr::cast::<NumberMeld>(meld_ptr);
				*self_meld_ptr = meld_ptr.to_array();
			}

			(melds, pair)
		}

		if !self.has_more {
			return None;
		}

		// To work around being unable to create `Simd<_, NM::USIZE>` etc, we monomorphize the impl for `NM = 1..=4`
		// (`NM_PLUS_ONE = 2..=5`) and dispatch to the right one. The correct `match` arm is chosen at compile time
		// and the rest are dropped, so this becomes static dispatch with no overhead.

		macro_rules! static_dispatch_inner {
			($(( $nm:literal $nm_plus_one:literal ))*) => {{
				const { assert!((1..=4).contains(&NM::USIZE)); }
				match NM::USIZE {
					$(
						$nm => {
							let self_meld_ptr = unsafe { &mut *<*mut GenericArray<*const NumberMeld, Sum<NM, U1>>>::cast::<[*const NumberMeld; $nm_plus_one]>(&mut self.meld_ptr) };
							let self_meld_base = unsafe { &*<*const GenericArray<Tile, Sum<NM, U1>>>::cast::<[Tile; $nm_plus_one]>(&self.meld_base) };
							let self_meld_source = unsafe { &*<*const GenericArray<u8, Sum<NM, U1>>>::cast::<[u8; $nm_plus_one]>(&self.meld_source) };
							let self_meld_source_len = unsafe { &*<*const GenericArray<u8, Sum<NM, U1>>>::cast::<[u8; $nm_plus_one]>(&self.meld_source_len) };
							let self_meld_source_i = unsafe { &mut *<*mut GenericArray<u8, Sum<NM, U1>>>::cast::<[u8; $nm_plus_one]>(&mut self.meld_source_i) };
							let (melds, pair) = inner::<$nm, $nm_plus_one>(
								&mut self.has_more,
								self_meld_ptr,
								self_meld_base,
								self_meld_source,
								self_meld_source_len,
								self_meld_source_i,
							);
							let melds = unsafe { core::mem::transmute_copy::<[ScorableHandMeld; $nm], GenericArray<ScorableHandMeld, NM>>(&melds) };
							out_ms.copy_from_slice(&melds[..out_ms.len()]);
							pair
						},
					)*
					_ => unreachable!(),
				}
			}};
		}

		Some(static_dispatch_inner!((1 2) (2 3) (3 4) (4 5)))
	}

	fn len(&self) -> usize {
		// This function is small enough that monomorphizing it for the unrolled fold is better.
		if self.has_more {
			self.meld_source_len.iter()
				.zip(&self.meld_source_i)
				.rfold(1, |acc, (&len, &i)| acc * usize::from(len) - usize::from(i))
		}
		else {
			0
		}
	}
}

impl<NM> Clone for Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	fn clone(&self) -> Self {
		Self {
			has_more: self.has_more,
			meld_ptr: self.meld_ptr.clone(),
			meld_base: self.meld_base.clone(),
			meld_source: self.meld_source.clone(),
			meld_source_len: self.meld_source_len.clone(),
			meld_source_i: self.meld_source_i.clone(),
			reds: self.reds,
		}
	}
}

impl<NM> core::fmt::Debug for Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		f.debug_struct("Lookup")
			.field("has_more", &self.has_more)
			.field("meld_ptr", &self.meld_ptr)
			.field("meld_base", &self.meld_base)
			.field("meld_source", &self.meld_source)
			.field("meld_source_len", &self.meld_source_len)
			.field("meld_source_i", &self.meld_source_i)
			.field("reds", &self.reds)
			.finish()
	}
}

impl<NM> Default for Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	fn default() -> Self {
		Self {
			has_more: false,
			meld_ptr: GenericArray::repeat(&raw const HONOR_MELD),
			meld_base: GenericArray::repeat(t!(1m)),
			meld_source: GenericArray::repeat(0),
			meld_source_len: GenericArray::repeat(1),
			meld_source_i: GenericArray::repeat(0),
			reds: [0; _],
		}
	}
}

unsafe impl<NM> Send for Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{}

unsafe impl<NM> Sync for Lookup<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{}

pub(crate) struct LookupForNewTile<NM>
where
	NM: core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength>,
{
	current: FourthMelds<NM>,
	lookup: Lookup<Sum<NM, U1>>,
	new_tile: Tile,
	tsumo_or_ron: TsumoOrRon,
}

impl<NM> LookupForNewTile<NM>
where
	NM: core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength>,
{
	pub(crate) fn new(lookup: Lookup<Sum<NM, U1>>, new_tile: Tile, tsumo_or_ron: TsumoOrRon) -> Self {
		Self {
			current: Default::default(),
			lookup,
			new_tile,
			tsumo_or_ron,
		}
	}

	/// # Safety
	///
	/// Requires `ms.len() <= NM + 1`.
	pub(crate) unsafe fn new_with_existing_melds(lookup: Lookup<Sum<NM, U1>>, ms: &[HandMeld], new_tile: Tile, tsumo_or_ron: TsumoOrRon) -> Self {
		Self {
			current: unsafe { FourthMelds::new_with_existing_melds(ms) },
			lookup,
			new_tile,
			tsumo_or_ron,
		}
	}
}

impl<NM> LookupForNewTile<NM>
where
	NM:
		core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength> +
		ArrayLength,
	GenericArray<ScorableHandMeld, Sum<NM, U1>>:
		Copy +
		Remove<ScorableHandMeld, Sum<NM, U1>, Output = GenericArray<ScorableHandMeld, NM>> +
		Shorten<ScorableHandMeld, Shorter = GenericArray<ScorableHandMeld, NM>>,
{
	pub(crate) fn next_into(&mut self, out_ms: &mut GenericArray<ScorableHandMeld, NM>) -> Option<(ScorableHandMeld, ScorableHandRegularWait, ScorableHandRegularPair)> {
		loop {
			if let Some(result) = self.current.next_into(out_ms) {
				break Some(result);
			}
			let pair = self.lookup.next_into(self.current.unfilled_mut())?;
			unsafe { self.current.reset(pair, self.new_tile, self.tsumo_or_ron, self.lookup.reds); }
		}
	}

	pub(crate) fn size_hint(&self) -> (usize, Option<usize>) {
		let current_len = self.current.len();
		let lookup_len = self.lookup.len();
		(current_len + lookup_len, Some(current_len + lookup_len * (NM::USIZE + 2)))
	}
}

impl<NM> Clone for LookupForNewTile<NM>
where
	NM: core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength>,
	FourthMelds<NM>: Clone,
{
	fn clone(&self) -> Self {
		Self {
			current: self.current.clone(),
			lookup: self.lookup.clone(),
			new_tile: self.new_tile,
			tsumo_or_ron: self.tsumo_or_ron,
		}
	}
}

impl<NM> core::fmt::Debug for LookupForNewTile<NM>
where
	NM: core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength>,
{
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		f.debug_struct("LookupForNewTile")
			.field("current", &self.current)
			.field("lookup", &self.lookup)
			.field("new_tile", &self.new_tile)
			.field("tsumo_or_ron", &self.tsumo_or_ron)
			.finish()
	}
}

impl<NM> Default for LookupForNewTile<NM>
where
	NM: core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength>,
{
	fn default() -> Self {
		Self {
			current: Default::default(),
			lookup: Default::default(),
			new_tile: t!(1m),
			tsumo_or_ron: TsumoOrRon::Tsumo,
		}
	}
}

pub(crate) fn lookup_tenpai(ts: &Tile37MultiSet, remaining: Tile37Set) -> Tile37Set {
	let ts34 = Tile34MultiSet::from(ts.clone());
	let man = ts34.man();
	let pin = ts34.pin();
	let sou = ts34.sou();
	let ji = ts34.ji();

	let lens = core::simd::Simd::from_array([man.1, pin.1, sou.1, ji.1]);
	debug_assert_eq!(core::simd::num::SimdUint::reduce_sum(lens) % 3, 1);
	let excess = lens % core::simd::Simd::splat(3);
	// Either one suit has 3n + 1 tiles, or two suits have 3n + 2 tiles for this hand to have a chance of being in tenpai.
	// Any other case is guaranteed to not be in tenpai.
	//
	// - If one suit has 3n + 1 tiles, then the other three suits must have 3n tiles for the sum to be 3n + 1.
	//   In this case, the new tile must be in that suit and the pair will be from that suit.
	// - If two suits have 3n + 2 tiles then the other two suits must have 3n tiles for the sum to be 3n + 1.
	//   In this case, the new tile can be in either of the two suits and will convert that suit to 3n tiles, while the other suit will produce the pair.
	//
	// | 3n + 0 | 3n + 1 | 3n + 2 | May be in tenpai | Number of suits with | Suits looking
	// |        |        |        |                  |  more than 3n tiles  | for new tiles
	// +========+========+========+==================+======================+===============
	// |    3   |    1   |    0   | Valid            | 1                    | 3n + 1
	// |    2   |    0   |    2   | Valid            | 2                    | 3n + 2
	// |    1   |    2   |    1   | Invalid          | 3                    |
	// |    0   |    4   |    0   | Invalid          | 4                    |
	// |    0   |    1   |    3   | Invalid          | 4                    |
	// +--------+--------+--------+------------------+----------------------+---------------
	// |    4   |    0   |    0   | Impossible       |                      |
	// |    3   |    0   |    1   | Impossible       |                      |
	// |    2   |    2   |    0   | Impossible       |                      |
	// |    2   |    1   |    1   | Impossible       |                      |
	// |    1   |    3   |    0   | Impossible       |                      |
	// |    1   |    1   |    2   | Impossible       |                      |
	// |    1   |    0   |    3   | Impossible       |                      |
	// |    0   |    3   |    1   | Impossible       |                      |
	// |    0   |    2   |    2   | Impossible       |                      |
	// |    0   |    0   |    4   | Impossible       |                      |
	//
	// Thus the "Invalid" cases can be simplified into "more than two suits have more than 3n tiles".
	//
	// Micro-optimization: `mask.to_bitmask()` generates silly code that widens the mask bits to `0xFF` as an intermediate step
	// because of how `core::simd::Mask` is designed internally to wrap `iN` instead of `i1`.
	// Doing `reduce_or(select(mask, [1, 2, 4, 8], splat(0)))` generates better code than that.
	let has_excess = core::simd::cmp::SimdPartialOrd::simd_gt(excess, core::simd::Simd::splat(0));
	#[expect(clippy::cast_possible_truncation)]
	let has_excess =
		core::simd::num::SimdUint::reduce_or(core::simd::Select::select(
			has_excess,
			core::simd::Simd::splat(0b1_u8) << core::simd::Simd::from_array(core::array::from_fn(|i| i as _)),
			core::simd::Simd::splat(0),
		));
	let num_suits_with_excess = has_excess.count_ones();
	if num_suits_with_excess > 2 {
		return Default::default();
	}

	// If a suit has 3n tiles, it must already be valid, otherwise the hand as a whole is invalid.
	// This is an early check before building up the `SuitState`s for suits with excess.
	if has_excess & 0b0001 == 0b0000 && !numbers::is_valid(man) {
		return Default::default();
	}
	if has_excess & 0b0010 == 0b0000 && !numbers::is_valid(pin) {
		return Default::default();
	}
	if has_excess & 0b0100 == 0b0000 && !numbers::is_valid(sou) {
		return Default::default();
	}
	let ji_state =
		if has_excess & 0b1000 == 0b0000 {
			let ji_state = LookupHonors::new(ji.0);
			if ji_state.is_none() {
				return Default::default();
			}
			ji_state
		}
		else {
			LookupHonors::new(ji.0)
		};
	// Micro-optimization: `SuitState::default()` is created for suits that don't have excess, and returns an invalid `SuitState`
	// that cannot become valid with any tile. But it's not actually used anyway, since the code below only calls `.waits()` if the suit had excess.
	// The `::default()` is just there to make the `if-else` arms have the same type.
	// The alternative would be to return `None` / `Some(SuitState::new(...))` but that generates worse assembly.
	let man_state =
		if has_excess & 0b0001 == 0b0000 {
			Default::default()
		}
		else {
			numbers::SuitState::new(man)
		};
	let pin_state =
		if has_excess & 0b0010 == 0b0000 {
			Default::default()
		}
		else {
			numbers::SuitState::new(pin)
		};
	let sou_state =
		if has_excess & 0b0100 == 0b0000 {
			Default::default()
		}
		else {
			numbers::SuitState::new(sou)
		};

	// All suits valid => wait is in any suit with excess
	// One invalid suit => wait is in that suit
	// More than one invalid suit => not in tenpai
	let invalid =
		(
			u8::from(!man_state.is_valid()) |
			(u8::from(!pin_state.is_valid()) << 1) |
			(u8::from(!sou_state.is_valid()) << 2) |
			(u8::from(has_excess & 0b1000 != 0b0000 && ji_state.is_none()) << 3)
		) & has_excess;
	let may_wait_in =
		if invalid == 0 {
			has_excess
		}
		else if invalid.is_power_of_two() {
			invalid
		}
		else {
			return Default::default();
		};

	let mut valid = 0_u64;
	if may_wait_in & 0b0001 != 0b0000 {
		valid |= u64::from(man_state.waits());
	}
	if may_wait_in & 0b0010 != 0b0000 {
		valid |= u64::from(pin_state.waits()) << 9;
	}
	if may_wait_in & 0b0100 != 0b0000 {
		valid |= u64::from(sou_state.waits()) << 18;
	}
	if may_wait_in & 0b1000 != 0b0000 {
		valid |= u64::from(LookupHonors::waits(ji.0)) << 27;
	}

	let mut result = Tile34Set::default();
	result.present = valid;

	result.stretch_red_fives() & remaining
}

#[derive(Clone, Debug, Default)]
pub(crate) struct LookupForTenhou {
	current_a: FourthMelds<U3>,
	current_b: Option<(ScorableHandPair, Tile37SetIntoIter)>,
	lookup: Lookup<U4>,
	tiles: Tile37Set,
}

impl LookupForTenhou {
	pub(crate) fn new(ts: &Tile37CountedMultiSet<U14>) -> Self {
		let lookup = Lookup::new(ts);
		let tiles = Tile37Set::from(ts.as_ref());
		Self {
			current_a: Default::default(),
			current_b: None,
			lookup,
			tiles,
		}
	}

	pub(crate) fn next_into(&mut self, out_ms: &mut GenericArray<ScorableHandMeld, U3>) -> Option<(ScorableHandMeld, ScorableHandRegularWait, ScorableHandRegularPair)> {
		loop {
			if let Some(result) = self.current_a.next_into(out_ms) {
				break Some(result);
			}

			let (pair, new_tile) =
				if
					let Some((pair, new_tiles)) = &mut self.current_b &&
					let Some(new_tile) = new_tiles.next()
				{
					(*pair, new_tile)
				}
				else {
					let pair = self.lookup.next_into(self.current_a.unfilled_mut())?;
					let new_tiles = self.tiles.clone().into_iter();
					let (pair, new_tiles) = self.current_b.insert((pair, new_tiles));
					let new_tile = new_tiles.next();
					// SAFETY: `self.tiles` contains fourteen tiles so `new_tiles` contains at least ceil(14 / 4) elements.
					let new_tile = unsafe { new_tile.unwrap_unchecked() };
					(*pair, new_tile)
				};
			unsafe { self.current_a.reset(pair, new_tile, TsumoOrRon::Tsumo, self.lookup.reds); }
		}
	}

	pub(crate) fn size_hint(&self) -> (usize, Option<usize>) {
		let current_a_len = self.current_a.len();
		(current_a_len, None)
	}
}

struct FourthMelds<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	// The front `self.nm` elements are open melds given by the caller, and the remaining elements are closed melds created via the lookup.
	ms: GenericArray<ScorableHandMeld, Sum<NM, U1>>,
	nm: u8,
	pair: ScorableHandPair,
	// Bit `0` is set if the pair contains the winning tile. Bit `i + 1` is set if `self.ms[i]` contains the winning tile.
	has_winning_tile: u8,
	winning_tile: Tile,
	tsumo_or_ron: TsumoOrRon,
	reds: [u8; 3],
}

impl<NM> FourthMelds<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	/// # Safety
	///
	/// Requires `hand_ms.len() <= NM + 1`.
	unsafe fn new_with_existing_melds(hand_ms: &[HandMeld]) -> Self {
		let mut ms = GenericArray::repeat(ScorableHandMeld::Ankan(KanKouToiTile::M1));

		let nm = hand_ms.len();
		unsafe { core::hint::assert_unchecked(nm <= ms.len()); }

		for (dst, &src) in ms.iter_mut().zip(hand_ms) {
			*dst = src.into();
		}

		Self {
			ms,
			#[expect(clippy::cast_possible_truncation)]
			nm: nm as u8,
			..Default::default()
		}
	}

	fn unfilled_mut(&mut self) -> &mut [ScorableHandMeld] {
		let nm = usize::from(self.nm);
		unsafe { core::hint::assert_unchecked(nm <= self.ms.len()); }
		&mut self.ms[nm..]
	}

	unsafe fn reset(
		&mut self,
		pair: ScorableHandPair,
		winning_tile: Tile,
		tsumo_or_ron: TsumoOrRon,
		reds: [u8; 3],
	) {
		let new_tile = winning_tile.remove_red();

		let has_winning_tile =
			self.ms.iter()
			.enumerate()
			.fold(u8::from(pair.0.tile() == new_tile), |acc, (i, &m)| {
				let [d, t] = m.parts();
				// Micro-optimization:
				//
				// This is equivalent to:
				//
				//     let present = match m {
				//         ScorableHandMeld::Ankou(t) => t == new_tile,
				//         ScorableHandMeld::Anjun(t1) => { let (t2, t3) = t1.shun_rest(); [Tile::from(t1), Tile::from(t2), Tile::from(t3)].contains(&new_tile),
				//         _ => unsafe { core::hint::unreachable_unchecked(); },
				//     };
				//
				// ... but that generates branches and does extra work in `shun_rest` for producing a red five.
				//
				// The looked-up melds in `self.ms` are guaranteed to only have ankous and anjuns, and guaranteed to not have `N0`s in either of those.
				// So we can do better with arithmetic on the discriminant and tile. Given `diff = new_tile.wrapping_sub(t)`:
				// - Ankou (0b010): expect t == new_tile => diff == 0
				// - Anjun (0b100): expect [t, t + 4, t + 8].contains(&new_tile) => diff <= 8
				let diff = (new_tile as u8).wrapping_sub(t);
				let max_diff = (d & 0b100) << 1;
				let present = diff <= max_diff;
				acc | (u8::from(present) << (i + 1))
			});
		// The open melds should not be considered.
		unsafe { core::hint::assert_unchecked(usize::from(self.nm) <= self.ms.len()); }
		let has_winning_tile = has_winning_tile & !((0b10 << self.nm) - 2);

		self.pair = pair;
		self.has_winning_tile = has_winning_tile;
		self.winning_tile = winning_tile;
		self.tsumo_or_ron = tsumo_or_ron;
		self.reds = reds;
	}
}

impl<NM> FourthMelds<NM>
where
	NM:
		core::ops::Add<U1, Output: ArrayLength> +
		ArrayLength,
	GenericArray<ScorableHandMeld, Sum<NM, U1>>:
		Copy +
		Remove<ScorableHandMeld, Sum<NM, U1>, Output = GenericArray<ScorableHandMeld, NM>> +
		Shorten<ScorableHandMeld, Shorter = GenericArray<ScorableHandMeld, NM>>,
{
	fn next_into(&mut self, out_ms: &mut GenericArray<ScorableHandMeld, NM>) -> Option<(ScorableHandMeld, ScorableHandRegularWait, ScorableHandRegularPair)> {
		const ONES: Tile27Set = t27set![1m, 1p, 1s];
		const SEVENS: Tile27Set = t27set![7m, 7p, 7s];

		let i = self.has_winning_tile.lowest_one()?;
		self.has_winning_tile &= !(0b1 << i);

		let new_tile = self.winning_tile.remove_red();

		let (mut ms, mut m4, wait, mut pair) =
			if let Some(i) = i.checked_sub(1) {
				let i = i as usize;
				unsafe { core::hint::assert_unchecked(i < self.ms.len()); }
				let (m4, wait) = match self.ms[i] {
					ScorableHandMeld::Ankou(t) => (
						match self.tsumo_or_ron {
							TsumoOrRon::Tsumo => ScorableHandMeld::Ankou(t),
							TsumoOrRon::Ron => ScorableHandMeld::Minkou(t),
						},
						ScorableHandRegularWait::Shanpon,
					),
					ScorableHandMeld::Anjun(t) => {
						let (t1, t2, t3) = t.tiles();
						let m4 = match self.tsumo_or_ron {
							TsumoOrRon::Tsumo => ScorableHandMeld::Anjun(t),
							TsumoOrRon::Ron => ScorableHandMeld::Minjun(t),
						};
						let wait =
							if Tile::from(t1) == new_tile {
								if SEVENS.contains(t1.into()) { ScorableHandRegularWait::Penchan } else { ScorableHandRegularWait::RyanmenLow }
							}
							else if Tile::from(t2) == new_tile {
								ScorableHandRegularWait::Kanchan
							}
							else if Tile::from(t3) == new_tile {
								if ONES.contains(t1.into()) { ScorableHandRegularWait::Penchan } else { ScorableHandRegularWait::RyanmenHigh }
							}
							else {
								unsafe { core::hint::unreachable_unchecked(); }
							};
						(m4, wait)
					},
					_ => unsafe { core::hint::unreachable_unchecked(); },
				};
				let (_, ms) = unsafe { Remove::remove_unchecked(self.ms, i) };
				let pair = ScorableHandRegularPair { tag: ScorableHandRegularPairTag::Antoi, inner: self.pair };
				(ms, m4, wait, pair)
			}
			else {
				// Use the last closed meld, ie the one at index `NM`, as `m4`.
				// If there are no closed melds, then use the last open meld, ie the one at index `NM`.
				let (ms, m4) = Shorten::pop_back(self.ms);
				let pair_tag = match self.tsumo_or_ron {
					TsumoOrRon::Tsumo => ScorableHandRegularPairTag::Antoi,
					TsumoOrRon::Ron => ScorableHandRegularPairTag::Mintoi,
				};
				let pair = ScorableHandRegularPair { tag: pair_tag, inner: self.pair };
				(ms, m4, ScorableHandRegularWait::Tanki, pair)
			};

		if self.reds != [0; _] {
			// Red fives are restored only to closed melds or the pair.
			let m4_is_closed = usize::from(self.nm) < self.ms.len();
			let is_tanki = wait == ScorableHandRegularWait::Tanki;

			for (red, num_red) in t![0m, 0p, 0s].into_iter().zip(self.reds) {
				if num_red == 0 {
					continue;
				}

				for i in 0..num_red {
					let restored =
						if i == 0 && red == self.winning_tile {
							// Restore the winning red tile before restoring the rest.
							if is_tanki {
								restore_red_to_kou(&mut pair.inner.0, red, 2)
							}
							else {
								restore_red_to_fourth_meld(&mut m4, red, None)
							}
						}
						else {
							let pair_capacity = 2 - u8::from(is_tanki && self.winning_tile == red.remove_red());
							let unless = if is_tanki { None } else { Some(self.winning_tile) };
							restore_red_to_kou(&mut pair.inner.0, red, pair_capacity) ||
								(m4_is_closed && restore_red_to_fourth_meld(&mut m4, red, unless)) ||
								ms.iter_mut().skip(self.nm.into()).rev().any(|m| restore_red_to_meld(m, red))
						};
					debug_assert!(restored);
				}
			}
		}

		out_ms.copy_from_slice(&ms);

		Some((m4, wait, pair))
	}

	fn len(&self) -> usize {
		self.has_winning_tile.count_ones() as usize
	}
}

impl<NM> Clone for FourthMelds<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
	core::mem::MaybeUninit<GenericArray<ScorableHandMeld, Sum<NM, U1>>>: Clone,
{
	fn clone(&self) -> Self {
		Self {
			ms: self.ms.clone(),
			nm: self.nm,
			pair: self.pair,
			has_winning_tile: self.has_winning_tile,
			winning_tile: self.winning_tile,
			tsumo_or_ron: self.tsumo_or_ron,
			reds: self.reds,
		}
	}
}

impl<NM> core::fmt::Debug for FourthMelds<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		f.debug_struct("FourthMelds")
			.field("ms", &self.ms)
			.field("nm", &self.nm)
			.field("pair", &self.pair)
			.field("has_winning_tile", &self.has_winning_tile)
			.field("winning_tile", &self.winning_tile)
			.field("tsumo_or_ron", &self.tsumo_or_ron)
			.field("reds", &self.reds)
			.finish()
	}
}

impl<NM> Default for FourthMelds<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
{
	fn default() -> Self {
		Self {
			ms: GenericArray::repeat(ScorableHandMeld::Ankan(KanKouToiTile::M1)),
			nm: 0,
			pair: ScorableHandPair(KanKouToiTile::M1),
			has_winning_tile: 0,
			winning_tile: t!(1m),
			tsumo_or_ron: TsumoOrRon::Tsumo,
			reds: [0; _],
		}
	}
}

unsafe impl<NM> core::iter::TrustedLen for FourthMelds<NM>
where
	NM: core::ops::Add<U1, Output: ArrayLength>,
	Self: Iterator,
{}

fn restore_red_to_meld(m: &mut ScorableHandMeld, red: Tile) -> bool {
	match m {
		ScorableHandMeld::Ankou(t) => restore_red_to_kou(t, red, 3),
		ScorableHandMeld::Anjun(t) => restore_red_to_shun(t, red),
		_ => unsafe { core::hint::unreachable_unchecked(); },
	}
}

fn restore_red_to_fourth_meld(m: &mut ScorableHandMeld, red: Tile, unless: Option<Tile>) -> bool {
	match m {
		ScorableHandMeld::Ankou(t) |
		ScorableHandMeld::Minkou(t) => restore_red_to_kou(t, red, 3 - u8::from(unless == Some(red.remove_red()))),
		ScorableHandMeld::Anjun(t) |
		ScorableHandMeld::Minjun(t) =>
			if Some(red.remove_red()) == unless {
				false
			}
			else {
				restore_red_to_shun(t, red)
			},
		_ => unsafe { core::hint::unreachable_unchecked(); },
	}
}

fn restore_red_to_kou(representative: &mut KanKouToiTile, red: Tile, capacity: u8) -> bool {
	if representative.tile() == red.remove_red() && representative.num_red_fives() < capacity {
		unsafe { representative.add_red(); }
		true
	}
	else {
		false
	}
}

fn restore_red_to_shun(representative: &mut ShunTile, red: Tile) -> bool {
	if !representative.is_red() && ((*representative as u8)..=(*representative as u8 + 9)).contains(&(red as u8)) {
		let t = (*representative as u8) | 0b1;
		*representative = unsafe { core::mem::transmute::<u8, ShunTile>(t) };
		true
	}
	else {
		false
	}
}

#[cfg(test)]
#[coverage(off)]
mod tests {
	extern crate std;

	use generic_array::{
		sequence::{Lengthen, Shorten},
	};

	use crate::{ArrayVec, CmpIgnoreRed as _, Number};
	use super::*;

	fn meld_to_tiles(m: ScorableHandMeld) -> [Tile; 3] {
		match m {
			ScorableHandMeld::Ankan(_) |
			ScorableHandMeld::Minkan(_) |
			ScorableHandMeld::Minkou(_) |
			ScorableHandMeld::Minjun(_) => unreachable!(),

			ScorableHandMeld::Ankou(t) => t.koutsu_tiles(),

			ScorableHandMeld::Anjun(t) => {
				let (t1, t2, t3) = t.tiles();
				[t1.into(), t2.into(), t3.into()]
			},
		}
	}

	fn fourth_meld_and_pair_to_tiles(m: ScorableHandMeld, wait: ScorableHandRegularWait, ScorableHandPair(p_t): ScorableHandPair) -> ArrayVec<([Tile; 4], Tile), U2> {
		let mut result = ArrayVec::new();

		let [p_t1, p_t2] = p_t.toitsu_tiles();

		match (m, wait) {
			(m @ (ScorableHandMeld::Ankou(_) | ScorableHandMeld::Anjun(_)), ScorableHandRegularWait::Tanki) => {
				let [t1, t2, t3] = meld_to_tiles(m);
				result.push(([t1, t2, t3, p_t1], p_t2)).unwrap();
				if p_t1 != p_t2 {
					result.push(([t1, t2, t3, p_t2], p_t1)).unwrap();
				}
			},

			(ScorableHandMeld::Ankou(tile), ScorableHandRegularWait::Shanpon) => {
				let [t1, t2, t3] = tile.koutsu_tiles();
				result.push(([t1, t2, p_t1, p_t2], t3)).unwrap();
				if t1 != t3 {
					result.push(([t2, t3, p_t1, p_t2], t1)).unwrap();
				}
			},

			(ScorableHandMeld::Anjun(tile), ScorableHandRegularWait::Kanchan) => {
				let (t1, t2, t3) = tile.tiles();
				let t1 = t1.into();
				let t2 = t2.into();
				let t3 = t3.into();
				result.push(([t1, t3, p_t1, p_t2], t2)).unwrap();
			},

			(ScorableHandMeld::Anjun(tile), ScorableHandRegularWait::Penchan) => {
				let (t1, t2, t3) = tile.tiles();
				let t1 = NumberTile::from(t1);
				if t1.number() == Number::N1 {
					result.push(([t1.into(), t2.into(), p_t1, p_t2], t3.into())).unwrap();
				}
				else if t1.number() == Number::N7 {
					result.push(([t2.into(), t3.into(), p_t1, p_t2], t1.into())).unwrap();
				}
				else {
					unreachable!();
				}
			},

			(ScorableHandMeld::Anjun(tile), ScorableHandRegularWait::RyanmenLow) => {
				let (t1, t2, t3) = tile.tiles();
				let t1 = t1.into();
				let t2 = t2.into();
				let t3 = t3.into();
				result.push(([t2, t3, p_t1, p_t2], t1)).unwrap();
			},

			(ScorableHandMeld::Anjun(tile), ScorableHandRegularWait::RyanmenHigh) => {
				let (t1, t2, t3) = tile.tiles();
				let t1 = t1.into();
				let t2 = t2.into();
				let t3 = t3.into();
				result.push(([t1, t2, p_t1, p_t2], t3)).unwrap();
			},

			_ => unreachable!(),
		}

		result
	}

	fn pairs() -> [ScorableHandPair; 3] {
		t![1p, 1s, 9s].map(|t| ScorableHandPair::new(t, t).unwrap())
	}

	fn melds() -> [ScorableHandMeld; 20] {
		[
			make_scorable_hand!(@meld { ankou 1s 1s 1s }),
			make_scorable_hand!(@meld { anjun 1s 2s 3s }),
			make_scorable_hand!(@meld { ankou 2s 2s 2s }),
			make_scorable_hand!(@meld { anjun 2s 3s 4s }),
			make_scorable_hand!(@meld { ankou 3s 3s 3s }),
			make_scorable_hand!(@meld { anjun 3s 4s 5s }),
			make_scorable_hand!(@meld { anjun 3s 4s 0s }),
			make_scorable_hand!(@meld { ankou 4s 4s 4s }),
			make_scorable_hand!(@meld { anjun 4s 5s 6s }),
			make_scorable_hand!(@meld { anjun 4s 0s 6s }),
			make_scorable_hand!(@meld { ankou 5s 5s 5s }),
			make_scorable_hand!(@meld { anjun 5s 6s 7s }),
			make_scorable_hand!(@meld { ankou 5s 5s 0s }),
			make_scorable_hand!(@meld { anjun 0s 6s 7s }),
			make_scorable_hand!(@meld { ankou 6s 6s 6s }),
			make_scorable_hand!(@meld { anjun 6s 7s 8s }),
			make_scorable_hand!(@meld { ankou 7s 7s 7s }),
			make_scorable_hand!(@meld { anjun 7s 8s 9s }),
			make_scorable_hand!(@meld { ankou 8s 8s 8s }),
			make_scorable_hand!(@meld { ankou 9s 9s 9s }),
		]
	}

	fn melds_last() -> [(ScorableHandMeld, ScorableHandRegularWait); 40] {
		[
			make_scorable_hand!(@meldr4 { ankou 1s 1s 1s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 1s 2s 3s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 1s 2s 3s penchan }),
			make_scorable_hand!(@meldr4 { anjun 1s 2s 3s ryanmen_low }),
			make_scorable_hand!(@meldr4 { ankou 2s 2s 2s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 2s 3s 4s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 2s 3s 4s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 2s 3s 4s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 3s 3s 3s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 3s 4s 5s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 3s 4s 5s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 3s 4s 5s ryanmen_high }),
			make_scorable_hand!(@meldr4 { anjun 3s 4s 0s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 3s 4s 0s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 3s 4s 0s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 4s 4s 4s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 4s 5s 6s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 4s 5s 6s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 4s 5s 6s ryanmen_high }),
			make_scorable_hand!(@meldr4 { anjun 4s 0s 6s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 4s 0s 6s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 4s 0s 6s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 5s 5s 5s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 5s 6s 7s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 5s 6s 7s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 5s 6s 7s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 5s 5s 0s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 0s 6s 7s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 0s 6s 7s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 0s 6s 7s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 6s 6s 6s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 6s 7s 8s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 6s 7s 8s ryanmen_low }),
			make_scorable_hand!(@meldr4 { anjun 6s 7s 8s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 7s 7s 7s shanpon }),
			make_scorable_hand!(@meldr4 { anjun 7s 8s 9s kanchan }),
			make_scorable_hand!(@meldr4 { anjun 7s 8s 9s penchan }),
			make_scorable_hand!(@meldr4 { anjun 7s 8s 9s ryanmen_high }),
			make_scorable_hand!(@meldr4 { ankou 8s 8s 8s shanpon }),
			make_scorable_hand!(@meldr4 { ankou 9s 9s 9s shanpon }),
		]
	}

	fn collect<NM>(mut lookup: LookupForNewTile<NM>) -> std::vec::Vec<(GenericArray<ScorableHandMeld, NM>, ScorableHandMeld, ScorableHandRegularWait, ScorableHandRegularPair)>
	where
		NM:
			core::ops::Add<U1, Output: core::ops::Add<U1, Output: ArrayLength> + ArrayLength> +
			ArrayLength,
		GenericArray<ScorableHandMeld, Sum<NM, U1>>:
			Copy +
			Remove<ScorableHandMeld, Sum<NM, U1>, Output = GenericArray<ScorableHandMeld, NM>> +
			Shorten<ScorableHandMeld, Shorter = GenericArray<ScorableHandMeld, NM>>,
	{
		let mut result = std::vec![];
		loop {
			let mut ms = GenericArray::<_, NM>::repeat(ScorableHandMeld::Ankan(KanKouToiTile::M1));
			let Some((m4, wait, pair)) = lookup.next_into(&mut ms) else { break; };
			result.push((ms, m4, wait, pair));
		}
		result
	}

	fn eq_ignore_red<NM>(
		(mut ms1, mut m4_1, wait1, p1): (GenericArray<ScorableHandMeld, NM>, ScorableHandMeld, ScorableHandRegularWait, ScorableHandRegularPair),
		(mut ms2, mut m4_2, wait2, p2): (GenericArray<ScorableHandMeld, NM>, ScorableHandMeld, ScorableHandRegularWait, ScorableHandRegularPair),
	) -> bool
	where
		NM: ArrayLength,
		GenericArray<ScorableHandMeld, NM>:
			Copy +
			IntoIterator<Item = ScorableHandMeld> +
			Lengthen<ScorableHandMeld, Longer: core::ops::DerefMut<Target = [ScorableHandMeld]>>,
	{
		fn count_reds_meld(count: &mut usize, m: ScorableHandMeld) {
			match m {
				ScorableHandMeld::Ankan(t) |
				ScorableHandMeld::Minkan(t) |
				ScorableHandMeld::Ankou(t) |
				ScorableHandMeld::Minkou(t) if t.tile() == t!(5s) => *count += usize::from(t.num_red_fives()),
				ScorableHandMeld::Anjun(t) |
				ScorableHandMeld::Minjun(t) => match t {
					ShunTile::S340 |
					ShunTile::S406 |
					ShunTile::S067 => *count += 1,
					_ => (),
				},
				_ => (),
			}
		}

		fn count_reds_pair(count: &mut usize, ScorableHandRegularPair { inner: ScorableHandPair(t), .. }: ScorableHandRegularPair) {
			if t.tile() == t!(5s) {
				*count += usize::from(t.num_red_fives());
			}
		}

		fn remove_red(m: &mut ScorableHandMeld) {
			match m {
				ScorableHandMeld::Ankan(t) |
				ScorableHandMeld::Minkan(t) |
				ScorableHandMeld::Ankou(t) |
				ScorableHandMeld::Minkou(t) => t.remove_all_red(),
				ScorableHandMeld::Anjun(t) |
				ScorableHandMeld::Minjun(t) => *t = t.remove_red().into(),
			}
		}

		let mut num_red1 = 0;
		for m in ms1 {
			count_reds_meld(&mut num_red1, m);
		}
		count_reds_meld(&mut num_red1, m4_1);
		count_reds_pair(&mut num_red1, p1);

		let mut num_red2 = 0;
		for m in ms2 {
			count_reds_meld(&mut num_red2, m);
		}
		count_reds_meld(&mut num_red2, m4_2);
		count_reds_pair(&mut num_red2, p2);

		for m in &mut ms1 {
			remove_red(m);
		}
		remove_red(&mut m4_1);
		if wait1 == ScorableHandRegularWait::Tanki {
			append_and_sort(&mut ms1, &mut m4_1);
		}
		else {
			ms1.sort_unstable();
		}

		for m in &mut ms2 {
			remove_red(m);
		}
		remove_red(&mut m4_2);
		if wait2 == ScorableHandRegularWait::Tanki {
			append_and_sort(&mut ms2, &mut m4_2);
		}
		else {
			ms2.sort_unstable();
		}

		ms1 == ms2 && m4_1 == m4_2 && wait1 == wait2 && p1.tag == p2.tag && p1.inner.0.eq_ignore_red(&p2.inner.0) && num_red1 == num_red2
	}

	fn append_and_sort<T, N>(arr: &mut GenericArray<T, N>, element: &mut T)
	where
		T: Copy + Ord,
		N: ArrayLength,
		GenericArray<T, N>:
			Copy +
			Lengthen<T, Longer:
				core::ops::DerefMut<Target = [T]> +
				Shorten<T, Shorter = GenericArray<T, N>>,
			>,
	{
		let mut arr_ = arr.append(*element);
		arr_.sort_unstable();
		let (arr_, last) = arr_.pop_back();
		*arr = arr_;
		*element = last;
	}

	#[test]
	fn to_meld() {
		for p in pairs() {
			for (m4, wait) in melds_last() {
				for (ts @ [t1, t2, t3, t4], new_tile) in fourth_meld_and_pair_to_tiles(m4, wait, p) {
					let mut used = Tile37MultiSet::default();
					if used.try_extend([t1, t2, t3, t4, new_tile]).is_err() {
						continue;
					}

					let expected = ([].into(), m4, wait, ScorableHandRegularPair { tag: ScorableHandRegularPairTag::Antoi, inner: p });

					let actual: std::vec::Vec<_> =
						collect(LookupForNewTile::new(
							Lookup::new(&Tile37CountedMultiSet::new((&ts).into()).unwrap().insert(new_tile).unwrap()),
							new_tile,
							TsumoOrRon::Tsumo,
						));

					assert!(
						actual.iter().any(|&actual| eq_ignore_red(actual, expected)),
						"({m4} {wait:?}, {p}) on {new_tile} did not meld into any of {expected:?}, only into {actual:?}",
					);
				}
			}
		}

		// 124 -> X
		assert!(Lookup::<U1>::new(&Tile37CountedMultiSet::new(&t![1s, 2s, 4s, 1p, 1p].into()).unwrap()).next_into(&mut GenericArray::<_, U1>::repeat(ScorableHandMeld::Ankan(KanKouToiTile::M1))).is_none());
	}

	#[test]
	fn to_melds_2() {
		for p in pairs() {
			for m3 in melds() {
				let ts @ [t1, t2, t3] = meld_to_tiles(m3);
				let mut used = Tile37MultiSet::default();
				used.try_extend(ts).unwrap();

				for (m4, wait) in melds().into_iter().map(|m| (m, ScorableHandRegularWait::Tanki)).chain(melds_last()) {
					for ([t4, t5, t6, t7], new_tile) in fourth_meld_and_pair_to_tiles(m4, wait, p) {
						let mut used = used.clone();
						if used.try_extend([t4, t5, t6, t7, new_tile]).is_err() {
							continue;
						}

						let expected = ([m3].into(), m4, wait, ScorableHandRegularPair { tag: ScorableHandRegularPairTag::Antoi, inner: p });

						let ts = [t1, t2, t3, t4, t5, t6, t7].into();
						let actual: std::vec::Vec<_> =
							collect(LookupForNewTile::new(
								Lookup::new(&Tile37CountedMultiSet::new(&ts).unwrap().insert(new_tile).unwrap()),
								new_tile,
								TsumoOrRon::Tsumo,
							));

						assert!(
							actual.iter().any(|&actual| eq_ignore_red(actual, expected)),
							"({m3}, {m4}, {wait:?}, {p}) on {new_tile} did not meld into any of {expected:?}, only into {actual:?}",
						);
					}
				}
			}
		}
	}

	#[cfg(not(miri))] // Takes too long
	#[test]
	fn to_melds_3() {
		for p in pairs() {
			for (m2_i, m2) in melds().into_iter().enumerate() {
				let ts @ [t1, t2, t3] = meld_to_tiles(m2);
				let mut used = Tile37MultiSet::default();
				used.try_extend(ts).unwrap();

				for &m3 in &melds()[m2_i..] {
					let ts @ [t4, t5, t6] = meld_to_tiles(m3);
					let mut used = used.clone();
					if used.try_extend(ts).is_err() {
						continue;
					}

					for (m4, wait) in melds().into_iter().map(|m| (m, ScorableHandRegularWait::Tanki)).chain(melds_last()) {
						for ([t7, t8, t9, t10], new_tile) in fourth_meld_and_pair_to_tiles(m4, wait, p) {
							let mut used = used.clone();
							if used.try_extend([t7, t8, t9, t10, new_tile]).is_err() {
								continue;
							}

							let expected = ([m2, m3].into(), m4, wait, ScorableHandRegularPair { tag: ScorableHandRegularPairTag::Antoi, inner: p });

							let ts = [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10].into();
							let actual: std::vec::Vec<_> =
								collect(LookupForNewTile::new(
									Lookup::new(&Tile37CountedMultiSet::new(&ts).unwrap().insert(new_tile).unwrap()),
									new_tile,
									TsumoOrRon::Tsumo,
								));

							assert!(
								actual.iter().any(|&actual| eq_ignore_red(actual, expected)),
								"({m2}, {m3}, {m4}, {wait:?}, {p}) on {new_tile} did not meld into any of {expected:?}, only into {actual:?}",
							);
						}
					}
				}
			}
		}
	}

	#[cfg(not(miri))] // Takes too long
	#[test]
	fn to_melds_4() {
		for p in pairs() {
			for (m1_i, m1) in melds().into_iter().enumerate() {
				let ts @ [t1, t2, t3] = meld_to_tiles(m1);
				let mut used = Tile37MultiSet::default();
				used.try_extend(ts).unwrap();

				for (m2_i, &m2) in melds()[m1_i..].iter().enumerate() {
					let ts @ [t4, t5, t6] = meld_to_tiles(m2);
					let mut used = used.clone();
					if used.try_extend(ts).is_err() {
						continue;
					}

					for &m3 in &melds()[(m1_i + m2_i)..] {
						let ts @ [t7, t8, t9] = meld_to_tiles(m3);
						let mut used = used.clone();
						if used.try_extend(ts).is_err() {
							continue;
						}

						for (m4, wait) in melds().into_iter().map(|m| (m, ScorableHandRegularWait::Tanki)).chain(melds_last()) {
							for ([t10, t11, t12, t13], new_tile) in fourth_meld_and_pair_to_tiles(m4, wait, p) {
								let mut used = used.clone();
								if used.try_extend([t10, t11, t12, t13, new_tile]).is_err() {
									continue;
								}

								let expected = ([m1, m2, m3].into(), m4, wait, ScorableHandRegularPair { tag: ScorableHandRegularPairTag::Antoi, inner: p });

								let ts = [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13].into();
								let actual: std::vec::Vec<_> =
									collect(LookupForNewTile::new(
										Lookup::new(&Tile37CountedMultiSet::new(&ts).unwrap().insert(new_tile).unwrap()),
										new_tile,
										TsumoOrRon::Tsumo,
									));

								assert!(
									actual.iter().any(|&actual| eq_ignore_red(actual, expected)),
									"({m1}, {m2}, {m3}, {m4}, {wait:?}, {p}) on {new_tile} did not meld into any of {expected:?}, only into {actual:?}",
								);
							}
						}
					}
				}
			}
		}
	}
}
