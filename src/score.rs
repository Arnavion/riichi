use crate::{
	GameType,
	HandStable,
	ScorableHand, ScorableHandRegular, ScorableHandRegularPair, ScorableHandRegularWait,
	Tile, Tile34MultiSet, Tile34Set, TsumoOrRon,
	WindTile,
	scorable_hand::{
		DairinHeiiisou,
		Iisou, IttsuuKanSen,
		NumAnkou, NumKantsu, NumRenkou,
		PeikouIsshokuJun,
		ScorableHandChiitoiYaku, ScorableHandRegularYaku, ScorableHandRegularYakuCache, SuushiiSangen,
		UuHonChinitsu,
	},
};

#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
pub enum Riichi {
	NotRiichi,
	Riichi { ippatsu: bool, double: bool },
}

/// Seat relative to this player's seat.
#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
#[repr(u8)]
pub enum SeatRelative {
	/// Player to the right.
	Shimocha = 0,
	/// Player opposite.
	Toimen = 1,
	/// Player to the left.
	Kamicha = 2,
}

/// Indicates where the winning tile was drawn from.
///
/// Some of the ron variants have a `tsubame_gaeshi: bool` field to indicate if the ron'd tile was the other player's riichi call discard.
#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
pub enum WinningTileFrom {
	/// The tile was drawn from the wall and was the last tile of the wall.
	Haitei,
	/// The tile was drawn from the dead wall because the player called kan or played a nukidora.
	Rinshan,
	/// The tile was the first tile drawn on the player's turn, when the player is a dealer.
	Tenhou,
	/// The tile was the first tile drawn on the player's turn from the wall, when the player is not a dealer,
	/// and no previous player had called a tile until this player's turn.
	Chiihou,
	/// The tile was drawn from the wall and wasn't any of the above possibilities.
	Tsumo,

	/// The tile was taken from another player's discard which was the last discard of the round.
	Houtei(SeatRelative),
	/// The tile was taken from another player's ankan.
	ChankanAnkan(SeatRelative),
	/// The tile was taken from another player's shouminkan.
	ChankanShouminkan(SeatRelative),
	/// The tile was taken from another player's discard when that player called kan.
	Kanburi { seat: SeatRelative, tsubame_gaeshi: bool },
	/// The tile was taken from another player's discard, before the player has taken their first turn.
	Renhou { seat: SeatRelative, tsubame_gaeshi: bool },
	/// The tile was taken from another player's discard and wasn't any of the above possibilities.
	Ron { seat: SeatRelative, tsubame_gaeshi: bool },
}

/// Configuration for which rules are in effect.
#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
#[expect(clippy::struct_excessive_bools)]
pub struct Rules {
	/// Implicit han added to every hand.
	pub bazoro: Han,
	/// Determines whether a pair of a wind that is both the seat wind and the round wind scores 2 fu or 4 fu.
	pub double_wind_pair: RulesDoubleWindPair,
	/// Determines whether some yakuman are scored as double yakuman or only single yakuman.
	pub double_yakuman: bool,
	/// The base points scored per each honba stick.
	pub honba_points: u32,
	/// Determines whether 3 han 60 fu and 4 han 30 fu are also considered mangan.
	pub kiriage_mangan: bool,
	/// Determines whether kokushi musou is allowed to win off of another player calling ankan with the winning tile.
	pub kokushi_musou_can_chankan_ankan: bool,
	/// Determines whether tanyao can be scored with an open hand.
	pub kuitan: bool,
	/// The points scored per each riichi stick.
	pub riichi_bou_points: u32,

	pub tsubame_gaeshi: bool,
	pub shiiaru_raotai: bool,
	pub kanburi: bool,
	pub toipuutao: bool,
	pub sanrenkou: bool,
	pub sanshoku_tsuukan: bool,
	pub akadora_sanshoku: bool,
	pub isshoku_sanjun: bool,
	pub uumensai: bool,
	pub iipin_mouyue: bool,
	pub chuupin_raoyui: bool,
	pub kazoe_yakuman: bool,
	pub renhou: RulesRenhou,
	pub ishi_no_ue_ni_mo_sannen: bool,
	pub suurenkou: bool,
	pub isshoku_yonjun: bool,
	pub hyakuman_goku: bool,
	pub kouitten: bool,
	pub benikujaku: bool,
	pub heiiisou: bool,
	pub golden_gate_bridge: bool,
	pub touhoku_shinkansen: bool,
	pub dairin: bool,
	pub daichiishin: bool,
	/// When enabled, regular ryuuiisou is considered to require hatsu.
	pub chinryuusou: bool,
}

/// Determines whether a pair of a wind that is both the seat wind and the round wind scores 2 fu or 4 fu.
#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
#[repr(u8)]
pub enum RulesDoubleWindPair {
	TwoFu = 2,
	FourFu = 4,
}

/// Determines how renhou is scored.
#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
pub enum RulesRenhou {
	Off,
	Mangan,
	Haneman,
	Baiman,
	Sanbaiman,
	Yakuman,
}

/// Broken down score for a [`ScorableHand`].
///
/// `Default` impl sets all fields to 0.
#[derive(Copy)]
#[derive_const(Clone, Default, Eq, PartialEq)]
#[repr(C)]
pub struct Score {
	/// 20 for regular, 25 for chiitoi, 0 for kokushi musou.
	pub base: Fu,

	/// 2/4/8/16/32 fu for koutsu and kantsu.
	pub meld1: Fu,

	/// 2/4/8/16/32 fu for koutsu and kantsu.
	pub meld2: Fu,

	/// 2/4/8/16/32 fu for koutsu and kantsu.
	pub meld3: Fu,

	/// 2/4/8/16/32 fu for koutsu and kantsu.
	pub meld4: Fu,

	/// 2/4 fu for yakuhai pair.
	pub pair: Fu,

	/// 2 fu for kanchan / penchan / tanki.
	pub wait: Fu,

	/// 2 fu for winning by tsumo except if pinfu.
	pub tsumo: Fu,

	/// 10 fu for winning by ron with a closed hand.
	pub menzen_kafu: Fu,

	/// 2 fu for a non-menzen hand with no fu other than 20 base fu.
	pub open_pinfu: Fu,

	pub rounding: Fu,

	pub mentsumo: Han,

	/// 1 han for riichi, 2 han for double riichi.
	pub riichi: Han,

	pub ippatsu: Han,

	pub pinfu: Han,

	pub iipeikou: Han,

	pub haitei: Han,

	pub houtei: Han,

	pub rinshan: Han,

	pub chankan: Han,

	pub tanyao: Han,

	pub yakuhai_ton: Han,
	pub yakuhai_nan: Han,
	pub yakuhai_shaa: Han,
	pub yakuhai_pei: Han,
	pub yakuhai_haku: Han,
	pub yakuhai_hatsu: Han,
	pub yakuhai_chun: Han,

	pub tsubame_gaeshi: Han,

	pub shiiaru_raotai: Han,

	pub kanburi: Han,

	pub toipuutao: Han,

	pub chanta: Han,

	pub sanshoku_doujun: Han,

	pub ittsuu: Han,

	pub toitoi: Han,

	pub sanankou: Han,

	pub sanshoku_doukou: Han,

	pub sankantsu: Han,

	pub chiitoi: Han,

	pub honroutou: Han,

	pub shousangen: Han,

	pub sanrenkou: Han,

	pub sanshoku_tsuukan: Han,

	pub akadora_sanshoku: Han,

	pub uumensai: Han,

	pub honitsu: Han,

	pub junchan: Han,

	pub ryanpeikou: Han,

	pub isshoku_sanjun: Han,

	pub iipin_mouyue: Han,
	pub chuupin_raoyui: Han,

	pub chinitsu: Han,

	pub renhou_mangan: Han,
	pub renhou_haneman: Han,
	pub renhou_baiman: Han,
	pub renhou_sanbaiman: Han,

	pub dora: Han,

	pub nukidora: Han,

	pub kazoe_yakuman: Yakuman,

	pub kokushi_musou: Yakuman,

	pub suuankou: Yakuman,

	pub daisangen: Yakuman,

	pub shousuushii: Yakuman,

	pub daisuushii: Yakuman,

	pub tsuuiisou: Yakuman,

	pub chinroutou: Yakuman,

	pub ryuuiisou: Yakuman,

	pub chuuren_poutou: Yakuman,

	pub suukantsu: Yakuman,

	pub tenhou: Yakuman,

	pub chiihou: Yakuman,

	pub renhou_yakuman: Yakuman,

	pub ishi_no_ue_ni_mo_sannen: Yakuman,

	pub suurenkou: Yakuman,

	pub daisharin: Yakuman,
	pub daichikurin: Yakuman,
	pub daisuurin: Yakuman,

	pub isshoku_yonjun: Yakuman,

	pub hyakuman_goku: Yakuman,

	pub kouitten: Yakuman,

	pub benikujaku: Yakuman,

	pub heiiisou: Yakuman,

	pub golden_gate_bridge: Yakuman,

	pub touhoku_shinkansen: Yakuman,

	pub daichiishin: Yakuman,

	pub chinryuusou: Yakuman,
}

/// Newtype of the number of fu in a [`Score`] or [`ScoreAggregate`].
#[derive(Copy, Debug)]
#[derive_const(Clone, Default, Eq, PartialEq)]
#[repr(transparent)]
pub struct Fu(pub u8);

/// Newtype of the number of han in a [`Score`] or [`ScoreAggregate`].
#[derive(Copy, Debug)]
#[derive_const(Clone, Default, Eq, PartialEq)]
#[repr(transparent)]
pub struct Han(pub u8);

/// Newtype of the number of yakuman in a [`Score`] or [`ScoreAggregate`].
#[derive(Copy, Debug)]
#[derive_const(Clone, Default, Eq, PartialEq)]
#[repr(transparent)]
pub struct Yakuman(pub u8);

/// Aggregated score for a [`ScorableHand`].
///
/// Create this with [`Score::to_aggregate`].
#[derive(Copy, Debug)]
#[derive_const(Clone, Eq, PartialEq)]
pub struct ScoreAggregate {
	pub fu: Fu,
	pub han: Han,
	pub yakuman: Yakuman,
	pub kiriage_mangan: bool,
	pub bazoro: Han,
}

/// The points to be taken from all players identified by their positions relative to the current player.
#[derive(Copy, Debug)]
#[derive_const(Clone, Default, Eq, PartialEq)]
#[repr(C)]
pub struct Points {
	/// Points from riichi sticks in play.
	pub riichi_bou: u32,
	/// Points to take from the right player.
	pub shimocha: u32,
	/// Points to take from the opposite player.
	pub toimen: u32,
	/// Points to take from the left player.
	pub kamicha: u32,
}

/// The points to be added or subtracted from all players identified by their seat winds.
#[derive(Copy, Debug)]
#[derive_const(Clone, Default, Eq, PartialEq)]
#[repr(C)]
pub struct PointsAbsolute {
	/// Points delta for the East seat player.
	pub ton: i32,
	/// Points delta for the South seat player.
	pub nan: i32,
	/// Points delta for the West seat player.
	pub shaa: i32,
	/// Points delta for the North seat player.
	pub pei: i32,
}

impl SeatRelative {
	/// Creates a `SeatRelative` for the `to` seat relative to the `from` seat.
	pub const fn of(from: WindTile, to: WindTile) -> Option<Self> {
		let diff = (to as u8).wrapping_sub(from as u8);
		let diff = (diff >> 2) & 0b11;
		let diff = diff.checked_sub(1)?;
		// Tested exhaustively in the `seat_relative_of` test.
		Some(unsafe { core::mem::transmute::<u8, SeatRelative>(diff) })
	}
}

impl WinningTileFrom {
	/// Returns the [`SeatRelative`] in this `WinningTileFrom`, if any.
	pub const fn ron_seat(self) -> Option<SeatRelative> {
		match self {
			Self::Haitei |
			Self::Rinshan |
			Self::Tenhou |
			Self::Chiihou |
			Self::Tsumo => None,

			Self::Houtei(seat) |
			Self::ChankanAnkan(seat) |
			Self::ChankanShouminkan(seat) |
			Self::Kanburi { seat, .. } |
			Self::Renhou { seat, .. } |
			Self::Ron { seat, .. } => Some(seat),
		}
	}

	const fn tsubame_gaeshi(self) -> bool {
		match self {
			Self::Kanburi { tsubame_gaeshi, .. } |
			Self::Renhou { tsubame_gaeshi, .. } |
			Self::Ron { tsubame_gaeshi, .. } => tsubame_gaeshi,
			_ => false,
		}
	}
}

impl ScorableHand {
	/// Returns `None` if the hand has no yaku.
	pub fn score(
		&self,
		rules: &Rules,
		doras: &Tile34MultiSet,
		round_wind: WindTile,
		seat_wind: WindTile,
		nukidora: u8,
		riichi: Riichi,
		winning_tile: Tile,
		winning_tile_from: WinningTileFrom,
	) -> Option<(Score, ScoreAggregate)> {
		let mut dora = None;
		let mut regular_yaku_cache = None;
		self.score_inner(
			rules,
			doras,
			round_wind,
			seat_wind,
			&mut dora,
			nukidora,
			riichi,
			winning_tile,
			winning_tile_from,
			&mut regular_yaku_cache,
		)
	}

	#[expect(clippy::bool_to_int_with_if)]
	fn score_inner(
		&self,
		rules: &Rules,
		doras: &Tile34MultiSet,
		round_wind: WindTile,
		seat_wind: WindTile,
		dora: &mut Option<Han>,
		nukidora: u8,
		riichi: Riichi,
		winning_tile: Tile,
		winning_tile_from: WinningTileFrom,
		regular_yaku_cache: &mut Option<ScorableHandRegularYakuCache>,
	) -> Option<(Score, ScoreAggregate)> {
		let mut score = Score::default();

		let tsumo_or_ron = TsumoOrRon::from(winning_tile_from);

		let (fu, is_menzen) = match self {
			Self::Regular(h) => {
				let ScorableHandRegularYaku {
					is_menzen,
					is_pinfu,
					peikou_isshoku_jun,
					chanta_routou,
					num_wind_yakuhai,
					is_dragon_yakuhai,
					is_shiiaru_raotai,
					iisou,
					is_sanshoku_doujun,
					ittsuukansen,
					is_toitoi,
					num_ankou,
					is_sanshoku_doukou,
					num_kantsu,
					suushii_sangen,
					num_renkou,
					is_akadora_sanshoku,
					uuhonchinitsu,
					num_chuuren_poutou,
					is_hyakuman_goku,
				} = h.yaku(round_wind, seat_wind, regular_yaku_cache);

				let is_ryanpeikou = matches!(peikou_isshoku_jun, PeikouIsshokuJun::Ryanpeikou) || (is_menzen && matches!(peikou_isshoku_jun, PeikouIsshokuJun::IsshokuYonjun));
				let peikou_isshoku_jun =
					if !rules.isshoku_yonjun && matches!(peikou_isshoku_jun, PeikouIsshokuJun::IsshokuYonjun) {
						PeikouIsshokuJun::IsshokuSanjun
					}
					else {
						peikou_isshoku_jun
					};
				let peikou_isshoku_jun =
					if !rules.isshoku_sanjun && matches!(peikou_isshoku_jun, PeikouIsshokuJun::IsshokuSanjun) {
						if is_menzen && !is_ryanpeikou {
							PeikouIsshokuJun::Iipeikou
						}
						else {
							PeikouIsshokuJun::None
						}
					}
					else {
						peikou_isshoku_jun
					};

				let iisou =
					if !rules.chinryuusou && matches!(iisou, Iisou::Chinryuusou) {
						Iisou::Ryuuiisou
					}
					else {
						iisou
					};

				let ittsuukansen =
					if !rules.touhoku_shinkansen && matches!(ittsuukansen, IttsuuKanSen::TouhokuShinkansen) {
						IttsuuKanSen::Ittsuu
					}
					else {
						ittsuukansen
					};

				let num_renkou =
					if !rules.suurenkou && matches!(num_renkou, NumRenkou::Suurenkou) {
						NumRenkou::Sanrenkou
					}
					else {
						num_renkou
					};
				let num_renkou =
					if !rules.sanrenkou && matches!(num_renkou, NumRenkou::Sanrenkou) {
						NumRenkou::Neither
					}
					else {
						num_renkou
					};

				score.base = Fu(20);

				[score.meld1, score.meld2, score.meld3, score.meld4] = h.melds_fu();

				score.pair = h.pair.fu(round_wind, seat_wind, rules);

				score.wait = h.wait.fu();

				// TODO: > In a few scoring variations, a win by rinshan kaihou is also ineligible for the +2 fu from tsumo.
				score.tsumo = Fu(if matches!(tsumo_or_ron, TsumoOrRon::Tsumo) && !is_pinfu { 2 } else { 0 });

				score.menzen_kafu = Fu(if matches!(tsumo_or_ron, TsumoOrRon::Ron) && is_menzen { 10 } else { 0 });

				let mut fu = score.fu().0;

				score.open_pinfu = Fu(if !is_menzen && fu == 20 { fu += 2; 2 } else { 0 });

				let rounded_fu = fu.next_multiple_of(10);
				score.rounding = Fu(rounded_fu - fu);

				score.pinfu = Han(if is_pinfu { 1 } else { 0 });
				score.iipeikou = Han(if matches!(peikou_isshoku_jun, PeikouIsshokuJun::Iipeikou) { 1 } else { 0 });
				score.chankan = Han(match winning_tile_from {
					// Only kokushi musou is allowed to chankan an ankan
					WinningTileFrom::ChankanAnkan(_) => return None,
					WinningTileFrom::ChankanShouminkan(_) => 1,
					_ => 0,
				});
				score.tanyao = Han(if chanta_routou.is_tanyao() && (rules.kuitan || is_menzen) { 1 } else { 0 });
				[score.yakuhai_ton, score.yakuhai_nan, score.yakuhai_shaa, score.yakuhai_pei] = num_wind_yakuhai.map(Han);
				[score.yakuhai_haku, score.yakuhai_hatsu, score.yakuhai_chun] = is_dragon_yakuhai.map(|result| Han(if result { 1 } else { 0 }));

				score.shiiaru_raotai = Han(if rules.shiiaru_raotai && is_shiiaru_raotai { 1 } else { 0 });
				score.toipuutao = Han(if rules.toipuutao && matches!(iisou, Iisou::Toipuutao) { 1 } else { 0 });

				score.chanta = Han(u8::from(chanta_routou.is_chanta()) << u8::from(is_menzen));
				score.sanshoku_doujun = Han(u8::from(is_sanshoku_doujun) << u8::from(is_menzen));
				score.ittsuu = Han(u8::from(matches!(ittsuukansen, IttsuuKanSen::Ittsuu)) << u8::from(is_menzen));
				score.toitoi = Han(if is_toitoi { 2 } else { 0 });
				score.sanankou = Han(if matches!(num_ankou, NumAnkou::Sanankou) { 2 } else { 0 });
				score.sanshoku_doukou = Han(if is_sanshoku_doukou { 2 } else { 0 });
				score.sankantsu = Han(if matches!(num_kantsu, NumKantsu::Sankantsu) { 2 } else { 0 });
				score.honroutou = Han(if chanta_routou.is_honroutou() { 2 } else { 0 });
				score.shousangen = Han(if matches!(suushii_sangen, SuushiiSangen::Shousangen) { 2 } else { 0 });

				score.sanrenkou = Han(if matches!(num_renkou, NumRenkou::Sanrenkou) { 2 } else { 0 });
				score.sanshoku_tsuukan = Han(u8::from(rules.sanshoku_tsuukan && matches!(ittsuukansen, IttsuuKanSen::SanshokuTsuukan)) << u8::from(is_menzen));
				score.akadora_sanshoku = Han(if rules.akadora_sanshoku && is_akadora_sanshoku { 2 } else { 0 });
				score.uumensai = Han(if rules.uumensai && matches!(uuhonchinitsu, UuHonChinitsu::Uumensai) { 2 } else { 0 });

				score.honitsu = Han(if matches!(uuhonchinitsu, UuHonChinitsu::Honitsu) { if is_menzen { 3 } else { 2 } } else { 0 });
				score.junchan = Han(if chanta_routou.is_junchan() { if is_menzen { 3 } else { 2 } } else { 0 });
				score.ryanpeikou = Han(if is_ryanpeikou { 3 } else { 0 });

				score.isshoku_sanjun = Han(if matches!(peikou_isshoku_jun, PeikouIsshokuJun::IsshokuSanjun) { if is_menzen { 3 } else { 2 } } else { 0 });

				score.chinitsu = Han(if matches!(uuhonchinitsu, UuHonChinitsu::Chinitsu) { if is_menzen { 6 } else { 5 } } else { 0 });

				score.suuankou = Yakuman(num_ankou.num_suuankou());
				score.daisangen = Yakuman(if matches!(suushii_sangen, SuushiiSangen::Daisangen) { 1 } else { 0 });
				score.shousuushii = Yakuman(if matches!(suushii_sangen, SuushiiSangen::Shousuushii) { 1 } else { 0 });
				score.daisuushii = Yakuman(if matches!(suushii_sangen, SuushiiSangen::Daisuushii) { 2 } else { 0 });
				score.tsuuiisou = Yakuman(if chanta_routou.is_tsuuiisou() { 1 } else { 0 });
				score.chinroutou = Yakuman(if chanta_routou.is_chinroutou() { 1 } else { 0 });
				score.ryuuiisou = Yakuman(if matches!(iisou, Iisou::Ryuuiisou) { 1 } else { 0 });
				score.chuuren_poutou = Yakuman(num_chuuren_poutou);
				score.suukantsu = Yakuman(if matches!(num_kantsu, NumKantsu::Suukantsu) { 1 } else { 0 });

				score.suurenkou = Yakuman(if rules.suurenkou && matches!(num_renkou, NumRenkou::Suurenkou) { 1 } else { 0 });
				score.isshoku_yonjun = Yakuman(if rules.isshoku_yonjun && matches!(peikou_isshoku_jun, PeikouIsshokuJun::IsshokuYonjun) { 1 } else { 0 });
				score.hyakuman_goku = Yakuman(if rules.hyakuman_goku && is_hyakuman_goku { 1 } else { 0 });
				score.kouitten = Yakuman(if rules.kouitten && matches!(iisou, Iisou::Kouitten) { 1 } else { 0 });
				score.benikujaku = Yakuman(if rules.benikujaku && matches!(iisou, Iisou::Benikujaku) { 1 } else { 0 });
				score.heiiisou = Yakuman(if rules.heiiisou && matches!(iisou, Iisou::Heiiisou) { 1 } else { 0 });
				score.golden_gate_bridge = Yakuman(if rules.golden_gate_bridge && matches!(ittsuukansen, IttsuuKanSen::GoldenGateBridge) { 1 } else { 0 });
				score.touhoku_shinkansen = Yakuman(if rules.touhoku_shinkansen && matches!(ittsuukansen, IttsuuKanSen::TouhokuShinkansen) { 1 } else { 0 });

				score.chinryuusou = Yakuman(if rules.chinryuusou && matches!(iisou, Iisou::Chinryuusou) { 2 } else { 0 });

				// Some yakuman supercede some regular yaku.
				//
				// Ref:
				// - https://riichi.wiki/index.php?title=Aotenjou&oldid=31332#Yakuman/Yaku_Compability
				// - https://ja.wikipedia.org/w/index.php?title=青天井ルール&oldid=112119310#青天井計算の計算例 (example 4)
				if score.suuankou.0 | score.daisuushii.0 | score.chinroutou.0 | score.suukantsu.0 != 0 {
					score.toitoi = Han(0);
				}
				if score.tsuuiisou.0 != 0 && rules.daichiishin {
					score.toitoi = Han(0);
				}
				if score.daisuushii.0 != 0 {
					score.yakuhai_ton = Han(0);
					score.yakuhai_nan = Han(0);
					score.yakuhai_shaa = Han(0);
					score.yakuhai_pei = Han(0);
				}
				if score.ryuuiisou.0 != 0 {
					score.honitsu = Han(0);
				}
				if score.chuuren_poutou.0 | score.chinryuusou.0 != 0 {
					score.chinitsu = Han(0);
				}
				// TODO: If suuankou tanki "is its own yakuman", then suuankou supercedes mentsumo.

				(rounded_fu, is_menzen)
			},

			Self::Chiitoi(h) => {
				let ScorableHandChiitoiYaku {
					is_toipuutao,
					chanta_routou,
					is_akadora_sanshoku,
					uuhonchinitsu,
					dairin_heiiisou,
				} = h.yaku();

				score.base = Fu(25);

				score.tanyao = Han(if chanta_routou.is_tanyao() { 1 } else { 0 });

				score.toipuutao = Han(if rules.toipuutao && is_toipuutao { 1 } else { 0 });

				score.chiitoi = Han(2);

				score.honroutou = Han(if chanta_routou.is_honroutou() { 2 } else { 0 });

				score.akadora_sanshoku = Han(if rules.akadora_sanshoku && is_akadora_sanshoku { 2 } else { 0 });
				score.uumensai = Han(if rules.uumensai && matches!(uuhonchinitsu, UuHonChinitsu::Uumensai) { 2 } else { 0 });

				score.honitsu = Han(if matches!(uuhonchinitsu, UuHonChinitsu::Honitsu) { 3 } else { 0 });

				score.chinitsu = Han(if matches!(uuhonchinitsu, UuHonChinitsu::Chinitsu) { 6 } else { 0 });

				score.tsuuiisou = Yakuman(if chanta_routou.is_tsuuiisou() { 1 } else { 0 });

				score.daisharin = Yakuman(if rules.dairin && matches!(dairin_heiiisou, DairinHeiiisou::Daisharin) { 1 } else { 0 });
				score.daichikurin = Yakuman(if rules.dairin && matches!(dairin_heiiisou, DairinHeiiisou::Daichikurin) { 1 } else { 0 });
				score.daisuurin = Yakuman(if rules.dairin && matches!(dairin_heiiisou, DairinHeiiisou::Daisuurin) { 1 } else { 0 });

				score.heiiisou = Yakuman(if rules.heiiisou && matches!(dairin_heiiisou, DairinHeiiisou::Heiiisou) { 1 } else { 0 });

				(score.daichiishin, score.tsuuiisou) =
					if rules.daichiishin && matches!(dairin_heiiisou, DairinHeiiisou::Daichiishin) {
						(Yakuman(2), Yakuman(0))
					}
					else {
						(Yakuman(0), score.tsuuiisou)
					};

				(25, true)
			},

			Self::KokushiMusou(h) => {
				if !rules.kokushi_musou_can_chankan_ankan && matches!(winning_tile_from, WinningTileFrom::ChankanAnkan(_)) {
					return None;
				}

				score.base = Fu(20);

				score.wait = Fu(2);

				score.tsumo = Fu(if matches!(tsumo_or_ron, TsumoOrRon::Tsumo) { 2 } else { 0 });

				score.menzen_kafu = Fu(if matches!(tsumo_or_ron, TsumoOrRon::Ron) { 10 } else { 0 });

				let fu = score.base.0 + score.wait.0 + score.tsumo.0 + score.menzen_kafu.0;
				let rounded_fu = fu.next_multiple_of(10);
				score.rounding = Fu(rounded_fu - fu);

				score.chankan = Han(if matches!(winning_tile_from, WinningTileFrom::ChankanAnkan(_) | WinningTileFrom::ChankanShouminkan(_)) { 1 } else { 0 });

				score.kokushi_musou = Yakuman(h.num_kokushi_musou());

				(rounded_fu, true)
			},
		};

		score.mentsumo = Han(if is_menzen && matches!(tsumo_or_ron, TsumoOrRon::Tsumo) { 1 } else { 0 });

		(score.haitei, score.iipin_mouyue) =
			if matches!(winning_tile_from, WinningTileFrom::Haitei) {
				if rules.iipin_mouyue && winning_tile == t!(1p) {
					(Han(0), Han(5))
				}
				else {
					(Han(1), Han(0))
				}
			}
			else {
				(Han(0), Han(0))
			};
		(score.houtei, score.chuupin_raoyui) =
			if matches!(winning_tile_from, WinningTileFrom::Houtei(_)) {
				if rules.chuupin_raoyui && winning_tile == t!(9p) {
					(Han(0), Han(5))
				}
				else {
					(Han(1), Han(0))
				}
			}
			else {
				(Han(0), Han(0))
			};
		score.rinshan = Han(if matches!(winning_tile_from, WinningTileFrom::Rinshan) { 1 } else { 0 });
		score.tsubame_gaeshi = Han(if rules.tsubame_gaeshi && winning_tile_from.tsubame_gaeshi() { 1 } else { 0 });
		score.kanburi = Han(if rules.kanburi && matches!(winning_tile_from, WinningTileFrom::Kanburi { .. }) { 1 } else { 0 });

		score.tenhou = Yakuman(if matches!(winning_tile_from, WinningTileFrom::Tenhou) { 1 } else { 0 });
		score.chiihou = Yakuman(if matches!(winning_tile_from, WinningTileFrom::Chiihou) { 1 } else { 0 });
		// Some yakuman supercede some regular yaku.
		//
		// Ref: https://riichi.wiki/index.php?title=Aotenjou&oldid=31332#Yakuman/Yaku_Compability
		if score.tenhou.0 | score.chiihou.0 != 0 {
			score.mentsumo = Han(0);
		}

		// Don't assign to `score` just yet, because we need to consider the non-renhou score separately, since renhou is exclusive with all other yaku and dora.
		// But we do need to calculate it here because it might be the only yaku of the hand, in which case we don't want to treat this as a no-yaku non-scoring hand.
		let renhou_han =
			if matches!(winning_tile_from, WinningTileFrom::Renhou { .. }) {
				match rules.renhou {
					RulesRenhou::Off => 0,
					RulesRenhou::Mangan => 5,
					RulesRenhou::Haneman => 6,
					RulesRenhou::Baiman => 8,
					RulesRenhou::Sanbaiman => 11,
					RulesRenhou::Yakuman => {
						score.renhou_yakuman = Yakuman(1);
						0
					},
				}
			}
			else {
				0
			};

		if let Riichi::Riichi { double, ippatsu } = riichi {
			// TODO: This isn't mentioned on riichi.wiki, but given the other cases where yakuman supercede implied yaku,
			// it seems logical that ishi no ue ni mo sannen supercedes (double) riichi.
			//
			// But does it also supercede haitei / houtei? Technically neither is individually guaranteed to occur, but one of the two is guaranteed to occur.
			if rules.ishi_no_ue_ni_mo_sannen && double && matches!(winning_tile_from, WinningTileFrom::Haitei | WinningTileFrom::Houtei(_)) {
				score.ishi_no_ue_ni_mo_sannen = Yakuman(1);
				score.haitei = Han(0);
				score.houtei = Han(0);
			}
			else {
				score.riichi = Han(if double { 2 } else { 1 });
			}

			score.ippatsu = Han(if ippatsu { 1 } else { 0 });
		}

		score.clamp_yakuman(rules.double_yakuman);

		// No han and no yakuman => no yaku => cannot score.
		// Note that even 13+ dora cannot create kazoe yakuman by themselves, so we only want to consider non-dora han here.
		let yaku_han = score.han().0;
		let mut yakuman = score.yakuman().0;
		if yaku_han == 0 && renhou_han == 0 && yakuman == 0 {
			return None;
		}

		let dora = *dora.get_or_insert_with(|| {
			let result = self.dora_match(doras) + doras.get(t!(N)) * nukidora;
			Han(result)
		});
		score.dora = dora;
		score.nukidora = Han(nukidora);

		let han = yaku_han + dora.0 + nukidora;

		// Kazoe yakuman does not stack with other yakuman.
		if rules.kazoe_yakuman && yakuman == 0 && yaku_han > 0 && han >= 13 {
			score.kazoe_yakuman = Yakuman(1);
			yakuman += 1;
		}

		if yakuman == 0 && (yaku_han == 0 || han < renhou_han) {
			score.clear_han();
			let dest = match rules.renhou {
				RulesRenhou::Mangan => &mut score.renhou_mangan,
				RulesRenhou::Haneman => &mut score.renhou_haneman,
				RulesRenhou::Baiman => &mut score.renhou_baiman,
				RulesRenhou::Sanbaiman => &mut score.renhou_sanbaiman,
				RulesRenhou::Off | RulesRenhou::Yakuman => unsafe { core::hint::unreachable_unchecked(); },
			};
			*dest = Han(renhou_han);
		}

		let score_aggregate = ScoreAggregate {
			fu: Fu(fu),
			han: Han(han),
			yakuman: Yakuman(yakuman),
			bazoro: rules.bazoro,
			kiriage_mangan: rules.kiriage_mangan,
		};

		Some((score, score_aggregate))
	}
}

impl ScorableHandRegular {
	fn melds_fu(&self) -> [Fu; 4] {
		let (ds, ts) = self.melds_simd();

		let is_kan_kou = core::simd::cmp::SimdPartialOrd::simd_le(ds, core::simd::Simd::splat(3));
		let fu = core::simd::Select::select(is_kan_kou, core::simd::Simd::splat(1_u8), core::simd::Simd::splat(0_u8));

		let fu = fu << (core::simd::Simd::splat(4) - ds);

		let masks = Tile::masks(Tile::offsets(ts));
		let is_terminal_or_honor = core::simd::cmp::SimdPartialEq::simd_ne(Tile34Set::TERMINALS_AND_HONORS.simd_splat() & masks, core::simd::Simd::splat(0));
		let fu = fu << core::simd::Select::select(is_terminal_or_honor, core::simd::Simd::splat(1_u8), core::simd::Simd::splat(0_u8));

		fu.to_array().map(Fu)
	}
}

impl ScorableHandRegularWait {
	const fn fu(self) -> Fu {
		// Micro-optimization: Using a `match` compiles to a bitmask and shift too, but the bitmask stores eight bits per element
		// and thus requires a `lui; addi` sequence on RV to generate the bitmask. This manual impl does it shorter.
		//
		// Tested exhaustively in the `scorable_hand_regular_wait_fu` test.
		Fu((0b0011010 >> (self as u8)) & 0b10)
	}
}

impl ScorableHandRegularPair {
	const fn fu(self, round_wind: WindTile, seat_wind: WindTile, rules: &Rules) -> Fu {
		Fu((self.inner.num_yakuhai(round_wind, seat_wind) * 2).min(rules.double_wind_pair as u8))
	}
}

const impl From<WinningTileFrom> for TsumoOrRon {
	fn from(wtf: WinningTileFrom) -> Self {
		if wtf.ron_seat().is_some() {
			Self::Ron
		}
		else {
			Self::Tsumo
		}
	}
}

impl Score {
	const NUM_FU_FIELDS: usize = 11;
	const NUM_HAN_FIELDS: usize = 48;
	const NUM_YAKUMAN_FIELDS: usize = 28;

	/// - `riichi_bou`: Number of riichi sticks in play (1000 points each). Note that it is the caller's responsibility to consider atamahane in case of multiple rons.
	/// - `honba`: Number of round repeat sticks in play (300 points each in yonma, 200 points each in sanma).
	/// - `daisangen_sekinin_barai`: Set to `Some(seat)` if `seat` had provided the third open dragon meld of this player's daisangen.
	/// - `daisuushii_sekinin_barai`: Set to `Some(seat)` if `seat` had provided the fourth open wind meld of this player's daisuushii.
	/// - `suukantsu_sekinin_barai`: Set to `Some(seat)` if `seat` had provided the fourth kantsu of this player's suukantsu.
	/// - `rinshan_sekinin_barai`: Set to `Some(seat)` if `seat` had dealt into this player's rinshan.
	pub fn score(
		self,
		game_type: GameType,
		rules: &Rules,
		riichi_bou: u8,
		honba: u8,
		seat_wind: WindTile,
		ron_seat: Option<SeatRelative>,
		daisangen_sekinin_barai: Option<SeatRelative>,
		daisuushii_sekinin_barai: Option<SeatRelative>,
		suukantsu_sekinin_barai: Option<SeatRelative>,
		rinshan_sekinin_barai: Option<SeatRelative>,
	) -> Points {
		fn score_inner(points: &mut Points, seat_wind: WindTile, ron_seat: Option<SeatRelative>, basic_points: u32) {
			if let Some(seat) = ron_seat {
				// If dealer, 6x from ron'd player.
				// If non-dealer, 4x from ron'd player.
				let ron = (basic_points * if seat_wind == tw!(E) { 6 } else { 4 }).next_multiple_of(100);
				points[seat] += ron;
			}
			else {
				// If dealer, 2x from each non-dealer.
				// If non-dealer, 2x from dealer, 1x from each other non-dealer.
				let single = basic_points.next_multiple_of(100);
				let double = (basic_points * 2).next_multiple_of(100);
				points.shimocha += if matches!(seat_wind, tw!(E | N)) { double } else { single };
				points.toimen += if matches!(seat_wind, tw!(E | W)) { double } else { single };
				points.kamicha += if matches!(seat_wind, tw!(E | S)) { double } else { single };
			}
		}

		fn sekinin_barai_inner(points: &mut Points, seat_wind: WindTile, ron_seat: Option<SeatRelative>, sekinin_barai: SeatRelative, yakuman: u8) {
			let basic_points = u32::from(yakuman) * 8000;
			let ron_half = basic_points * if seat_wind == tw!(E) { 3 } else { 2 };
			if let Some(seat) = ron_seat {
				// Treated as ron, then split equally between ron'd player and sekinin barai player.
				// If dealer, 3x from ron'd player and 3x from sekinin barai player.
				// If non-dealer, 2x from ron'd player and 2x from sekinin barai player.
				points[seat] += ron_half;
				points[sekinin_barai] += ron_half;
			}
			else {
				// Treated as ron from the sekinin barai player.
				// If dealer, 6x from sekinin barai player.
				// If non-dealer, 4x from sekinin barai player.
				points[sekinin_barai] += ron_half * 2;
			}
		}

		let honba_multiplier = u32::from(honba) * rules.honba_points;

		let daisangen_sekinin_barai = daisangen_sekinin_barai.filter(|_| self.daisangen.0 != 0);
		let daisuushii_sekinin_barai = daisuushii_sekinin_barai.filter(|_| self.daisuushii.0 != 0);
		let suukantsu_sekinin_barai = suukantsu_sekinin_barai.filter(|_| self.suukantsu.0 != 0);
		let rinshan_sekinin_barai = rinshan_sekinin_barai.filter(|_| self.rinshan.0 != 0);

		let ron_seat = ron_seat.or(rinshan_sekinin_barai);

		let mut points = Points { riichi_bou: u32::from(riichi_bou) * rules.riichi_bou_points, ..Default::default() };

		let mut yakuman = self.yakuman().0;
		if yakuman == 0 {
			let basic_points = match self.han().0 {
				0 => 0,
				han @ 1..=5 => {
					let basic_points = ((u32::from(self.fu().0) << rules.bazoro.0) << han).min(2000);
					if rules.kiriage_mangan && basic_points >= 1920 {
						2000
					}
					else {
						basic_points
					}
				},
				// haneman
				6..=7 => 3000,
				// baiman
				8..=10 => 4000,
				// sanbaiman
				11.. => 6000,
			};
			score_inner(&mut points, seat_wind, ron_seat, basic_points);

			if let Some(seat) = ron_seat {
				// Honba penalty paid by ron'd player.
				let honba_points = honba_multiplier * match game_type { GameType::Yonma => 3, GameType::Sanma => 2 };
				points[seat] += honba_points;
			}
			else {
				// Honba penalty shared equally by all other players.
				let honba_points = honba_multiplier;
				points.shimocha += honba_points;
				points.toimen += honba_points;
				points.kamicha += honba_points;
			}
		}
		else {
			if let Some(sekinin_barai) = daisangen_sekinin_barai {
				yakuman -= self.daisangen.0;
				sekinin_barai_inner(&mut points, seat_wind, ron_seat, sekinin_barai, self.daisangen.0);
			}
			if let Some(sekinin_barai) = daisuushii_sekinin_barai {
				yakuman -= self.daisuushii.0;
				sekinin_barai_inner(&mut points, seat_wind, ron_seat, sekinin_barai, self.daisuushii.0);
			}
			if let Some(sekinin_barai) = suukantsu_sekinin_barai {
				yakuman -= self.suukantsu.0;
				sekinin_barai_inner(&mut points, seat_wind, ron_seat, sekinin_barai, self.suukantsu.0);
			}
			score_inner(&mut points, seat_wind, ron_seat, u32::from(yakuman) * 8000);

			// Sekinin barai player pays full honba penalty regardless of tsumo or ron.
			let honba_seat = daisangen_sekinin_barai.or(daisuushii_sekinin_barai).or(suukantsu_sekinin_barai).or(ron_seat);
			if let Some(seat) = honba_seat {
				// Honba penalty paid by this player.
				let honba_points = honba_multiplier * match game_type { GameType::Yonma => 3, GameType::Sanma => 2 };
				points[seat] += honba_points;
			}
			else {
				// Honba penalty shared equally by all other players.
				let honba_points = honba_multiplier;
				points.shimocha += honba_points;
				points.toimen += honba_points;
				points.kamicha += honba_points;
			}
		}

		if matches!(game_type, GameType::Sanma) && let Some(north_seat) = SeatRelative::of(seat_wind, tw!(N)) {
			points[north_seat] = 0;
		}

		points
	}

	pub fn to_aggregate(self, rules: &Rules) -> ScoreAggregate {
		let fu = self.fu();
		let han = self.han();
		let yakuman = self.yakuman();
		ScoreAggregate {
			fu,
			han,
			yakuman,
			bazoro: rules.bazoro,
			kiriage_mangan: rules.kiriage_mangan,
		}
	}

	fn fu(&self) -> Fu {
		let this = unsafe { &*<*const Self>::cast::<ScoreParts>(self) };
		let fu = core::simd::Simd::from_array(this.fu);
		let fu = core::simd::num::SimdUint::reduce_sum(fu);
		Fu(fu)
	}

	fn han(&self) -> Han {
		let this = unsafe { &*<*const Self>::cast::<ScoreParts>(self) };
		let han = core::simd::Simd::from_array(this.han);
		let han = core::simd::num::SimdUint::reduce_sum(han);
		Han(han)
	}

	fn yakuman(&self) -> Yakuman {
		let this = unsafe { &*<*const Self>::cast::<ScoreParts>(self) };
		let yakuman = core::simd::Simd::from_array(this.yakuman);
		let yakuman = core::simd::num::SimdUint::reduce_sum(yakuman);
		Yakuman(yakuman)
	}

	fn clamp_yakuman(&mut self, double_yakuman: bool) {
		if double_yakuman {
			return;
		}

		// Micro-optimization: The `core::simd` version generates IR that corresponds to `yakuman.simd_ne(splat(0)).to_simd()`,
		// instead of `@llvm.umin.v*i8`, which is fine for x86_64, but on RVV generates `vmsne.vi 0; vmerge.vim 1` instead of just using `vminu.vx`.
		// So we write the RVV version manually.
		cfg_select! {
			all(target_arch = "riscv64", target_feature = "v") => unsafe {
				let this = &mut *<*mut Self>::cast::<ScoreParts>(self);
				core::arch::asm!(
					"vsetivli zero, {num_yakuman_fields}, e8, m{num_yakuman_fields_lmul}, ta, ma",
					"vle8.v v8, ({this_yakuman})",
					"vminu.vx v8, v8, {one}",
					"vse8.v v8, ({this_yakuman})",

					num_yakuman_fields = const Self::NUM_YAKUMAN_FIELDS,
					num_yakuman_fields_lmul = const crate::rvv_lmul::<u8>(Self::NUM_YAKUMAN_FIELDS),
					this_yakuman = in(reg) &raw mut this.yakuman,
					one = in(reg) 1_usize,
					out("v8") _,
					out("v9") _,
					options(nostack),
				);
			},

			_ => {
				let this = unsafe { &mut *<*mut Self>::cast::<ScoreParts>(self) };
				let yakuman = core::simd::Simd::from_array(this.yakuman);
				let yakuman = core::simd::cmp::SimdOrd::simd_min(yakuman, core::simd::Simd::splat(1));
				this.yakuman = yakuman.to_array();
			},
		}
	}

	fn clear_han(&mut self) {
		let this = unsafe { &mut *<*mut Self>::cast::<ScoreParts>(self) };
		this.han = [0; _];
	}
}

impl core::fmt::Debug for Score {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		macro_rules! fmt_inner {
			($f:ident, $($field:ident ,)*) => {
				$(
					if self.$field.0 > 0 {
						$f.field(stringify!($field), &self.$field);
					}
				)*
			};
		}

		let mut f = f.debug_struct("Score");
		fmt_inner!(
			f,
			base,
			meld1, meld2, meld3, meld4, pair,
			wait, tsumo, menzen_kafu, open_pinfu,
			rounding,
			mentsumo, riichi, ippatsu, pinfu, iipeikou,
			haitei, houtei, rinshan, chankan, tanyao,
			yakuhai_ton, yakuhai_nan, yakuhai_shaa, yakuhai_pei, yakuhai_haku, yakuhai_hatsu, yakuhai_chun,
			tsubame_gaeshi, shiiaru_raotai, kanburi, toipuutao,
			chanta, sanshoku_doujun, ittsuu,
			toitoi, sanankou, sanshoku_doukou, sankantsu, chiitoi, honroutou, shousangen,
			sanrenkou, sanshoku_tsuukan, akadora_sanshoku, uumensai,
			honitsu, junchan, ryanpeikou,
			isshoku_sanjun,
			iipin_mouyue, chuupin_raoyui,
			chinitsu,
			renhou_mangan, renhou_haneman, renhou_baiman, renhou_sanbaiman,
			dora, nukidora,
			kazoe_yakuman, kokushi_musou, suuankou, daisangen, shousuushii, daisuushii, tsuuiisou, chinroutou, ryuuiisou, chuuren_poutou, suukantsu, tenhou, chiihou,
			renhou_yakuman, ishi_no_ue_ni_mo_sannen, suurenkou, daisharin, daichikurin, daisuurin, isshoku_yonjun, hyakuman_goku, kouitten, benikujaku, heiiisou, golden_gate_bridge, touhoku_shinkansen,
			daichiishin, chinryuusou,
		);
		f.finish()
	}
}

impl core::fmt::Display for Score {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		macro_rules! fmt_inner {
			($f:ident, $($field:ident ,)*) => {
				const _ASSERT_ALL_FIELDS_LISTED: () = {
					let mut i = 0;
					$(
						assert!(core::mem::offset_of!(Score, $field) == i + 1 + usize::from(i >= Score::NUM_FU_FIELDS - 2));
						i += 1;
					)*
					_ = i;
				};

				const STRINGS: &str = concat!($(", ", stringify!($field), ": "),*);
				const NUM_FIELDS: usize = Score::NUM_FU_FIELDS - 2 + Score::NUM_HAN_FIELDS + Score::NUM_YAKUMAN_FIELDS;
				#[expect(clippy::cast_possible_truncation)]
				const FIELD_STR_STARTS: [u16; NUM_FIELDS + 1] = {
					const FIELD_STR_LENS: [u8; NUM_FIELDS] = [$(concat!(", ", stringify!($field), ": ").len() as u8),*];

					let mut result = [0; _];
					let mut i = 1;
					while i <= NUM_FIELDS {
						result[i] = result[i - 1] + u16::from(FIELD_STR_LENS[i - 1]);
						i += 1;
					}
					result
				};

				fn non_zero_mask<const N: usize>(arr: &[u8; N]) -> u64 {
					// Neither the RV code path nor the `core::simd` code path can handle masks bigger than 64-bit.
					const fn assert_n_valid<const N: usize>() { assert!(N <= 64); }

					assert_n_valid::<N>();

					#[expect(clippy::cast_possible_truncation)]
					let max_mask = (0b1_u64.unbounded_shl(N as u32).wrapping_sub(1));

					let result = cfg_select! {
						all(target_arch = "riscv64", target_feature = "v") => unsafe {
							let mut result: u64;
							core::arch::asm!(
								".if {n} < 32",
								"vsetivli zero, {n}, e8, m{e8xn_lmul}, ta, ma",
								".else",
								"li {scratch}, {n}",
								"vsetvli zero, {scratch}, e8, m{e8xn_lmul}, ta, ma",
								".endif",
								"vle8.v v8, ({arr})",
								"vmsne.vi v0, v8, 0",
								"vsetivli zero, 1, e64, m1, ta, ma",
								"vmv.x.s {result}, v0",

								n = const N,
								scratch = out(reg) _,
								e8xn_lmul = const crate::rvv_lmul::<u8>(N),
								arr = in(reg) arr,
								result = lateout(reg) result,
								out("v0") _,
								out("v8") _,
								out("v9") _,
								out("v10") _,
								out("v11") _,
								options(nostack, pure, readonly),
							);
							result & max_mask
						},

						_ => {{
							let elements = core::simd::Simd::from_array(*arr);
							let result = core::simd::cmp::SimdPartialEq::simd_ne(elements, core::simd::Simd::splat(0));
							result.to_bitmask()
						}},
					};
					unsafe { core::hint::assert_unchecked(result <= max_mask); }
					result
				}

				unsafe fn field_str(field: usize) -> &'static str {
					unsafe { core::hint::assert_unchecked(field < FIELD_STR_STARTS.len() - 1); }
					let field_str_start = usize::from(FIELD_STR_STARTS[field]);
					let field_str_end = usize::from(FIELD_STR_STARTS[field + 1]);
					unsafe { STRINGS.get_unchecked(field_str_start..field_str_end) }
				}

				$f.write_str("base: ")?;
				self.base.fmt($f)?;

				let this = unsafe { &*<*const Self>::cast::<ScoreParts>(self) };

				let fu_non_zero = non_zero_mask(&this.fu);
				// Clear `base` and `rounding` flags.
				let mut fu_non_zero = fu_non_zero & !0b1 & !(0b1 << (Self::NUM_FU_FIELDS - 1));
				while let Some(i) = fu_non_zero.lowest_one() {
					fu_non_zero &= !(0b1 << i);
					let i = i as usize;
					unsafe { core::hint::assert_unchecked(0 < i && i < this.fu.len()); }
					let field = i - 1;
					let field_str = unsafe { field_str(field) };
					$f.write_str(field_str)?;
					Fu(this.fu[i]).fmt($f)?;
				}

				let mut han_non_zero = non_zero_mask(&this.han);
				while let Some(i) = han_non_zero.lowest_one() {
					han_non_zero &= !(0b1 << i);
					let i = i as usize;
					unsafe { core::hint::assert_unchecked(i < this.han.len()); }
					let field = i + Self::NUM_FU_FIELDS - 2;
					let field_str = unsafe { field_str(field) };
					$f.write_str(field_str)?;
					Han(this.han[i]).fmt($f)?;
				}

				let mut yakuman_non_zero = non_zero_mask(&this.yakuman);
				while let Some(i) = yakuman_non_zero.lowest_one() {
					yakuman_non_zero &= !(0b1 << i);
					let i = i as usize;
					unsafe { core::hint::assert_unchecked(i < this.yakuman.len()); }
					let field = i + Self::NUM_FU_FIELDS + Self::NUM_HAN_FIELDS - 2;
					let field_str = unsafe { field_str(field) };
					$f.write_str(field_str)?;
					Yakuman(this.yakuman[i]).fmt($f)?;
				}
			};
		}

		fmt_inner!(
			f,
			meld1, meld2, meld3, meld4, pair,
			wait, tsumo, menzen_kafu, open_pinfu,
			// rounding intentionally ignored
			mentsumo, riichi, ippatsu, pinfu, iipeikou,
			haitei, houtei, rinshan, chankan, tanyao,
			yakuhai_ton, yakuhai_nan, yakuhai_shaa, yakuhai_pei, yakuhai_haku, yakuhai_hatsu, yakuhai_chun,
			tsubame_gaeshi, shiiaru_raotai, kanburi, toipuutao,
			chanta, sanshoku_doujun, ittsuu,
			toitoi, sanankou, sanshoku_doukou, sankantsu, chiitoi, honroutou, shousangen,
			sanrenkou, sanshoku_tsuukan, akadora_sanshoku, uumensai,
			honitsu, junchan, ryanpeikou,
			isshoku_sanjun,
			iipin_mouyue, chuupin_raoyui,
			chinitsu,
			renhou_mangan, renhou_haneman, renhou_baiman, renhou_sanbaiman,
			dora, nukidora,
			kazoe_yakuman, kokushi_musou, suuankou, daisangen, shousuushii, daisuushii, tsuuiisou, chinroutou, ryuuiisou, chuuren_poutou, suukantsu, tenhou, chiihou,
			renhou_yakuman, ishi_no_ue_ni_mo_sannen, suurenkou, daisharin, daichikurin, daisuurin, isshoku_yonjun, hyakuman_goku, kouitten, benikujaku, heiiisou, golden_gate_bridge, touhoku_shinkansen,
			daichiishin, chinryuusou,
		);
		Ok(())
	}
}

#[repr(C)]
struct ScoreParts {
	fu: [u8; Score::NUM_FU_FIELDS],
	han: [u8; Score::NUM_HAN_FIELDS],
	yakuman: [u8; Score::NUM_YAKUMAN_FIELDS],
}

assert_size_of!(Score, core::mem::size_of::<ScoreParts>());

impl Rules {
	/// Creates a `Rules` for the ruleset of Mahjong Soul with local yaku enabled.
	pub const fn mahjong_soul_local_yaku() -> Self {
		Self {
			tsubame_gaeshi: true,
			shiiaru_raotai: true,
			kanburi: true,
			sanrenkou: true,
			uumensai: true,
			isshoku_sanjun: true,
			iipin_mouyue: true,
			chuupin_raoyui: true,
			renhou: RulesRenhou::Yakuman,
			ishi_no_ue_ni_mo_sannen: true,
			dairin: true,
			daichiishin: true,
			..Default::default()
		}
	}

	/// Creates a `Rules` for the ruleset of Riichi City with local yaku enabled.
	pub const fn riichi_city_local_yaku() -> Self {
		Self {
			tsubame_gaeshi: true,
			shiiaru_raotai: true,
			kanburi: true,
			toipuutao: true,
			sanrenkou: true,
			sanshoku_tsuukan: true,
			akadora_sanshoku: true,
			uumensai: true,
			isshoku_sanjun: true,
			renhou: RulesRenhou::Yakuman,
			ishi_no_ue_ni_mo_sannen: true,
			suurenkou: true,
			dairin: true,
			isshoku_yonjun: true,
			hyakuman_goku: true,
			kouitten: true,
			benikujaku: true,
			heiiisou: true,
			golden_gate_bridge: true,
			touhoku_shinkansen: true,
			daichiishin: true,
			chinryuusou: true,
			..Default::default()
		}
	}

	/// Creates a `Rules` for the rulset of Tenhou.net ranked matches.
	pub const fn tenhou() -> Self {
		Self {
			double_yakuman: false,
			kokushi_musou_can_chankan_ankan: false,
			..Default::default()
		}
	}

	/// Creates a `Rules` for the rulset of Saikouisen matches.
	pub const fn saikouisen() -> Self {
		Self {
			double_wind_pair: RulesDoubleWindPair::TwoFu,
			double_yakuman: false,
			kiriage_mangan: true,
			kokushi_musou_can_chankan_ankan: false,
			..Default::default()
		}
	}
}

const impl Default for Rules {
	fn default() -> Self {
		Self {
			bazoro: Han(2),
			double_wind_pair: RulesDoubleWindPair::FourFu,
			double_yakuman: true,
			honba_points: 100,
			kiriage_mangan: false,
			kokushi_musou_can_chankan_ankan: true,
			kuitan: true,
			riichi_bou_points: 1000,

			tsubame_gaeshi: false,
			shiiaru_raotai: false,
			kanburi: false,
			toipuutao: false,
			sanrenkou: false,
			sanshoku_tsuukan: false,
			akadora_sanshoku: false,
			isshoku_sanjun: false,
			uumensai: false,
			iipin_mouyue: false,
			chuupin_raoyui: false,
			kazoe_yakuman: true,
			renhou: RulesRenhou::Off,
			ishi_no_ue_ni_mo_sannen: false,
			suurenkou: false,
			isshoku_yonjun: false,
			hyakuman_goku: false,
			kouitten: false,
			benikujaku: false,
			heiiisou: false,
			golden_gate_bridge: false,
			touhoku_shinkansen: false,
			dairin: false,
			daichiishin: false,
			chinryuusou: false,
		}
	}
}

impl core::fmt::Display for Fu {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		self.0.fmt(f)?;
		f.write_str(" fu")
	}
}

impl core::fmt::Display for Han {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		self.0.fmt(f)?;
		f.write_str(" han")
	}
}

impl core::fmt::Display for Yakuman {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		// Micro-optimization: `f.write_str(match self.duplicate { ... })` causes each string to be stored as a separate constant
		// and generates a jump table to load the corresponding constant and length.
		// Making a single string and calculating the start and length using arithmetic avoids the LUT.
		const STRINGS: &str = "\
			?????????????????\
			yakuman??????????\
			double yakuman???\
			triple yakuman???\
			quadruple yakuman\
			quintuple yakuman\
			sextuple yakuman?\
		";

		let n = self.0;
		if n <= 6 {
			let start = usize::from(n * 17);
			let len =
				16
				+ usize::from(n <= 5)
				- usize::from(n <= 3) * 3
				- usize::from(n <= 1) * 7
				- usize::from(n == 0) * 7;
			let end = start + len;
			// Micro-optimization: rustc does not notice that all the ranges are valid and emits a str slice check, so assert that they are valid.
			unsafe { core::hint::assert_unchecked(start <= end); }
			unsafe { core::hint::assert_unchecked(end <= STRINGS.len()); }
			let s = &STRINGS[start..end];
			f.write_str(s)
		}
		else {
			n.fmt(f)?;
			f.write_str(" yakuman")
		}
	}
}

const impl Default for ScoreAggregate {
	fn default() -> Self {
		Self {
			fu: Fu(0),
			han: Han(0),
			yakuman: Yakuman(0),
			bazoro: Han(2),
			kiriage_mangan: false,
		}
	}
}

impl core::fmt::Display for ScoreAggregate {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		// Micro-optimization: Combine the branches for haneman+ by reusing the same string constant for all of them, with a little arithmetic to calculate
		// the start and end of the corresponding substring.
		const SUFFIX_STRINGS: &str = " haneman?? baiman??? sanbaiman";

		if self.yakuman.0 > 0 {
			self.yakuman.fmt(f)
		}
		else {
			self.han.fmt(f)?;
			f.write_str(" ")?;
			self.fu.fmt(f)?;
			match self.han.0 {
				han @ 1..=5 if
					let basic_points = (u32::from(self.fu.0) << self.bazoro.0) << han &&
					let mangan_threshold = 2000 - u32::from(self.kiriage_mangan) * 80 &&
					basic_points >= mangan_threshold =>
						f.write_str(" mangan"),

				han @ 6.. => {
					let start = (2 - usize::from(han <= 10) - usize::from(han <= 7)) * 10;
					let len = 10 - usize::from(han <= 10) * 3 + usize::from(han <= 7);
					let end = start + len;
					unsafe { core::hint::assert_unchecked(end <= SUFFIX_STRINGS.len()); }
					f.write_str(&SUFFIX_STRINGS[start..end])
				},

				_ => Ok(()),
			}
		}
	}
}

impl Points {
	/// Returns the sum of points gained by this player.
	pub const fn total(self) -> u32 {
		self.riichi_bou + self.shimocha + self.toimen + self.kamicha
	}

	/// Returns the points to be added or subtracted from all players, identified by their seat winds.
	///
	/// The given seat wind of the current player is used to derive the seat winds of the other players.
	pub const fn to_absolute(self, seat_wind: WindTile) -> PointsAbsolute {
		let mut result = core::mem::MaybeUninit::<PointsAbsolute>::uninit();
		{
			let result = result.as_mut_ptr();
			let me = (seat_wind as u8 - tw!(E) as u8) >> 2;
			let shimocha = (me + 1) % 4;
			let toimen = (me + 2) % 4;
			let kamicha = (me + 3) % 4;
			let me = unsafe { (&raw mut (*result).ton).add(me.into()) };
			let shimocha = unsafe { (&raw mut (*result).ton).add(shimocha.into()) };
			let toimen = unsafe { (&raw mut (*result).ton).add(toimen.into()) };
			let kamicha = unsafe { (&raw mut (*result).ton).add(kamicha.into()) };
			unsafe {
				me.write(self.total().cast_signed());
				shimocha.write(-(self.shimocha.cast_signed()));
				toimen.write(-(self.toimen.cast_signed()));
				kamicha.write(-(self.kamicha.cast_signed()));
			}
		}
		unsafe { result.assume_init() }
	}
}

impl core::fmt::Display for Points {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		let mut first = true;
		if self.shimocha != 0 {
			f.write_str("shimocha: ")?;
			self.shimocha.fmt(f)?;
			first = false;
		}
		if self.toimen != 0 {
			f.write_str(&", toimen: "[(usize::from(first) * 2)..])?;
			self.toimen.fmt(f)?;
			first = false;
		}
		if self.kamicha != 0 {
			f.write_str(&", kamicha: "[(usize::from(first) * 2)..])?;
			self.kamicha.fmt(f)?;
		}
		Ok(())
	}
}

const impl core::ops::Index<SeatRelative> for Points {
	type Output = u32;

	fn index(&self, seat: SeatRelative) -> &Self::Output {
		let seats = unsafe { <*const Self>::byte_add(self, core::mem::offset_of!(Self, shimocha)) };
		let seats = <*const Self>::cast::<u32>(seats);
		let seats = unsafe { seats.add(seat as usize) };
		unsafe { &*seats }
	}
}

const impl core::ops::IndexMut<SeatRelative> for Points {
	fn index_mut(&mut self, seat: SeatRelative) -> &mut Self::Output {
		let seats = unsafe { <*mut Self>::byte_add(self, core::mem::offset_of!(Self, shimocha)) };
		let seats = <*mut Self>::cast::<u32>(seats);
		let seat = unsafe { seats.add(seat as usize) };
		unsafe { &mut *seat }
	}
}

impl core::fmt::Display for PointsAbsolute {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		let mut first = true;
		if self.ton != 0 {
			write!(f, "{:+}", self.ton)?;
			first = false;
		}
		if self.nan != 0 {
			f.write_str(&", nan: "[(usize::from(first) * 2)..])?;
			write!(f, "{:+}", self.nan)?;
			first = false;
		}
		if self.shaa != 0 {
			f.write_str(&", shaa: "[(usize::from(first) * 2)..])?;
			write!(f, "{:+}", self.shaa)?;
			first = false;
		}
		if self.pei != 0 {
			f.write_str(&", pei: "[(usize::from(first) * 2)..])?;
			write!(f, "{:+}", self.pei)?;
		}
		Ok(())
	}
}

const impl core::ops::Index<WindTile> for PointsAbsolute {
	type Output = i32;

	fn index(&self, wind: WindTile) -> &Self::Output {
		let seats = unsafe { <*const Self>::byte_add(self, core::mem::offset_of!(Self, ton)) };
		let seats = <*const Self>::cast::<i32>(seats);
		let wind = (wind as usize - tw!(E) as usize) >> 2;
		let seats = unsafe { seats.add(wind) };
		unsafe { &*seats }
	}
}

const impl core::ops::IndexMut<WindTile> for PointsAbsolute {
	fn index_mut(&mut self, wind: WindTile) -> &mut Self::Output {
		let seats = unsafe { <*mut Self>::byte_add(self, core::mem::offset_of!(Self, ton)) };
		let seats = <*mut Self>::cast::<i32>(seats);
		let wind = (wind as usize - tw!(E) as usize) >> 2;
		let seats = unsafe { seats.add(wind) };
		unsafe { &mut *seats }
	}
}

impl HandStable {
	/// Convenience function to calculate all [`ScorableHand`]s from the given `HandStable` and winning [`Tile`]
	/// and return the one with the highest aggregate score.
	///
	/// Returns `None` if none of the scorable hands have any yaku.
	///
	/// This is a wrapper around [`HandStable::into_scorable_hands`](Self::into_scorable_hands) and [`ScorableHand::score`].
	/// See their docs for more details.
	pub fn max_score(
		self,
		rules: &Rules,
		doras: &Tile34MultiSet,
		round_wind: WindTile,
		seat_wind: WindTile,
		nukidora: u8,
		riichi: Riichi,
		winning_tile: Tile,
		winning_tile_from: WinningTileFrom,
	) -> Option<(ScorableHand, Score, ScoreAggregate)> {
		let mut dora = None;
		let mut regular_yaku_cache = None;
		self.into_scorable_hands(winning_tile, winning_tile_from.into())
			.filter_map(|hand| {
				let (score, score_aggregate) = hand.score_inner(
					rules,
					doras,
					round_wind,
					seat_wind,
					&mut dora,
					nukidora,
					riichi,
					winning_tile,
					winning_tile_from,
					&mut regular_yaku_cache,
				)?;
				Some((hand, score, score_aggregate))
			})
			.max_by(|&(_, score1, score_aggregate1), &(_, score2, score_aggregate2)|
				score_aggregate1.yakuman.0.cmp(&score_aggregate2.yakuman.0)
				.then_with(|| score_aggregate1.han.0.cmp(&score_aggregate2.han.0))
				.then_with(|| score_aggregate1.fu.0.cmp(&score_aggregate2.fu.0))
				.then_with(|| score1.rounding.0.cmp(&score2.rounding.0).reverse())
			)
	}
}

#[cfg(test)]
#[coverage(off)]
mod tests {
	extern crate std;

	use super::*;

	#[test]
	fn seat_relative_of() {
		for (seat_wind, target, expected) in [
			(tw!(E), tw!(E), None),
			(tw!(E), tw!(S), Some(SeatRelative::Shimocha)),
			(tw!(E), tw!(W), Some(SeatRelative::Toimen)),
			(tw!(E), tw!(N), Some(SeatRelative::Kamicha)),
			(tw!(S), tw!(E), Some(SeatRelative::Kamicha)),
			(tw!(S), tw!(S), None),
			(tw!(S), tw!(W), Some(SeatRelative::Shimocha)),
			(tw!(S), tw!(N), Some(SeatRelative::Toimen)),
			(tw!(W), tw!(E), Some(SeatRelative::Toimen)),
			(tw!(W), tw!(S), Some(SeatRelative::Kamicha)),
			(tw!(W), tw!(W), None),
			(tw!(W), tw!(N), Some(SeatRelative::Shimocha)),
			(tw!(N), tw!(E), Some(SeatRelative::Shimocha)),
			(tw!(N), tw!(S), Some(SeatRelative::Toimen)),
			(tw!(N), tw!(W), Some(SeatRelative::Kamicha)),
			(tw!(N), tw!(N), None),
		] {
			let actual = SeatRelative::of(seat_wind, target);
			assert_eq!(actual, expected);
		}
	}

	#[test]
	fn scorable_hand_regular_wait_fu() {
		assert_eq!(ScorableHandRegularWait::Tanki.fu(), Fu(2));
		assert_eq!(ScorableHandRegularWait::Shanpon.fu(), Fu(0));
		assert_eq!(ScorableHandRegularWait::Penchan.fu(), Fu(2));
		assert_eq!(ScorableHandRegularWait::Kanchan.fu(), Fu(2));
		assert_eq!(ScorableHandRegularWait::RyanmenLow.fu(), Fu(0));
		assert_eq!(ScorableHandRegularWait::RyanmenHigh.fu(), Fu(0));
	}

	// Ref: https://riichi.wiki/index.php?title=Japanese_mahjong_scoring_rules&oldid=31200
	//
	// > Each value to be paid is rounded up to the nearest 100. Because of how this rounding works,
	// > the totals for tsumo and ron do not always match. For example, a 1 han 30 fu hand scores 240 basic points.
	// > Without rounding, a ron would score 960 points, and a tsumo would also score 240+240+480 = 960 points.
	// > As each individual player's payment is rounded, ron scores 1000, and tsumo scores 300+300+500 = 1100, or 100 more than ron.
	#[test]
	fn score_rounding() {
		let score = Score { base: Fu(30), riichi: Han(1), ..Default::default() };
		assert_eq!(score.to_aggregate(&Default::default()), ScoreAggregate { fu: Fu(30), han: Han(1), yakuman: Yakuman(0), ..Default::default() });

		let points = score.score(GameType::Yonma, &Default::default(), 0, 0, tw!(S), Some(SeatRelative::Shimocha), None, None, None, None);
		assert_eq!(points, Points { shimocha: 960_u32.next_multiple_of(100), ..Default::default() });
		assert_eq!(points.total(), 960_u32.next_multiple_of(100));

		let points = score.score(GameType::Yonma, &Default::default(), 0, 0, tw!(S), None, None, None, None, None);
		assert_eq!(points, Points { shimocha: 240_u32.next_multiple_of(100), toimen: 240_u32.next_multiple_of(100), kamicha: 480_u32.next_multiple_of(100), ..Default::default() });
		assert_eq!(points.total(), 240_u32.next_multiple_of(100) + 240_u32.next_multiple_of(100) + 480_u32.next_multiple_of(100));
	}

	// Ref: https://riichi.wiki/index.php?title=Japanese_mahjong_scoring_rules&oldid=31200
	//
	// > Win by Non-dealer Ron
	#[test]
	fn scoring_rules1() {
		let game_type = GameType::Yonma;
		let round_wind = tw!(E);
		let seat_wind = tw!(S);
		let hand = make_hand!(1s 2s 3s 5s 6s 9s 9s { minkou R R R } { minjun 1s 2s 3s });
		let winning_tile = t!(4s);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou R R R } { minjun 1s 2s 3s } { anjun 1s 2s 3s } { minjun 4s 5s 6s ryanmen_low } { 9s 9s }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			round_wind,
			seat_wind,
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(4),
			rounding: Fu(6),
			yakuhai_chun: Han(1),
			honitsu: Han(2),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 4, 10)), han: Han(2 + 1), yakuman: Yakuman(0), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None).total(),
			3900,
		);
	}

	// Ref: https://riichi.wiki/index.php?title=Japanese_mahjong_scoring_rules&oldid=31200
	//
	// > Win by Non-dealer Tsumo
	#[test]
	fn scoring_rules2() {
		let game_type = GameType::Yonma;
		let round_wind = tw!(E);
		let seat_wind = tw!(S);
		let hand = make_hand!(6p 6p 7p 7p 8p 9s 9s 9s G G { ankan 1m 1m 1m 1m });
		let winning_tile = t!(8p);
		let winning_tile_from = WinningTileFrom::Tsumo;
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan 1m 1m 1m 1m } { anjun 6p 7p 8p } { ankou 9s 9s 9s } { anjun 6p 7p 8p ryanmen_high } { G G }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			round_wind,
			seat_wind,
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld3: Fu(8),
			pair: Fu(2),
			tsumo: Fu(2),
			rounding: Fu(6),
			mentsumo: Han(1),
			iipeikou: Han(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 32 + 8 + 2 + 2, 10)), han: Han(1 + 1), yakuman: Yakuman(0), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None).total(),
			2240_u32.next_multiple_of(100) + 2 * 1120_u32.next_multiple_of(100),
		);
	}

	// Ref: Riichi City: Mahjong Academy -> Lexicon -> High Score Rule
	//
	// Chiitoi vs ryanpeikou
	#[test]
	fn high_score_rule1() {
		let winning_tile = t!(8s);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Toimen, tsubame_gaeshi: false };
		let hand = make_hand!(G G 7m 7m 8m 8m 9m 9m 6s 6s 7s 7s 8s);
		let (hand, score, _) = HandStable::from(hand).max_score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 7m 8m 9m } { anjun 7m 8m 9m } { anjun 6s 7s 8s } { minjun 6s 7s 8s ryanmen_high } { G G }).into());
		assert_eq!(score, Score {
			base: Fu(20),
			pair: Fu(2),
			menzen_kafu: Fu(10),
			rounding: Fu(8),
			ryanpeikou: Han(3),
			..Default::default()
		});
	}

	// Ref: Riichi City: Mahjong Academy -> Lexicon -> High Score Rule
	//
	// Pinfu vs sanshoku doujun
	#[test]
	fn high_score_rule2() {
		let winning_tile = t!(6s);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Toimen, tsubame_gaeshi: false };
		let hand = make_hand!(5m 6m 7m 5p 6p 7p 4s 4s 5s 5s 6s 7s 7s);
		let (hand, score, _) = HandStable::from(hand).max_score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 5m 6m 7m } { anjun 5p 6p 7p } { anjun 5s 6s 7s } { minjun 5s 6s 7s kanchan } { 4s 4s }).into());
		assert_eq!(score, Score {
			base: Fu(20),
			wait: Fu(2),
			menzen_kafu: Fu(10),
			rounding: Fu(8),
			iipeikou: Han(1),
			tanyao: Han(1),
			sanshoku_doujun: Han(2),
			..Default::default()
		});
	}

	// Ref: Riichi City: Mahjong Academy -> Lexicon -> High Score Rule
	//
	// Pinfu vs ittsuu
	#[test]
	fn high_score_rule3() {
		let winning_tile = t!(7p);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Toimen, tsubame_gaeshi: false };
		let hand = make_hand!(1p 2p 3p 4p 4p 5p 5p 6p 6p 7p 7p 8p 9p);
		let (hand, score, _) = HandStable::from(hand).max_score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 1p 2p 3p } { anjun 4p 5p 6p } { anjun 4p 5p 6p } { minjun 7p 8p 9p penchan } { 7p 7p }).into());
		assert_eq!(score, Score {
			base: Fu(20),
			wait: Fu(2),
			menzen_kafu: Fu(10),
			rounding: Fu(8),
			iipeikou: Han(1),
			ittsuu: Han(2),
			chinitsu: Han(6),
			..Default::default()
		});
	}

	// Ref: Riichi City: Mahjong Academy -> Lexicon -> High Score Rule
	//
	// Sanankou vs junchan + pinfu + iipeikou
	#[test]
	fn high_score_rule4() {
		let winning_tile = t!(9m);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Toimen, tsubame_gaeshi: false };
		let hand = make_hand!(1p 1p 1p 2p 2p 2p 3p 3p 3p 7m 8m 9m 9m);
		let (hand, score, _) = HandStable::from(hand).max_score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 1p 2p 3p } { anjun 1p 2p 3p } { anjun 1p 2p 3p } { minjun 7m 8m 9m ryanmen_high } { 9m 9m }).into());
		assert_eq!(score, Score {
			base: Fu(20),
			menzen_kafu: Fu(10),
			pinfu: Han(1),
			iipeikou: Han(1),
			junchan: Han(3),
			..Default::default()
		});
	}

	// Ref: Riichi City: Mahjong Academy -> Lexicon -> High Score Rule
	//
	// Ryanmen vs kanchan, ron
	#[test]
	fn high_score_rule5() {
		let winning_tile = t!(2m);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Toimen, tsubame_gaeshi: false };
		let hand = make_hand!(1m 2m 3m 3m 4m 6m 6m 7p 7p 7p { minkou N N N });
		let (hand, score, _) = HandStable::from(hand).max_score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(N),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou N N N } { anjun 2m 3m 4m } { ankou 7p 7p 7p } { minjun 1m 2m 3m kanchan } { 6m 6m }).into());
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(4),
			meld3: Fu(4),
			wait: Fu(2),
			yakuhai_pei: Han(1),
			..Default::default()
		});
		assert_eq!(score.to_aggregate(&Default::default()), ScoreAggregate { fu: Fu(30), han: Han(1), yakuman: Yakuman(0), ..Default::default() });
	}

	// Ref: Riichi City: Mahjong Academy -> Lexicon -> High Score Rule
	//
	// Ryanmen vs kanchan, tsumo
	#[test]
	fn high_score_rule6() {
		let winning_tile = t!(2m);
		let winning_tile_from = WinningTileFrom::Tsumo;
		let hand = make_hand!(1m 2m 3m 3m 4m 6m 6m 7p 7p 7p { minkou N N N });
		let (hand, score, _) = HandStable::from(hand).max_score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(N),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou N N N } { anjun 2m 3m 4m } { ankou 7p 7p 7p } { anjun 1m 2m 3m kanchan } { 6m 6m }).into());
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(4),
			meld3: Fu(4),
			wait: Fu(2),
			tsumo: Fu(2),
			rounding: Fu(8),
			yakuhai_pei: Han(1),
			..Default::default()
		});
		assert_eq!(score.to_aggregate(&Default::default()), ScoreAggregate { fu: Fu(40), han: Han(1), yakuman: Yakuman(0), ..Default::default() });
	}

	// Ref: https://riichi.wiki/index.php?title=Sankantsu&oldid=30997
	//
	// > At minimum, a hand with sankantsu is worth 2 han and 50 fu (3200 points), which is equivalent to 3 han and 25 fu.
	// > To reach the minimum score, it must have 3 open kan composed of simples (tiles 2-8).
	// > Each open simple kan is worth 8 fu, for a total of 24 additional fu to the base 20.
	// > The net total of 44 fu is rounded up to 50 fu.
	#[test]
	fn sankantsu() {
		let game_type = GameType::Yonma;
		let round_wind = tw!(E);
		let seat_wind = tw!(S);
		let hand = make_hand!(2p 3p 9p 9p { minkan 2m 2m 2m 2m } { minkan 3m 3m 3m 3m } { minkan 4m 4m 4m 4m });
		let winning_tile = t!(4p);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkan 2m 2m 2m 2m } { minkan 3m 3m 3m 3m } { minkan 4m 4m 4m 4m } { minjun 2p 3p 4p ryanmen_high } { 9p 9p }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			round_wind,
			seat_wind,
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(8),
			meld2: Fu(8),
			meld3: Fu(8),
			rounding: Fu(6),
			sankantsu: Han(2),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 8 + 8 + 8, 10)), han: Han(2), yakuman: Yakuman(0), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None).total(),
			3200,
		);
	}

	// Ref: https://riichi.wiki/index.php?title=Honroutou&oldid=29046
	//
	// > In toitoi form, honroutou is always worth a mangan at minimum.
	// > The lowest scoring hand would have 36 fu (20 fu for winning; 4 open terminal triplets, worth 4 fu each),
	// > which is then rounded up to 40 fu. A 4 han 40 fu hand scores mangan.
	#[test]
	fn honroutou1() {
		let hand = make_hand!(1p 1p 9s 9s { minkou 9m 9m 9m } { minkou N N N } { minkou W W W });
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let hands: std::vec::Vec<_> = t![1p, 9s].into_iter().flat_map(|winning_tile| {
			let hands: std::collections::BTreeSet<_> = hand.clone().into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			hands.into_iter().map(move |hand| (winning_tile, hand))
		}).collect();
		assert_eq!(hands[0].1, make_scorable_hand!({ minkou 9m 9m 9m } { minkou N N N } { minkou W W W } { minkou 1p 1p 1p shanpon } { 9s 9s }));
		assert_eq!(hands[1].1, make_scorable_hand!({ minkou 9m 9m 9m } { minkou N N N } { minkou W W W } { minkou 9s 9s 9s shanpon } { 1p 1p }));
		for (winning_tile, hand) in hands {
			let (score, score_aggregate) = ScorableHand::from(hand).score(
				&Default::default(),
				&Default::default(),
				tw!(E),
				tw!(E),
				0,
				Riichi::NotRiichi,
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				meld1: Fu(4),
				meld2: Fu(4),
				meld3: Fu(4),
				meld4: Fu(4),
				rounding: Fu(4),
				toitoi: Han(2),
				honroutou: Han(2),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 4 + 4 + 4 + 4, 10)), han: Han(2 + 2), yakuman: Yakuman(0), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		}
	}

	// Ref: https://riichi.wiki/index.php?title=Honroutou&oldid=29046
	//
	// > The lowest scoring honroutou is a chiitoitsu won by ron without riichi or dora.
	#[test]
	fn honroutou2() {
		let hand = make_hand!(9m 9m 1p 1p 1s 1s 9s 9s S S W W N);
		let winning_tile = t!(N);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ 9m 9m } { 1p 1p } { 1s 1s } { 9s 9s } { S S } { W W } { N N ron }).into());
		let (score, score_aggregate) = hand.score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(25),
			chiitoi: Han(2),
			honroutou: Han(2),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(25), han: Han(2 + 2), yakuman: Yakuman(0), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Shousangen&oldid=29049
	//
	// > Two examples scoring exactly 4 han 30 fu.
	#[test]
	fn shousangen1() {
		let hand = make_hand!(2p 3p 4p 3s 4s G G { minkou Wh Wh Wh } { minkou R R R });
		let winning_tile = t!(5s);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou Wh Wh Wh } { minkou R R R } { anjun 2p 3p 4p } { minjun 3s 4s 5s ryanmen_high } { G G }));

		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(4),
			meld2: Fu(4),
			pair: Fu(2),
			yakuhai_haku: Han(1),
			yakuhai_chun: Han(1),
			shousangen: Han(2),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 4 + 4 + 2, 10)), han: Han(1 + 1 + 2), yakuman: Yakuman(0), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Shousangen&oldid=29049
	#[test]
	fn shousangen2() {
		let hand = make_hand!(5m 6m 7m 1s 2s 3s G G R R { minkou Wh Wh Wh });
		let winning_tile = t!(G);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou Wh Wh Wh } { anjun 5m 6m 7m } { anjun 1s 2s 3s } { minkou G G G shanpon } { R R }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(4),
			meld4: Fu(4),
			pair: Fu(2),
			yakuhai_haku: Han(1),
			yakuhai_hatsu: Han(1),
			shousangen: Han(2),
			..Default::default()
		});

		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 4 + 4 + 2, 10)), han: Han(1 + 1 + 2), yakuman: Yakuman(0), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > Chinitsu with san ankou, riichi, tsumo, and some dora.
	#[test]
	fn kazoe_yakuman1() {
		let game_type = GameType::Yonma;
		let doras = t34multiset![9p].indicates_dora(game_type);
		let hand = make_hand!(1p 1p 1p 2p 3p 5p 5p 0p 7p 7p 7p 9p 9p);
		let winning_tile = t!(1p);
		let winning_tile_from = WinningTileFrom::Tsumo;
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 2);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankou 1p 1p 1p } { ankou 5p 5p 0p } { ankou 7p 7p 7p } { anjun 1p 2p 3p ryanmen_low } { 9p 9p }).into());
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 1p 2p 3p } { ankou 5p 5p 0p } { ankou 7p 7p 7p } { ankou 1p 1p 1p shanpon } { 9p 9p }).into());
		let (score, score_aggregate) = hand.score(
			&Default::default(),
			&doras,
			tw!(E),
			tw!(E),
			0,
			Riichi::Riichi { double: false, ippatsu: false },
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld2: Fu(4),
			meld3: Fu(4),
			meld4: Fu(8),
			tsumo: Fu(2),
			rounding: Fu(2),
			mentsumo: Han(1),
			riichi: Han(1),
			sanankou: Han(2),
			chinitsu: Han(6),
			dora: Han(5),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(40), han: Han(15), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > Riichi with 12+ dora
	#[test]
	fn kazoe_yakuman2() {
		let game_type = GameType::Yonma;
		let doras = t34multiset![4m, Wh, 2p, 2p, W, 4m].indicates_dora(game_type);
		let hand = make_hand!(3p 3p 3p 6p 7p 8p 1m 1m 6m 6m { ankan 5m 0m 5m 5m });
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };

		{
			let winning_tile = t!(1m);
			let mut hands: std::collections::BTreeSet<_> = hand.clone().into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			let hand = hands.pop_first().unwrap();
			assert_eq!(hand, make_scorable_hand!({ ankan 5m 0m 5m 5m } { ankou 3p 3p 3p } { anjun 6p 7p 8p } { minkou 1m 1m 1m shanpon } { 6m 6m }));
			let (score, score_aggregate) = ScorableHand::from(hand).score(
				&Default::default(),
				&doras,
				tw!(E),
				tw!(E),
				0,
				Riichi::Riichi { double: false, ippatsu: false },
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				meld1: Fu(16),
				meld2: Fu(4),
				meld4: Fu(4),
				menzen_kafu: Fu(10),
				rounding: Fu(6),
				riichi: Han(1),
				dora: Han(15),
				kazoe_yakuman: Yakuman(1),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(60), han: Han(16), yakuman: Yakuman(1), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		}

		{
			let winning_tile = t!(6m);
			let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			let hand = hands.pop_first().unwrap();
			assert_eq!(hand, make_scorable_hand!({ ankan 5m 0m 5m 5m } { ankou 3p 3p 3p } { anjun 6p 7p 8p } { minkou 6m 6m 6m shanpon } { 1m 1m }));
			let (score, score_aggregate) = ScorableHand::from(hand).score(
				&Default::default(),
				&doras,
				tw!(E),
				tw!(E),
				0,
				Riichi::Riichi { double: false, ippatsu: false },
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				meld1: Fu(16),
				meld2: Fu(4),
				meld4: Fu(2),
				menzen_kafu: Fu(10),
				rounding: Fu(8),
				riichi: Han(1),
				dora: Han(15),
				kazoe_yakuman: Yakuman(1),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(60), han: Han(16), yakuman: Yakuman(1), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		}
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > Chinitsu with ryanpeikou, tanyao, pinfu, riichi, and tsumo.
	#[test]
	fn kazoe_yakuman3() {
		let hand = make_hand!(2s 2s 3s 3s 4s 4s 5s 5s 6s 6s 7s 8s 8s);
		let winning_tile = t!(7s);
		let winning_tile_from = WinningTileFrom::Tsumo;
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 4);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 3s 4s 5s } { anjun 3s 4s 5s } { anjun 6s 7s 8s } { anjun 6s 7s 8s kanchan } { 2s 2s }).into());
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 2s 3s 4s } { anjun 2s 3s 4s } { anjun 6s 7s 8s } { anjun 6s 7s 8s kanchan } { 5s 5s }).into());
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ anjun 2s 3s 4s } { anjun 2s 3s 4s } { anjun 5s 6s 7s } { anjun 5s 6s 7s ryanmen_high } { 8s 8s }).into());
		let (score, score_aggregate) = hand.score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::Riichi { double: false, ippatsu: false },
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			mentsumo: Han(1),
			riichi: Han(1),
			pinfu: Han(1),
			tanyao: Han(1),
			ryanpeikou: Han(3),
			chinitsu: Han(6),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(20), han: Han(13), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ 2s 2s } { 3s 3s } { 4s 4s } { 5s 5s } { 6s 6s } { 8s 8s } { 7s 7s }).into());
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > Shousangen with haku, hatsu, toitoi, sanankou, honroutou, honitsu, and sankantsu
	#[test]
	fn kazoe_yakuman4() {
		let hand = make_hand!(1p 1p 1p R { ankan 9p 9p 9p 9p } { minkan Wh Wh Wh Wh } { ankan G G G G });
		let winning_tile = t!(R);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan 9p 9p 9p 9p } { minkan Wh Wh Wh Wh } { ankan G G G G } { ankou 1p 1p 1p } { R R ron }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld2: Fu(16),
			meld3: Fu(32),
			meld4: Fu(8),
			pair: Fu(2),
			wait: Fu(2),
			rounding: Fu(8),
			yakuhai_haku: Han(1),
			yakuhai_hatsu: Han(1),
			toitoi: Han(2),
			sanankou: Han(2),
			sankantsu: Han(2),
			honroutou: Han(2),
			shousangen: Han(2),
			honitsu: Han(2),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(120), han: Han(14), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > Shousangen with haku, chun, double ton, toitoi, sankantsu, rinshan kaihou, honitsu
	#[test]
	fn kazoe_yakuman5() {
		let hand = make_hand!(G { ankan Wh Wh Wh Wh } { minkan R R R R } { minkan E E E E } { minkou 8s 8s 8s });
		let winning_tile = t!(G);
		let winning_tile_from = WinningTileFrom::Rinshan;
		let hand = hand.into_scorable_hand(winning_tile, winning_tile_from.into()).unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan Wh Wh Wh Wh } { minkan R R R R } { minkan E E E E } { minkou 8s 8s 8s } { G G }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			tw!(E),
			tw!(E),
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld2: Fu(16),
			meld3: Fu(16),
			meld4: Fu(2),
			pair: Fu(2),
			wait: Fu(2),
			tsumo: Fu(2),
			rounding: Fu(8),
			rinshan: Han(1),
			yakuhai_ton: Han(2),
			yakuhai_haku: Han(1),
			yakuhai_chun: Han(1),
			toitoi: Han(2),
			sankantsu: Han(2),
			shousangen: Han(2),
			honitsu: Han(2),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(100), han: Han(13), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > The largest hand possible without regular yakuman
	// >
	// > Dealer in the east round
	// >
	// > 60 han with double riichi, houtei, haku, hatsu, double ton, sankantsu, toitoi, sanankou, shousangen, honroutou, honitsu, 20 dora, and 20 ura dora.
	#[test]
	fn kazoe_yakuman6() {
		let game_type = GameType::Yonma;
		let doras = t34multiset![9m, 9m, 9m, 9m, R, N, N, N, N, R].indicates_dora(game_type);
		let hand = make_hand!(G G R R { ankan 1m 1m 1m 1m } { ankan E E E E } { ankan Wh Wh Wh Wh });
		let winning_tile = t!(G);
		let winning_tile_from = WinningTileFrom::Houtei(SeatRelative::Shimocha);
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan 1m 1m 1m 1m } { ankan E E E E } { ankan Wh Wh Wh Wh } { minkou G G G shanpon } { R R }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&doras,
			tw!(E),
			tw!(E),
			0,
			Riichi::Riichi { double: true, ippatsu: false },
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld2: Fu(32),
			meld3: Fu(32),
			meld4: Fu(4),
			pair: Fu(2),
			menzen_kafu: Fu(10),
			rounding: Fu(8),
			riichi: Han(2),
			houtei: Han(1),
			yakuhai_ton: Han(2),
			yakuhai_haku: Han(1),
			yakuhai_hatsu: Han(1),
			toitoi: Han(2),
			sanankou: Han(2),
			sankantsu: Han(2),
			honroutou: Han(2),
			shousangen: Han(2),
			honitsu: Han(3),
			dora: Han(40),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(140), han: Han(60), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://riichi.wiki/index.php?title=Kazoe_yakuman&oldid=27957
	//
	// > The largest hand possible without regular yakuman
	// >
	// > South seat in the south round (only possible in sanma)
	// >
	// > 64 han with double riichi, houtei, haku, hatsu, double ton, sankantsu, toitoi, sanankou, shousangen, honroutou, honitsu, 20 dora, 20 ura dora, and 4 nukidora.
	#[test]
	fn kazoe_yakuman7() {
		let game_type = GameType::Sanma;
		let doras = t34multiset![9m, 9m, 9m, 9m, R, E, E, E, E, R].indicates_dora(game_type);
		let hand = make_hand!(G G R R { ankan 1m 1m 1m 1m } { ankan S S S S } { ankan Wh Wh Wh Wh });
		let winning_tile = t!(G);
		let winning_tile_from = WinningTileFrom::Houtei(SeatRelative::Shimocha);
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan 1m 1m 1m 1m } { ankan S S S S } { ankan Wh Wh Wh Wh } { minkou G G G shanpon } { R R }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&doras,
			tw!(S),
			tw!(S),
			4,
			Riichi::Riichi { double: true, ippatsu: false },
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld2: Fu(32),
			meld3: Fu(32),
			meld4: Fu(4),
			pair: Fu(2),
			menzen_kafu: Fu(10),
			rounding: Fu(8),
			riichi: Han(2),
			houtei: Han(1),
			yakuhai_nan: Han(2),
			yakuhai_haku: Han(1),
			yakuhai_hatsu: Han(1),
			toitoi: Han(2),
			sanankou: Han(2),
			sankantsu: Han(2),
			honroutou: Han(2),
			shousangen: Han(2),
			honitsu: Han(3),
			dora: Han(40),
			nukidora: Han(4),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(140), han: Han(64), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
	}

	// Ref: https://old.reddit.com/r/Mahjong/comments/ceotnt/kazoe_yakuman_with_only_yakuhai_and_12_dora/
	#[test]
	fn kazoe_yakuman8() {
		let game_type = GameType::Sanma;
		let doras = t34multiset![W, 1s, 2s, S].indicates_dora(game_type);
		let round_wind = tw!(S);
		// Seat wind is not visible in the screenshot, but based on the score it's the dealer wind (E).
		let seat_wind = tw!(E);
		let hand = make_hand!(6p 7p 8p 9s 9s S S { minkou 4p 4p 4p } { minkan 3s 3s 3s 3s });
		let winning_tile = t!(S);
		let winning_tile_from = WinningTileFrom::Tsumo;
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou 4p 4p 4p } { minkan 3s 3s 3s 3s } { anjun 6p 7p 8p } { ankou S S S shanpon } { 9s 9s }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&doras,
			round_wind,
			seat_wind,
			4,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(2),
			meld2: Fu(8),
			meld4: Fu(8),
			tsumo: Fu(2),
			yakuhai_nan: Han(1),
			dora: Han(8),
			nukidora: Han(4),
			kazoe_yakuman: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(u8::next_multiple_of(20 + 2 + 2 + 8 + 8, 10)), han: Han(13), yakuman: Yakuman(1), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None).total(),
			32000,
		);
	}

	// Ref: https://web.archive.org/web/20221214050908/https://cdn.discordapp.com/attachments/150412836500275200/513656427890475008/TIM20181118175603RGBnoiseLevel2.png
	//      from https://riichi.wiki/index.php?title=Mahjong_Soul&oldid=31233#Rules
	#[test]
	fn composite_yakuman() {
		let game_type = GameType::Yonma;
		let doras = t34multiset![3s].indicates_dora(game_type);
		let round_wind = tw!(S);
		let seat_wind = tw!(E);
		let hand = make_hand!(R { minkou S S S } { minkou E E E } { minkou N N N } { minkan W W W W });
		let winning_tile = t!(R);
		let winning_tile_from = WinningTileFrom::Tsumo;
		let hand = hand.into_scorable_hand(winning_tile, winning_tile_from.into()).unwrap();
		assert_eq!(hand, make_scorable_hand!({ minkou S S S } { minkou E E E } { minkou N N N } { minkan W W W W } { R R }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&doras,
			round_wind,
			seat_wind,
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(4),
			meld2: Fu(4),
			meld3: Fu(4),
			meld4: Fu(16),
			pair: Fu(2),
			wait: Fu(2),
			tsumo: Fu(2),
			rounding: Fu(6),
			daisuushii: Yakuman(2),
			tsuuiisou: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(60), han: Han(0), yakuman: Yakuman(3), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, Some(SeatRelative::Shimocha), None, None),
			Points { shimocha: 112000, toimen: 16000, kamicha: 16000, ..Default::default() },
		);
	}

	// Ref: https://mahjongsoul.game.yo-star.com/?paipu=200108-a85dc57e-3512-4995-81c0-18874087c8dc_a61983483
	//      from https://riichi.wiki/index.php?title=Mahjong_Soul&oldid=31233#Rules
	#[test]
	fn tenhou() {
		let game_type = GameType::Sanma;
		let doras = t34multiset![4s].indicates_dora(game_type);
		let round_wind = tw!(E);
		let seat_wind = tw!(E);
		let hand = make_hand!(1m 9m 1p 9p 9p 1s 9s E S W N Wh G R);
		let winning_tile = t!(R);
		let winning_tile_from = WinningTileFrom::Tenhou;
		let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands().collect();
		assert_eq!(hands.len(), 1);
		let hand = hands.pop_first().unwrap();
		assert_eq!(hand, make_scorable_hand!(1m 9m 1p 9p 1s 9s E S W N Wh G R 9p).into());
		let (score, score_aggregate) = hand.score(
			&Default::default(),
			&doras,
			round_wind,
			seat_wind,
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			wait: Fu(2),
			tsumo: Fu(2),
			rounding: Fu(6),
			tenhou: Yakuman(1),
			kokushi_musou: Yakuman(2),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(30), han: Han(0), yakuman: Yakuman(3), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 1, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
			Points { shimocha: 48100, toimen: 48100, ..Default::default() },
		);
	}

	// Ref: https://riichi.wiki/index.php?title=Aotenjou&oldid=31332#Extreme_scoring_examples
	//
	// > Kokushi musou
	#[test]
	fn aotenjou_kokushi_musou() {
		let game_type = GameType::Yonma;
		let round_wind = tw!(E);
		let seat_wind = tw!(E);
		let hand = make_hand!(1m 9m 9p 9p 1s 9s E S W N Wh G R);
		let winning_tile = t!(1p);

		{
			let winning_tile_from = WinningTileFrom::Tsumo;
			let mut hands: std::collections::BTreeSet<_> = hand.clone().into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			let hand = hands.pop_first().unwrap();
			assert_eq!(hand, make_scorable_hand!(1m 9m 9p 9p 1s 9s E S W N Wh G R 1p).into());
			let (score, score_aggregate) = hand.score(
				&Default::default(),
				&Default::default(),
				round_wind,
				seat_wind,
				0,
				Riichi::NotRiichi,
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				wait: Fu(2),
				tsumo: Fu(2),
				rounding: Fu(6),
				mentsumo: Han(1),
				kokushi_musou: Yakuman(1),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(30), han: Han(1), yakuman: Yakuman(1), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
			assert_eq!(
				score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
				Points { shimocha: 16000, toimen: 16000, kamicha: 16000, ..Default::default() },
			);
		}

		{
			let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
			let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			let hand = hands.pop_first().unwrap();
			assert_eq!(hand, make_scorable_hand!(1m 9m 9p 9p 1s 9s E S W N Wh G R 1p ron).into());
			let (score, score_aggregate) = hand.score(
				&Default::default(),
				&Default::default(),
				round_wind,
				seat_wind,
				0,
				Riichi::NotRiichi,
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				wait: Fu(2),
				menzen_kafu: Fu(10),
				rounding: Fu(8),
				kokushi_musou: Yakuman(1),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(40), han: Han(0), yakuman: Yakuman(1), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
			assert_eq!(
				score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
				Points { shimocha: 48000, ..Default::default() },
			);
		}
	}

	// Ref: https://riichi.wiki/index.php?title=Aotenjou&oldid=31332#Extreme_scoring_examples
	//
	// > Shousuushii + Tsuuiisou
	#[test]
	fn aotenjou_shousuushii_tsuuiihou() {
		let game_type = GameType::Yonma;
		let round_wind = tw!(E);
		let seat_wind = tw!(E);
		let hand = make_hand!(E E E S S W W R R R { minkou N N N });

		{
			let winning_tile = t!(S);
			let winning_tile_from = WinningTileFrom::Tsumo;
			let mut hands: std::collections::BTreeSet<_> = hand.clone().into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			let hand = hands.pop_first().unwrap();
			assert_eq!(hand, make_scorable_hand!({ minkou N N N } { ankou E E E } { ankou R R R } { ankou S S S shanpon } { W W }));
			let (score, score_aggregate) = ScorableHand::from(hand).score(
				&Default::default(),
				&Default::default(),
				round_wind,
				seat_wind,
				0,
				Riichi::NotRiichi,
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				meld1: Fu(4),
				meld2: Fu(8),
				meld3: Fu(8),
				meld4: Fu(8),
				tsumo: Fu(2),
				yakuhai_ton: Han(2),
				yakuhai_chun: Han(1),
				toitoi: Han(2),
				sanankou: Han(2),
				shousuushii: Yakuman(1),
				tsuuiisou: Yakuman(1),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(50), han: Han(7), yakuman: Yakuman(2), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
			assert_eq!(
				score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
				Points { shimocha: 32000, toimen: 32000, kamicha: 32000, ..Default::default() },
			);
		}

		{
			let winning_tile = t!(W);
			let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
			let mut hands: std::collections::BTreeSet<_> = hand.into_scorable_hands(winning_tile, winning_tile_from.into()).collect();
			assert_eq!(hands.len(), 1);
			let hand = hands.pop_first().unwrap();
			assert_eq!(hand, make_scorable_hand!({ minkou N N N } { ankou E E E } { ankou R R R } { minkou W W W shanpon } { S S }));
			let (score, score_aggregate) = ScorableHand::from(hand).score(
				&Default::default(),
				&Default::default(),
				round_wind,
				seat_wind,
				0,
				Riichi::NotRiichi,
				winning_tile,
				winning_tile_from,
			).unwrap();
			assert_eq!(score, Score {
				base: Fu(20),
				meld1: Fu(4),
				meld2: Fu(8),
				meld3: Fu(8),
				meld4: Fu(4),
				rounding: Fu(6),
				yakuhai_ton: Han(2),
				yakuhai_chun: Han(1),
				toitoi: Han(2),
				shousuushii: Yakuman(1),
				tsuuiisou: Yakuman(1),
				..Default::default()
			});
			assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(50), han: Han(5), yakuman: Yakuman(2), ..Default::default() });
			assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
			assert_eq!(
				score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
				Points { shimocha: 96000, ..Default::default() },
			);
		}
	}

	// Ref: https://riichi.wiki/index.php?title=Aotenjou&oldid=31332#Upper_limit
	#[test]
	fn aotenjou_upper_limit() {
		let game_type = GameType::Yonma;
		let doras = t34multiset![Wh, N, N, N, N, Wh, S, S, S, S].indicates_dora(game_type);
		let round_wind = tw!(E);
		let seat_wind = tw!(E);
		let hand = make_hand!(Wh { ankan E E E E } { ankan W W W W } { ankan G G G G } { ankan R R R R });
		let winning_tile = t!(Wh);
		let winning_tile_from = WinningTileFrom::Haitei;
		let hand = hand.into_scorable_hand(winning_tile, winning_tile_from.into()).unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan E E E E } { ankan W W W W } { ankan G G G G } { ankan R R R R } { Wh Wh }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&doras,
			round_wind,
			seat_wind,
			0,
			Riichi::Riichi { double: false, ippatsu: true },
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld2: Fu(32),
			meld3: Fu(32),
			meld4: Fu(32),
			pair: Fu(2),
			wait: Fu(2),
			tsumo: Fu(2),
			rounding: Fu(6),
			mentsumo: Han(1),
			riichi: Han(1),
			ippatsu: Han(1),
			haitei: Han(1),
			yakuhai_ton: Han(2),
			yakuhai_hatsu: Han(1),
			yakuhai_chun: Han(1),
			shousangen: Han(2),
			dora: Han(40),
			suuankou: Yakuman(2),
			tsuuiisou: Yakuman(1),
			suukantsu: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(160), han: Han(50), yakuman: Yakuman(4), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
			Points { shimocha: 64000, toimen: 64000, kamicha: 64000, ..Default::default() },
		);
	}

	// Ref: https://riichi.wiki/index.php?title=Aotenjou&oldid=31332#Maximum_fu
	#[test]
	fn aotenjou_maximum_fu() {
		let game_type = GameType::Yonma;
		let round_wind = tw!(S);
		let seat_wind = tw!(S);
		let hand = make_hand!(S { ankan N N N N } { ankan 9s 9s 9s 9s } { ankan G G G G } { ankan 1m 1m 1m 1m });
		let winning_tile = t!(S);
		let winning_tile_from = WinningTileFrom::Ron { seat: SeatRelative::Shimocha, tsubame_gaeshi: false };
		let hand = hand.into_scorable_hand(winning_tile, winning_tile_from.into()).unwrap();
		assert_eq!(hand, make_scorable_hand!({ ankan N N N N } { ankan 9s 9s 9s 9s } { ankan G G G G } { ankan 1m 1m 1m 1m } { S S ron }));
		let (score, score_aggregate) = ScorableHand::from(hand).score(
			&Default::default(),
			&Default::default(),
			round_wind,
			seat_wind,
			0,
			Riichi::NotRiichi,
			winning_tile,
			winning_tile_from,
		).unwrap();
		assert_eq!(score, Score {
			base: Fu(20),
			meld1: Fu(32),
			meld2: Fu(32),
			meld3: Fu(32),
			meld4: Fu(32),
			pair: Fu(4),
			wait: Fu(2),
			menzen_kafu: Fu(10),
			rounding: Fu(6),
			yakuhai_hatsu: Han(1),
			honroutou: Han(2),
			suuankou: Yakuman(2),
			suukantsu: Yakuman(1),
			..Default::default()
		});
		assert_eq!(score_aggregate, ScoreAggregate { fu: Fu(170), han: Han(3), yakuman: Yakuman(3), ..Default::default() });
		assert_eq!(score.to_aggregate(&Default::default()), score_aggregate);
		assert_eq!(
			score.score(game_type, &Default::default(), 0, 0, seat_wind, winning_tile_from.ron_seat(), None, None, None, None),
			Points { shimocha: 96000, ..Default::default() },
		);
	}

	#[test]
	fn score_display() {
		let score = Score {
			base: Fu(1),
			meld1: Fu(2),
			meld2: Fu(3),
			meld3: Fu(4),
			meld4: Fu(5),
			pair: Fu(6),
			wait: Fu(7),
			tsumo: Fu(8),
			menzen_kafu: Fu(9),
			open_pinfu: Fu(10),
			rounding: Fu(11),
			mentsumo: Han(101),
			riichi: Han(102),
			ippatsu: Han(103),
			pinfu: Han(104),
			iipeikou: Han(105),
			haitei: Han(106),
			houtei: Han(107),
			rinshan: Han(108),
			chankan: Han(109),
			tanyao: Han(110),
			yakuhai_ton: Han(111),
			yakuhai_nan: Han(112),
			yakuhai_shaa: Han(113),
			yakuhai_pei: Han(114),
			yakuhai_haku: Han(115),
			yakuhai_hatsu: Han(116),
			yakuhai_chun: Han(117),
			tsubame_gaeshi: Han(118),
			shiiaru_raotai: Han(119),
			kanburi: Han(120),
			toipuutao: Han(121),
			chanta: Han(122),
			sanshoku_doujun: Han(123),
			ittsuu: Han(124),
			toitoi: Han(125),
			sanankou: Han(126),
			sanshoku_doukou: Han(127),
			sankantsu: Han(128),
			chiitoi: Han(129),
			honroutou: Han(130),
			shousangen: Han(131),
			sanrenkou: Han(132),
			sanshoku_tsuukan: Han(133),
			akadora_sanshoku: Han(134),
			uumensai: Han(135),
			honitsu: Han(136),
			junchan: Han(137),
			ryanpeikou: Han(138),
			isshoku_sanjun: Han(139),
			iipin_mouyue: Han(140),
			chuupin_raoyui: Han(141),
			chinitsu: Han(142),
			renhou_mangan: Han(143),
			renhou_haneman: Han(144),
			renhou_baiman: Han(145),
			renhou_sanbaiman: Han(146),
			dora: Han(147),
			nukidora: Han(148),
			kazoe_yakuman: Yakuman(201),
			kokushi_musou: Yakuman(202),
			suuankou: Yakuman(203),
			daisangen: Yakuman(204),
			shousuushii: Yakuman(205),
			daisuushii: Yakuman(206),
			tsuuiisou: Yakuman(207),
			chinroutou: Yakuman(208),
			ryuuiisou: Yakuman(209),
			chuuren_poutou: Yakuman(210),
			suukantsu: Yakuman(211),
			tenhou: Yakuman(212),
			chiihou: Yakuman(213),
			renhou_yakuman: Yakuman(214),
			ishi_no_ue_ni_mo_sannen: Yakuman(215),
			suurenkou: Yakuman(216),
			daisharin: Yakuman(217),
			daichikurin: Yakuman(218),
			daisuurin: Yakuman(219),
			isshoku_yonjun: Yakuman(220),
			hyakuman_goku: Yakuman(221),
			kouitten: Yakuman(222),
			benikujaku: Yakuman(223),
			heiiisou: Yakuman(224),
			golden_gate_bridge: Yakuman(225),
			touhoku_shinkansen: Yakuman(226),
			daichiishin: Yakuman(227),
			chinryuusou: Yakuman(228),
		};
		assert_eq!(
			std::format!("{score}"),
			concat!(
				"base: 1 fu, ",
				"meld1: 2 fu, meld2: 3 fu, meld3: 4 fu, meld4: 5 fu, pair: 6 fu, ",
				"wait: 7 fu, tsumo: 8 fu, menzen_kafu: 9 fu, open_pinfu: 10 fu, ",
				"mentsumo: 101 han, riichi: 102 han, ippatsu: 103 han, pinfu: 104 han, iipeikou: 105 han, ",
				"haitei: 106 han, houtei: 107 han, rinshan: 108 han, chankan: 109 han, tanyao: 110 han, ",
				"yakuhai_ton: 111 han, yakuhai_nan: 112 han, yakuhai_shaa: 113 han, yakuhai_pei: 114 han, yakuhai_haku: 115 han, yakuhai_hatsu: 116 han, yakuhai_chun: 117 han, ",
				"tsubame_gaeshi: 118 han, shiiaru_raotai: 119 han, kanburi: 120 han, toipuutao: 121 han, ",
				"chanta: 122 han, sanshoku_doujun: 123 han, ittsuu: 124 han, ",
				"toitoi: 125 han, sanankou: 126 han, sanshoku_doukou: 127 han, sankantsu: 128 han, chiitoi: 129 han, honroutou: 130 han, shousangen: 131 han, ",
				"sanrenkou: 132 han, sanshoku_tsuukan: 133 han, akadora_sanshoku: 134 han, uumensai: 135 han, ",
				"honitsu: 136 han, junchan: 137 han, ryanpeikou: 138 han, ",
				"isshoku_sanjun: 139 han, ",
				"iipin_mouyue: 140 han, chuupin_raoyui: 141 han, ",
				"chinitsu: 142 han, ",
				"renhou_mangan: 143 han, renhou_haneman: 144 han, renhou_baiman: 145 han, renhou_sanbaiman: 146 han, ",
				"dora: 147 han, nukidora: 148 han, ",
				"kazoe_yakuman: 201 yakuman, kokushi_musou: 202 yakuman, suuankou: 203 yakuman, daisangen: 204 yakuman, shousuushii: 205 yakuman, daisuushii: 206 yakuman, tsuuiisou: 207 yakuman, chinroutou: 208 yakuman, ryuuiisou: 209 yakuman, chuuren_poutou: 210 yakuman, suukantsu: 211 yakuman, tenhou: 212 yakuman, chiihou: 213 yakuman, ",
				"renhou_yakuman: 214 yakuman, ishi_no_ue_ni_mo_sannen: 215 yakuman, suurenkou: 216 yakuman, daisharin: 217 yakuman, daichikurin: 218 yakuman, daisuurin: 219 yakuman, isshoku_yonjun: 220 yakuman, hyakuman_goku: 221 yakuman, kouitten: 222 yakuman, benikujaku: 223 yakuman, heiiisou: 224 yakuman, golden_gate_bridge: 225 yakuman, touhoku_shinkansen: 226 yakuman, ",
				"daichiishin: 227 yakuman, chinryuusou: 228 yakuman",
			),
		);
	}

	#[test]
	fn score_aggregate_display() {
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate::default()), "0 han 0 fu");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), ..Default::default() }), "0 han 30 fu");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(4), ..Default::default() }), "4 han 30 fu");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(4), kiriage_mangan: true, ..Default::default() }), "4 han 30 fu mangan");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(5), ..Default::default() }), "5 han 30 fu mangan");

		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(40), han: Han(3), ..Default::default() }), "3 han 40 fu");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(40), han: Han(4), ..Default::default() }), "4 han 40 fu mangan");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(40), han: Han(5), ..Default::default() }), "5 han 40 fu mangan");

		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(50), han: Han(3), ..Default::default() }), "3 han 50 fu");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(50), han: Han(4), ..Default::default() }), "4 han 50 fu mangan");

		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(60), han: Han(3), ..Default::default() }), "3 han 60 fu");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(60), han: Han(3), kiriage_mangan: true, ..Default::default() }), "3 han 60 fu mangan");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(70), han: Han(3), ..Default::default() }), "3 han 70 fu mangan");

		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(6), ..Default::default() }), "6 han 30 fu haneman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(7), ..Default::default() }), "7 han 30 fu haneman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(8), ..Default::default() }), "8 han 30 fu baiman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(9), ..Default::default() }), "9 han 30 fu baiman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(10), ..Default::default() }), "10 han 30 fu baiman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(11), ..Default::default() }), "11 han 30 fu sanbaiman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(12), ..Default::default() }), "12 han 30 fu sanbaiman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), ..Default::default() }), "13 han 30 fu sanbaiman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(3), yakuman: Yakuman(1), ..Default::default() }), "yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(1), ..Default::default() }), "yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(2), ..Default::default() }), "double yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(3), ..Default::default() }), "triple yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(4), ..Default::default() }), "quadruple yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(5), ..Default::default() }), "quintuple yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(6), ..Default::default() }), "sextuple yakuman");
		assert_eq!(std::string::ToString::to_string(&ScoreAggregate { fu: Fu(30), han: Han(13), yakuman: Yakuman(7), ..Default::default() }), "7 yakuman");
	}

	#[test]
	fn points_index() {
		let points = Points {
			riichi_bou: 400,
			shimocha: 500,
			toimen: 600,
			kamicha: 700,
		};
		assert_eq!(points[SeatRelative::Shimocha], 500);
		assert_eq!(points[SeatRelative::Toimen], 600);
		assert_eq!(points[SeatRelative::Kamicha], 700);
	}

	#[test]
	fn points_absolute_index() {
		let points = PointsAbsolute {
			ton: 400,
			nan: 500,
			shaa: 600,
			pei: 700,
		};
		assert_eq!(points[tw!(E)], 400);
		assert_eq!(points[tw!(S)], 500);
		assert_eq!(points[tw!(W)], 600);
		assert_eq!(points[tw!(N)], 700);
	}
}
