import Collatz.Community.Ledger.Row314ExceptionalBatchTernary
import Collatz.Community.Ledger.Row314ExceptionalDonor16Interior
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314VirtualLocalRays

namespace CollatzConjecture.Row314ExceptionalFloorHull
open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314ExceptionalBatchRefined (Receipt rim)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private selectedBook selected_book selected_gate
  from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private Valid gate from Collatz.Community.Ledger.Row314ExceptionalBatchRefined
open private checked from Collatz.Community.Ledger.Row314ExceptionalBatchTernary

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def donorForm : Fin 21 → Form := ![
    ⟨7037861819407215169330,7083549724304467820544⟩,
    ⟨1759465454851806215986,1770887431076116955136⟩,
    ⟨1172976969901202530098,1180591620717411303424⟩,
    ⟨600564208589415696924466,604462909807314587353088⟩,
    ⟨4691907879604810105650,4722366482869645213696⟩,
    ⟨18767631518419240409906,18889465931478580854784⟩,
    ⟨4691907879604810101554,4722366482869645213696⟩,
    ⟨2402256834357662668545842,2417851639229258349412352⟩,
    ⟨75070526073676956143410,75557863725914323419136⟩,
    ⟨1201128417178831373590322,1208925819614629174706176⟩,
    ⟨146622121237650314034,147573952589676412928⟩,
    ⟨9383815759209620108082,9444732965739290427392⟩,
    ⟨293244242475300628274,295147905179352825856⟩,
    ⟨4691907879604806657842,4722366482869645213696⟩,
    ⟨75070526073676903666482,75557863725914323419136⟩,
    ⟨1172976969901204143922,1180591620717411303424⟩,
    ⟨18327765154706314034,18446744073709551616⟩,
    ⟨9163882577353150258,9223372036854775808⟩,
    ⟨73311060618825174834,73786976294838206464⟩,
    ⟨73311060618825173810,73786976294838206464⟩,
    ⟨146622121237650313010,147573952589676412928⟩]

def D (j : Fin 21) (w : ℕ) : ℕ := value (donorForm j) w

def ReceiptClass (j : Fin 21) (w : ℕ) : Prop :=
  ∃ i : Fin 5, ∃ v : ℕ, w = rim (Row314ExceptionalBatchTernary.book j i) v

/-- Generic gcd obstruction for a congruence. -/
theorem congr_obstruction {a b c m w : ℕ}
    (h : (a + b * w) % m = c % m)
    (bad : a % Nat.gcd b m ≠ c % Nat.gcd b m) : False := by
  have g1 : Nat.gcd b m ∣ b := Nat.gcd_dvd_left b m
  have g2 : Nat.gcd b m ∣ m := Nat.gcd_dvd_right b m
  have e1 : (a + b * w) % Nat.gcd b m = a % Nat.gcd b m := by
    obtain ⟨u, hu⟩ := g1
    have : b * w = Nat.gcd b m * (u * w) := by
      conv_lhs => rw [hu]
      ring
    rw [this, Nat.add_mul_mod_self_left]
  have e2 : ((a + b * w) % m) % Nat.gcd b m = (a + b * w) % Nat.gcd b m :=
    Nat.mod_mod_of_dvd _ g2
  have e3 : (c % m) % Nat.gcd b m = c % Nat.gcd b m := Nat.mod_mod_of_dvd _ g2
  rw [h, e3] at e2
  exact bad (e1.symm.trans e2.symm)

/-- Generic gcd obstruction for an exact ray equation. -/
theorem eq_obstruction {a b c d w t : ℕ}
    (h : a + b * w = c + d * t)
    (bad : a % Nat.gcd b d ≠ c % Nat.gcd b d) : False := by
  have g1 : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
  have g2 : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
  have e1 : (a + b * w) % Nat.gcd b d = a % Nat.gcd b d := by
    obtain ⟨u, hu⟩ := g1
    have : b * w = Nat.gcd b d * (u * w) := by
      conv_lhs => rw [hu]
      ring
    rw [this, Nat.add_mul_mod_self_left]
  have e2 : (c + d * t) % Nat.gcd b d = c % Nat.gcd b d := by
    obtain ⟨u, hu⟩ := g2
    have : d * t = Nat.gcd b d * (u * t) := by
      conv_lhs => rw [hu]
      ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [h, e2] at e1
  exact bad e1.symm

private theorem donor_receipt (j : Fin 21) (i : Fin 5) (v : ℕ) :
    D j (rim (Row314ExceptionalBatchTernary.book j i) v) =
      value (Row314ExceptionalBatchTernary.book j i).donor v := by
  have data : ∀ j : Fin 21, ∀ i : Fin 5,
      (donorForm j).constant + (donorForm j).slope *
          (Row314ExceptionalBatchTernary.book j i).seed =
        (Row314ExceptionalBatchTernary.book j i).donor.constant ∧
      (donorForm j).slope * (Row314ExceptionalBatchTernary.book j i).period =
        (Row314ExceptionalBatchTernary.book j i).donor.slope := by decide +kernel
  obtain ⟨hc, hs⟩ := data j i
  unfold D value rim
  change (donorForm j).constant + (donorForm j).slope *
      ((Row314ExceptionalBatchTernary.book j i).seed +
        (Row314ExceptionalBatchTernary.book j i).period * v) =
    (Row314ExceptionalBatchTernary.book j i).donor.constant +
      (Row314ExceptionalBatchTernary.book j i).donor.slope * v
  rw [Nat.mul_add, ← Nat.mul_assoc, hs]
  omega

theorem floor_of_receipt {j : Fin 21} {w : ℕ} (hit : ReceiptClass j w) :
    Floor LowDonors (D j w) := by
  obtain ⟨i, v, rfl⟩ := hit
  rw [donor_receipt]
  let r := Row314ExceptionalBatchTernary.book j i
  let t := r.time + r.timeStride * v
  obtain ⟨_, _, _, _, _, _, _, _, _, dc, ds, footA, footM⟩ := checked j i
  have physical : value r.donor v = 36658 + 82944 * t := by
    change r.donor.constant + r.donor.slope * v = _
    rw [dc, ds]
    unfold t
    ring
  have foot : Row314FootRank.Foot (65170 + 147456 * t) := by
    refine ⟨selectedBook i, selected_book i, gate i, selected_gate 0 i, ?_⟩
    let form : Form := ⟨65170 + 147456 * r.time, 147456 * r.timeStride⟩
    have eq : 65170 + 147456 * t = value form v := by
      unfold t form
      change _ = 65170 + 147456 * r.time + 147456 * r.timeStride * v
      ring
    rw [eq]
    exact mod_val form v _ _ footA footM
  refine Or.inr (Or.inl ⟨t, ?_, ?_⟩)
  · rw [physical]
    change 36658 + 82944 * t = 82 + 288 * (127 + 288 * t)
    omega
  · change Row314FootRank.Foot (82 + 288 * (226 + 512 * t))
    have eq : 82 + 288 * (226 + 512 * t) = 65170 + 147456 * t := by omega
    rw [eq]
    exact foot

theorem floor_of_extra {v : ℕ} :
    Floor LowDonors (D 16 (1567370 + 1594323 * v)) := by
  have h := Row314ExceptionalDonor16Interior.floor v
  have eq : D 16 (1567370 + 1594323 * v) =
      value Row314ExceptionalDonor16Interior.receipt.donor v := by
    change 18327765154706314034 + 18446744073709551616 * (1567370 + 1594323 * v) =
      18327765154706314034 + 18446744073709551616 * 1567370 +
        18446744073709551616 * 1594323 * v
    ring
  rw [eq]
  exact h

/-- All JointInterior gate forms. -/
def jointGates : List Form :=
  [Row314JointInterior.b4608_1202, Row314JointInterior.b4608_2738, Row314JointInterior.b13824_178, Row314JointInterior.b13824_10930, Row314JointInterior.b13824_12466, Row314JointInterior.b13824_11442, Row314JointInterior.b13824_12978, Row314JointInterior.b13824_4274, Row314JointInterior.b13824_8882, Row314JointInterior.b41472_18610, Row314JointInterior.b41472_9394, Row314JointInterior.b41472_23218, Row314JointInterior.b41472_37042, Row314JointInterior.b41472_1714, Row314JointInterior.b41472_15538, Row314JointInterior.b41472_17074, Row314JointInterior.b41472_7858, Row314JointInterior.b41472_21682, Row314JointInterior.b41472_35506, Row314JointInterior.b41472_28338, Row314JointInterior.b41472_16050, Row314JointInterior.b41472_29874, Row314JointInterior.b41472_6834, Row314JointInterior.b41472_3762, Row314JointInterior.b41472_17586, Row314JointInterior.b41472_22194, Row314JointInterior.b41472_13490, Row314JointInterior.b41472_41138, Row314JointInterior.b124416_46258, Row314JointInterior.b124416_73906, Row314JointInterior.b124416_115378, Row314JointInterior.b124416_6322, Row314JointInterior.b124416_89266, Row314JointInterior.b124416_20146, Row314JointInterior.b124416_103090, Row314JointInterior.b124416_33970, Row314JointInterior.b124416_44722, Row314JointInterior.b124416_86194, Row314JointInterior.b124416_113842, Row314JointInterior.b124416_42162, Row314JointInterior.b124416_60594, Row314JointInterior.b124416_32946, Row314JointInterior.b124416_9906, Row314JointInterior.b124416_51378, Row314JointInterior.b124416_23730, Row314JointInterior.b124416_65202, Row314JointInterior.b124416_106674, Row314JointInterior.b124416_37554, Row314JointInterior.b124416_79026, Row314JointInterior.b124416_20658, Row314JointInterior.b124416_103602, Row314JointInterior.b124416_75954, Row314JointInterior.b124416_31410, Row314JointInterior.b124416_114354, Row314JointInterior.b124416_8370, Row314JointInterior.b124416_49842, Row314JointInterior.b124416_77490, Row314JointInterior.b124416_27314, Row314JointInterior.b41472_100, Row314JointInterior.b41472_9316, Row314JointInterior.b41472_23140, Row314JointInterior.b41472_2404, Row314JointInterior.b41472_30052, Row314JointInterior.b41472_34660, Row314JointInterior.b41472_19684, Row314JointInterior.b41472_33508, Row314JointInterior.b41472_10468, Row314JointInterior.b41472_31204, Row314JointInterior.b41472_12772, Row314JointInterior.b41472_26596, Row314JointInterior.b41472_40420].flatMap
    (fun rs => rs.map (fun r => r.gate.form))

theorem joint_mem {b : ℕ} (hit : Row314JointInterior.Donors b) :
    ∃ g ∈ jointGates, b % g.slope = g.constant % g.slope := by
  obtain ⟨rs, path, r, mem, cong⟩ := hit
  refine ⟨r.gate.form, ?_, cong⟩
  cases path <;>
    exact List.mem_flatMap.mpr ⟨_, by simp [jointGates], List.mem_map.mpr ⟨r, mem, rfl⟩⟩

private theorem joint_check : ∀ j : Fin 21, ∀ g ∈ jointGates,
    (j = 16 ∧ g = ⟨591094305586, 208971104256⟩) ∨
    (donorForm j).constant % Nat.gcd (donorForm j).slope g.slope ≠
      g.constant % Nat.gcd (donorForm j).slope g.slope := by
  decide +kernel

theorem joint_class {j : Fin 21} {w : ℕ}
    (hit : Row314JointInterior.Donors (D j w)) :
    j = 16 ∧ w % 1594323 = 1567370 := by
  obtain ⟨g, mem, cong⟩ := joint_mem hit
  rcases joint_check j g mem with ⟨rfl, rfl⟩ | bad
  · refine ⟨rfl, ?_⟩
    change (18327765154706314034 + 18446744073709551616 * w) % 208971104256 =
      591094305586 % 208971104256 at cong
    omega
  · exact absurd (congr_obstruction cong bad) (by simp)

theorem direct_false {j : Fin 21} {w : ℕ}
    (hit : Row314DirectSupport.Donors (D j w)) : False := by
  have check : ∀ j : Fin 21, ∀ g ∈
      ([⟨31129325362,19327352832⟩,⟨102956847922,57982058496⟩,⟨64302142258,57982058496⟩,
        ⟨132185465650,77309411328⟩,⟨810292663090,463856467968⟩,⟨14296163122,9663676416⟩,
        ⟨655673840434,463856467968⟩,⟨83629495090,57982058496⟩,⟨501055017778,463856467968⟩,
        ⟨678889313074,463856467968⟩,⟨833508135730,463856467968⟩,⟨524270490418,463856467968⟩,
        ⟨136054711090,77309411328⟩] : List Form),
      (donorForm j).constant % Nat.gcd (donorForm j).slope g.slope ≠
        g.constant % Nat.gcd (donorForm j).slope g.slope := by decide +kernel
  have mem : ∀ b : ℕ, Row314DirectSupport.Donors b →
      ∃ g ∈ ([⟨31129325362,19327352832⟩,⟨102956847922,57982058496⟩,⟨64302142258,57982058496⟩,
        ⟨132185465650,77309411328⟩,⟨810292663090,463856467968⟩,⟨14296163122,9663676416⟩,
        ⟨655673840434,463856467968⟩,⟨83629495090,57982058496⟩,⟨501055017778,463856467968⟩,
        ⟨678889313074,463856467968⟩,⟨833508135730,463856467968⟩,⟨524270490418,463856467968⟩,
        ⟨136054711090,77309411328⟩] : List Form), ∃ t, b = g.constant + g.slope * t := by
    intro b hit
    cases hit <;> first
      | exact ⟨⟨31129325362,19327352832⟩, by simp, _, rfl⟩
      | exact ⟨⟨102956847922,57982058496⟩, by simp, _, rfl⟩
      | exact ⟨⟨64302142258,57982058496⟩, by simp, _, rfl⟩
      | exact ⟨⟨132185465650,77309411328⟩, by simp, _, rfl⟩
      | exact ⟨⟨810292663090,463856467968⟩, by simp, _, rfl⟩
      | exact ⟨⟨14296163122,9663676416⟩, by simp, _, rfl⟩
      | exact ⟨⟨655673840434,463856467968⟩, by simp, _, rfl⟩
      | exact ⟨⟨83629495090,57982058496⟩, by simp, _, rfl⟩
      | exact ⟨⟨501055017778,463856467968⟩, by simp, _, rfl⟩
      | exact ⟨⟨678889313074,463856467968⟩, by simp, _, rfl⟩
      | exact ⟨⟨833508135730,463856467968⟩, by simp, _, rfl⟩
      | exact ⟨⟨524270490418,463856467968⟩, by simp, _, rfl⟩
      | exact ⟨⟨136054711090,77309411328⟩, by simp, _, rfl⟩
  obtain ⟨g, gmem, t, eq⟩ := mem _ hit
  exact eq_obstruction eq (check j g gmem)

theorem image_false {j : Fin 21} {w : ℕ}
    (hit : Row314StratifiedPrice.Image LowDonors (D j w)) : False := by
  obtain ⟨t, eq, _⟩ := hit
  have check : ∀ j : Fin 21,
      (donorForm j).constant % Nat.gcd (donorForm j).slope 497664 ≠
        290098 % Nat.gcd (donorForm j).slope 497664 := by decide +kernel
  refine eq_obstruction (w := w) (t := t) ?_ (check j)
  change (donorForm j).constant + (donorForm j).slope * w = 290098 + 497664 * t
  have eq' : (donorForm j).constant + (donorForm j).slope * w =
      Row314StratifiedPrice.parent (1007 + 1728 * t) := eq
  rw [eq']
  change 82 + 288 * (1007 + 1728 * t) = 290098 + 497664 * t
  omega


/-- All Called gate forms (485). -/
def calledGates : List Form :=
  [Row314JointCheap.book243_123, Row314JointCheap.book729_13, Row314JointCheap.book729_48, Row314JointCheap.book729_67, Row314JointCheap.book729_76, Row314JointCheap.book729_87, Row314JointCheap.book729_90, Row314JointCheap.book729_114, Row314JointCheap.book729_131, Row314JointCheap.book729_170, Row314JointCheap.book729_185, Row314JointCheap.book729_212, Row314JointCheap.book729_218, Row314JointCheap.book729_220, Row314JointCheap.book729_222, Row314JointCheap.book729_256, Row314JointCheap.book729_259, Row314JointCheap.book729_357, Row314JointCheap.book729_413, Row314JointCheap.book729_548, Row314JointCheap.book729_600, Row314JointCheap.book729_653, Row314JointCheap.book729_656, Row314JointCheap.book729_110, Row314JointCheap.book6561_3669, Row314JointCheap.book19683_6061, Row314JointCheap.book19683_9545, Row314JointCheap.book19683_11339, Row314JointCheap.book19683_19383, Row314JointCheap.book59049_1907, Row314JointCheap.book59049_11040, Row314JointCheap.book59049_13283, Row314JointCheap.book59049_17342, Row314JointCheap.book59049_28383, Row314JointCheap.book59049_30996, Row314JointCheap.book59049_34558, Row314JointCheap.book59049_35429, Row314JointCheap.book59049_39862, Row314JointCheap.book59049_49315, Row314JointCheap.book59049_49883, Row314JointCheap.book59049_50163, Row314JointCheap.book177147_1320, Row314JointCheap.book177147_26511, Row314JointCheap.book177147_31299, Row314JointCheap.book177147_31725, Row314JointCheap.book177147_36158, Row314JointCheap.book177147_36368, Row314JointCheap.book177147_40591, Row314JointCheap.book177147_45450, Row314JointCheap.book177147_77120, Row314JointCheap.book177147_90211, Row314JointCheap.book177147_90845, Row314JointCheap.book177147_90950, Row314JointCheap.book177147_95065, Row314JointCheap.book177147_95485, Row314JointCheap.book177147_118716, Row314JointCheap.book177147_125374, Row314JointCheap.book177147_139886, Row314JointCheap.book177147_142709, Row314JointCheap.book177147_161154, Row314JointCheap.book531441_12771, Row314JointCheap.book531441_39815, Row314JointCheap.book531441_58166, Row314JointCheap.book531441_60007, Row314JointCheap.book531441_70251, Row314JointCheap.book531441_106812, Row314JointCheap.book531441_132630, Row314JointCheap.book531441_139064, Row314JointCheap.book531441_152207, Row314JointCheap.book531441_194351, Row314JointCheap.book531441_234304, Row314JointCheap.book531441_243024, Row314JointCheap.book531441_247398, Row314JointCheap.book531441_258515, Row314JointCheap.book531441_287941, Row314JointCheap.book531441_288392, Row314JointCheap.book531441_301344, Row314JointCheap.book531441_347801, Row314JointCheap.book531441_372923, Row314JointCheap.book531441_375931, Row314JointCheap.book531441_422386, Row314JointCheap.book531441_469824, Row314JointCheap.book531441_469972, Row314JointCheap.book531441_486890, Row314JointCheap.book531441_508794, Row314JointCheap.book1594323_58757, Row314JointCheap.book1594323_69704, Row314JointCheap.book1594323_125617, Row314JointCheap.book1594323_136727, Row314JointCheap.book1594323_180467, Row314JointCheap.book1594323_190718, Row314JointCheap.book1594323_216465, Row314JointCheap.book1594323_229703, Row314JointCheap.book1594323_240337, Row314JointCheap.book1594323_251573, Row314JointCheap.book1594323_253554, Row314JointCheap.book1594323_306827, Row314JointCheap.book1594323_314753, Row314JointCheap.book1594323_405728, Row314JointCheap.book1594323_541942, Row314JointCheap.book1594323_617193, Row314JointCheap.book1594323_629924, Row314JointCheap.book1594323_937169, Row314JointCheap.book1594323_1025998, Row314JointCheap.book1594323_1086558, Row314JointCheap.book1594323_1103357, Row314JointCheap.book1594323_1161365, Row314JointCheap.book1594323_1181938, Row314JointCheap.book1594323_1184577, Row314JointCheap.book1594323_1188499, Row314JointCheap.book1594323_1229472, Row314JointCheap.book1594323_1269418, Row314JointCheap.book1594323_1274867, Row314JointCheap.book1594323_1411052, Row314JointCheap.book1594323_1471500, Row314JointCheap.book1594323_1516895, Row314JointCheap.book1594323_1522138, Row314JointCheap.book1594323_1592632, Row314JointCheap.book4782969_57311, Row314JointCheap.book4782969_125118, Row314JointCheap.book4782969_167965, Row314JointCheap.book4782969_245322, Row314JointCheap.book4782969_290717, Row314JointCheap.book4782969_426902, Row314JointCheap.book4782969_608482, Row314JointCheap.book4782969_944609, Row314JointCheap.book4782969_971487, Row314JointCheap.book4782969_1062834, Row314JointCheap.book4782969_1157301, Row314JointCheap.book4782969_1197733, Row314JointCheap.book4782969_1202696, Row314JointCheap.book4782969_1204686, Row314JointCheap.book4782969_1250081, Row314JointCheap.book4782969_1338881, Row314JointCheap.book4782969_1386266, Row314JointCheap.book4782969_1520461, Row314JointCheap.book4782969_1567846, Row314JointCheap.book4782969_1719441, Row314JointCheap.book4782969_1762288, Row314JointCheap.book4782969_1839645, Row314JointCheap.book4782969_1885040, Row314JointCheap.book4782969_2021225, Row314JointCheap.book4782969_2202805, Row314JointCheap.book4782969_2270373, Row314JointCheap.book4782969_2425103, Row314JointCheap.book4782969_2447239, Row314JointCheap.book4782969_2536109, Row314JointCheap.book4782969_2766275, Row314JointCheap.book4782969_3023717, Row314JointCheap.book4782969_3050817, Row314JointCheap.book4782969_3116427, Row314JointCheap.book4782969_3160862, Row314JointCheap.book4782969_3305967, Row314JointCheap.book4782969_3532383, Row314JointCheap.book4782969_3553441, Row314JointCheap.book4782969_3577778, Row314JointCheap.book4782969_3586246, Row314JointCheap.book4782969_3612644, Row314JointCheap.book4782969_3681016, Row314JointCheap.book4782969_3713963, Row314JointCheap.book4782969_3895543, Row314JointCheap.book4782969_4251480, Row314JointCheap.book4782969_4360598, Row314JointCheap.book4782969_4698510, Row314JointCheap.book14348907_1677078, Row314JointCheap.book14348907_1866921, Row314JointCheap.book14348907_3082198, Row314JointCheap.book14348907_3236409, Row314JointCheap.book14348907_4625800, Row314JointCheap.book14348907_5076476, Row314JointCheap.book14348907_6614446, Row314JointCheap.book14348907_6823207, Row314JointCheap.book14348907_7744462, Row314JointCheap.book14348907_8382538, Row314JointCheap.book14348907_9978504, Row314JointCheap.book14348907_10652795, Row314JointCheap.book14348907_11288411, Row314JointCheap.book14348907_11424596, Row314JointCheap.book14348907_11865029, Row314JointCheap.book14348907_12418919, Row314JointCheap.book14348907_12748091, Row314JointCheap.book14348907_12847742, Row314JointCheap.book14348907_12983927, Row314JointCheap.book14348907_13030595, Row314JointCheap.book43046721_664615, Row314JointCheap.book43046721_3274398, Row314JointCheap.book43046721_3355236, Row314JointCheap.book43046721_5129819, Row314JointCheap.book43046721_5915555, Row314JointCheap.book43046721_6657523, Row314JointCheap.book43046721_7982116, Row314JointCheap.book43046721_13102754, Row314JointCheap.book43046721_16346087, Row314JointCheap.book43046721_22850272, Row314JointCheap.book43046721_24216300, Row314JointCheap.book43046721_27315476, Row314JointCheap.book43046721_28390857, Row314JointCheap.book43046721_31040043, Row314JointCheap.book43046721_33963818].flatMap (fun gs => gs.map (fun g => g.form))

theorem called_mem {b : ℕ} (hit : Row314FootCallerCheap.Called b) :
    ∃ g ∈ calledGates, ∃ t, b = g.constant + g.slope * t := by
  obtain ⟨f, gs, paired, g, mem, t, _, eq⟩ := hit
  refine ⟨g.form, ?_, t, eq⟩
  cases paired <;>
    exact List.mem_flatMap.mpr ⟨_, by simp [calledGates], List.mem_map.mpr ⟨g, mem, rfl⟩⟩

theorem called_false {j : Fin 21} {w : ℕ}
    (hit : Row314FootCallerCheap.Called (D j w)) : False := by
  have check : ∀ j : Fin 21, ∀ g ∈ calledGates,
      (donorForm j).constant % Nat.gcd (donorForm j).slope g.slope ≠
        g.constant % Nat.gcd (donorForm j).slope g.slope := by decide +kernel
  obtain ⟨g, mem, t, eq⟩ := called_mem hit
  exact eq_obstruction eq (check j g mem)

/-- Virtual gate triples (form, a, d), 76 entries. -/
def virtualForms : List (Form × ℕ × ℕ) :=
  (Row314JointCheap.book729_212.map (fun g => (g.form, 18236, 16384))) ++
  (Row314JointCheap.book729_131.map (fun g => (g.form, 21877, 16384))) ++
  (Row314JointCheap.book729_218.map (fun g => (g.form, 22214, 16384))) ++
  (Row314JointCheap.book729_653.map (fun g => (g.form, 23899, 16384))) ++
  (Row314JointCheap.book729_653.map (fun g => (g.form, 3011, 2048))) ++
  (Row314JointCheap.book729_131.map (fun g => (g.form, 3037, 2048))) ++
  (Row314JointCheap.book729_185.map (fun g => (g.form, 24911, 16384)))

theorem virtual_mem {b : ℕ} (hit : Row314VirtualLocalRays.Donors b) :
    ∃ x ∈ virtualForms, ∃ t, b = (x.1.constant + x.1.slope * x.2.1) + (x.1.slope * x.2.2) * t := by
  obtain ⟨gs, a, d, used, g, mem, t, eq⟩ := hit
  refine ⟨(g.form, a, d), ?_, t, ?_⟩

  · cases used
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨g, mem, rfl⟩))))))
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨g, mem, rfl⟩))))))
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨g, mem, rfl⟩)))))
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr (⟨g, mem, rfl⟩))))
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr (⟨g, mem, rfl⟩)))
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr (⟨g, mem, rfl⟩))
    · simp only [virtualForms, List.mem_append, List.mem_map]
      exact Or.inr (⟨g, mem, rfl⟩)
  · rw [eq]
    change g.form.constant + g.form.slope * (a + d * t) =
      g.form.constant + g.form.slope * a + g.form.slope * d * t
    ring

theorem virtual_false {j : Fin 21} {w : ℕ}
    (hit : Row314VirtualLocalRays.Donors (D j w)) : False := by
  have check : ∀ j : Fin 21, ∀ x ∈ virtualForms,
      (donorForm j).constant % Nat.gcd (donorForm j).slope (x.1.slope * x.2.2) ≠
        (x.1.constant + x.1.slope * x.2.1) %
          Nat.gcd (donorForm j).slope (x.1.slope * x.2.2) := by decide +kernel
  obtain ⟨x, mem, t, eq⟩ := virtual_mem hit
  exact eq_obstruction eq (check j x mem)

/-- All Foot gate forms (10542). -/
def footGates : List Form :=
  [Row314FootRank.b81_69, Row314FootRank.b81_28, Row314FootRank.b81_64, Row314FootRank.b81_52, Row314FootRank.b81_53, Row314FootRank.b243_27, Row314FootRank.b243_108, Row314FootRank.b243_189, Row314FootRank.b243_30, Row314FootRank.b243_201, Row314FootRank.b243_66, Row314FootRank.b243_228, Row314FootRank.b243_102, Row314FootRank.b243_51, Row314FootRank.b243_55, Row314FootRank.b243_217, Row314FootRank.b243_22, Row314FootRank.b243_103, Row314FootRank.b243_184, Row314FootRank.b243_130, Row314FootRank.b243_211, Row314FootRank.b243_157, Row314FootRank.b243_97, Row314FootRank.b243_29, Row314FootRank.b243_137, Row314FootRank.b243_119, Row314FootRank.b243_236, Row314FootRank.b243_158, Row314FootRank.b243_239, Row314FootRank.b243_89, Row314FootRank.b243_224, Row314FootRank.b243_206, Row314FootRank.b729_297, Row314FootRank.b729_585, Row314FootRank.b729_408, Row314FootRank.b729_255, Row314FootRank.b729_498, Row314FootRank.b729_93, Row314FootRank.b729_417, Row314FootRank.b729_660, Row314FootRank.b729_399, Row314FootRank.b729_330, Row314FootRank.b729_573, Row314FootRank.b729_177, Row314FootRank.b729_420, Row314FootRank.b729_645, Row314FootRank.b729_82, Row314FootRank.b729_325, Row314FootRank.b729_568, Row314FootRank.b729_85, Row314FootRank.b729_328, Row314FootRank.b729_238, Row314FootRank.b729_481, Row314FootRank.b729_565, Row314FootRank.b729_241, Row314FootRank.b729_218, Row314FootRank.b729_704, Row314FootRank.b729_47, Row314FootRank.b729_128, Row314FootRank.b729_209, Row314FootRank.b729_452, Row314FootRank.b729_74, Row314FootRank.b729_194, Row314FootRank.b729_680, Row314FootRank.b729_383, Row314FootRank.b729_221, Row314FootRank.b729_14, Row314FootRank.b729_251, Row314FootRank.b729_494, Row314FootRank.b729_152, Row314FootRank.b729_269, Row314FootRank.b2187_828, Row314FootRank.b2187_1368, Row314FootRank.b2187_2097, Row314FootRank.b2187_1380, Row314FootRank.b2187_138, Row314FootRank.b2187_741, Row314FootRank.b2187_372, Row314FootRank.b2187_1830, Row314FootRank.b2187_318, Row314FootRank.b2187_1776, Row314FootRank.b2187_1290, Row314FootRank.b2187_1572, Row314FootRank.b2187_1329, Row314FootRank.b2187_15, Row314FootRank.b2187_744, Row314FootRank.b2187_1230, Row314FootRank.b2187_91, Row314FootRank.b2187_820, Row314FootRank.b2187_976, Row314FootRank.b2187_1705, Row314FootRank.b2187_49, Row314FootRank.b2187_778, Row314FootRank.b2187_292, Row314FootRank.b2187_805, Row314FootRank.b2187_70, Row314FootRank.b2187_646, Row314FootRank.b2187_1375, Row314FootRank.b2187_2104, Row314FootRank.b2187_785, Row314FootRank.b2187_542, Row314FootRank.b2187_506, Row314FootRank.b2187_1964, Row314FootRank.b2187_1991, Row314FootRank.b2187_1289, Row314FootRank.b2187_464, Row314FootRank.b2187_1922, Row314FootRank.b2187_1232, Row314FootRank.b2187_1160, Row314FootRank.b2187_1889, Row314FootRank.b6561_1476, Row314FootRank.b6561_1071, Row314FootRank.b6561_1800, Row314FootRank.b6561_3096, Row314FootRank.b6561_423, Row314FootRank.b6561_2610, Row314FootRank.b6561_4797, Row314FootRank.b6561_1881, Row314FootRank.b6561_2826, Row314FootRank.b6561_5013, Row314FootRank.b6561_1110, Row314FootRank.b6561_5844, Row314FootRank.b6561_5466, Row314FootRank.b6561_5421, Row314FootRank.b6561_561, Row314FootRank.b6561_4632, Row314FootRank.b6561_5361, Row314FootRank.b6561_2191, Row314FootRank.b6561_3649, Row314FootRank.b6561_5836, Row314FootRank.b6561_76, Row314FootRank.b6561_3721, Row314FootRank.b6561_5173, Row314FootRank.b6561_299, Row314FootRank.b6561_5402, Row314FootRank.b6561_1757, Row314FootRank.b6561_3458, Row314FootRank.b6561_749, Row314FootRank.b6561_4934, Row314FootRank.b6561_4205, Row314FootRank.b6561_2286, Row314FootRank.b6561_4473, Row314FootRank.b6561_1470, Row314FootRank.b6561_987, Row314FootRank.b6561_1462, Row314FootRank.b6561_2986, Row314FootRank.b6561_5123, Row314FootRank.b27_9, Row314FootRank.b27_13, Row314FootRank.b81_25, Row314FootRank.b81_37, Row314FootRank.b81_42, Row314FootRank.b81_58, Row314FootRank.b81_68, Row314FootRank.b81_80, Row314FootRank.b243_0, Row314FootRank.b243_1, Row314FootRank.b243_3, Row314FootRank.b243_7, Row314FootRank.b243_10, Row314FootRank.b243_11, Row314FootRank.b243_16, Row314FootRank.b243_23, Row314FootRank.b243_31, Row314FootRank.b243_32, Row314FootRank.b243_33, Row314FootRank.b243_38, Row314FootRank.b243_39, Row314FootRank.b243_43, Row314FootRank.b243_44, Row314FootRank.b243_48, Row314FootRank.b243_62, Row314FootRank.b243_77, Row314FootRank.b243_78, Row314FootRank.b243_81, Row314FootRank.b243_83, Row314FootRank.b243_84, Row314FootRank.b243_88, Row314FootRank.b243_95, Row314FootRank.b243_101, Row314FootRank.b243_104, Row314FootRank.b243_107, Row314FootRank.b243_112, Row314FootRank.b243_113, Row314FootRank.b243_125, Row314FootRank.b243_126, Row314FootRank.b243_131, Row314FootRank.b243_136, Row314FootRank.b243_142, Row314FootRank.b243_147, Row314FootRank.b243_162, Row314FootRank.b243_164, Row314FootRank.b243_167, Row314FootRank.b243_169, Row314FootRank.b243_172, Row314FootRank.b243_178, Row314FootRank.b243_182, Row314FootRank.b243_183, Row314FootRank.b243_185, Row314FootRank.b243_193, Row314FootRank.b243_195, Row314FootRank.b243_200, Row314FootRank.b243_205, Row314FootRank.b243_207, Row314FootRank.b243_210, Row314FootRank.b243_212, Row314FootRank.b243_213, Row314FootRank.b243_223, Row314FootRank.b243_234, Row314FootRank.b243_240, Row314FootRank.b729_2, Row314FootRank.b729_6, Row314FootRank.b729_8, Row314FootRank.b729_17, Row314FootRank.b729_26, Row314FootRank.b729_34, Row314FootRank.b729_50, Row314FootRank.b729_54, Row314FootRank.b729_57, Row314FootRank.b729_61, Row314FootRank.b729_71, Row314FootRank.b729_75, Row314FootRank.b729_79, Row314FootRank.b729_87, Row314FootRank.b729_96, Row314FootRank.b729_110, Row314FootRank.b729_111, Row314FootRank.b729_132, Row314FootRank.b729_135, Row314FootRank.b729_140, Row314FootRank.b729_143, Row314FootRank.b729_151, Row314FootRank.b729_153, Row314FootRank.b729_156, Row314FootRank.b729_163, Row314FootRank.b729_165, Row314FootRank.b729_168, Row314FootRank.b729_174, Row314FootRank.b729_176, Row314FootRank.b729_179, Row314FootRank.b729_188, Row314FootRank.b729_192, Row314FootRank.b729_196, Row314FootRank.b729_216, Row314FootRank.b729_232, Row314FootRank.b729_245, Row314FootRank.b729_249, Row314FootRank.b729_257, Row314FootRank.b729_260, Row314FootRank.b729_261, Row314FootRank.b729_264, Row314FootRank.b729_277, Row314FootRank.b729_293, Row314FootRank.b729_300, Row314FootRank.b729_304, Row314FootRank.b729_313, Row314FootRank.b729_314, Row314FootRank.b729_319, Row314FootRank.b729_322, Row314FootRank.b729_334, Row314FootRank.b729_336, Row314FootRank.b729_339, Row314FootRank.b729_353, Row314FootRank.b729_354, Row314FootRank.b729_357, Row314FootRank.b729_378, Row314FootRank.b729_386, Row314FootRank.b729_394, Row314FootRank.b729_395, Row314FootRank.b729_396, Row314FootRank.b729_402, Row314FootRank.b729_403, Row314FootRank.b729_406, Row314FootRank.b729_411, Row314FootRank.b729_419, Row314FootRank.b729_422, Row314FootRank.b729_434, Row314FootRank.b729_435, Row314FootRank.b729_437, Row314FootRank.b729_439, Row314FootRank.b729_459, Row314FootRank.b729_461, Row314FootRank.b729_475, Row314FootRank.b729_480, Row314FootRank.b729_484, Row314FootRank.b729_488, Row314FootRank.b729_500, Row314FootRank.b729_504, Row314FootRank.b729_507, Row314FootRank.b729_512, Row314FootRank.b729_520, Row314FootRank.b729_535, Row314FootRank.b729_536, Row314FootRank.b729_540, Row314FootRank.b729_543, Row314FootRank.b729_547, Row314FootRank.b729_556, Row314FootRank.b729_557, Row314FootRank.b729_562, Row314FootRank.b729_571, Row314FootRank.b729_577, Row314FootRank.b729_579, Row314FootRank.b729_596, Row314FootRank.b729_597, Row314FootRank.b729_606, Row314FootRank.b729_614, Row314FootRank.b729_615, Row314FootRank.b729_618, Row314FootRank.b729_621, Row314FootRank.b729_624, Row314FootRank.b729_626, Row314FootRank.b729_629, Row314FootRank.b729_637, Row314FootRank.b729_638, Row314FootRank.b729_642, Row314FootRank.b729_649, Row314FootRank.b729_654, Row314FootRank.b729_662, Row314FootRank.b729_663, Row314FootRank.b729_665, Row314FootRank.b729_677, Row314FootRank.b729_678, Row314FootRank.b729_682, Row314FootRank.b729_695, Row314FootRank.b729_718, Row314FootRank.b729_723, Row314FootRank.b729_727, Row314FootRank.b2187_12, Row314FootRank.b2187_18, Row314FootRank.b2187_20, Row314FootRank.b2187_114, Row314FootRank.b2187_129, Row314FootRank.b2187_159, Row314FootRank.b2187_237, Row314FootRank.b2187_247, Row314FootRank.b2187_363, Row314FootRank.b2187_371, Row314FootRank.b2187_375, Row314FootRank.b2187_381, Row314FootRank.b2187_490, Row314FootRank.b2187_503, Row314FootRank.b2187_533, Row314FootRank.b2187_582, Row314FootRank.b2187_651, Row314FootRank.b2187_674, Row314FootRank.b2187_707, Row314FootRank.b2187_733, Row314FootRank.b2187_747, Row314FootRank.b2187_867, Row314FootRank.b2187_888, Row314FootRank.b2187_966, Row314FootRank.b2187_1019, Row314FootRank.b2187_1101, Row314FootRank.b2187_1104, Row314FootRank.b2187_1152, Row314FootRank.b2187_1193, Row314FootRank.b2187_1219, Row314FootRank.b2187_1235, Row314FootRank.b2187_1262, Row314FootRank.b2187_1311, Row314FootRank.b2187_1403, Row314FootRank.b2187_1431, Row314FootRank.b2187_1436, Row314FootRank.b2187_1473, Row314FootRank.b2187_1507, Row314FootRank.b2187_1514, Row314FootRank.b2187_1528, Row314FootRank.b2187_1549, Row314FootRank.b2187_1557, Row314FootRank.b2187_1587, Row314FootRank.b2187_1596, Row314FootRank.b2187_1638, Row314FootRank.b2187_1721, Row314FootRank.b2187_1748, Row314FootRank.b2187_1750, Row314FootRank.b2187_1821, Row314FootRank.b2187_1829, Row314FootRank.b2187_1833, Row314FootRank.b2187_1839, Row314FootRank.b2187_1948, Row314FootRank.b2187_1961, Row314FootRank.b2187_2019, Row314FootRank.b2187_2040, Row314FootRank.b2187_2058, Row314FootRank.b2187_2109, Row314FootRank.b2187_2132, Row314FootRank.b2187_2160, Row314FootRank.b2187_2165, Row314FootRank.b6561_4, Row314FootRank.b6561_99, Row314FootRank.b6561_258, Row314FootRank.b6561_1021, Row314FootRank.b6561_1047, Row314FootRank.b6561_1271, Row314FootRank.b6561_1534, Row314FootRank.b6561_2018, Row314FootRank.b6561_2263, Row314FootRank.b6561_2445, Row314FootRank.b6561_2747, Row314FootRank.b6561_2936, Row314FootRank.b6561_3174, Row314FootRank.b6561_3234, Row314FootRank.b6561_3297, Row314FootRank.b6561_3663, Row314FootRank.b6561_3944, Row314FootRank.b6561_3987, Row314FootRank.b6561_4378, Row314FootRank.b6561_4450, Row314FootRank.b6561_4805, Row314FootRank.b6561_4935, Row314FootRank.b6561_5283, Row314FootRank.b6561_5395, Row314FootRank.b6561_5484, Row314FootRank.b6561_5850, Row314FootRank.b6561_6131, Row314FootRank.b6561_6374, Row314FootRank.b6561_6392, Row314FootRank.b81_19, Row314FootRank.b81_46, Row314FootRank.b81_73, Row314FootRank.b243_24, Row314FootRank.b243_41, Row314FootRank.b243_65, Row314FootRank.b243_116, Row314FootRank.b243_122, Row314FootRank.b243_146, Row314FootRank.b243_186, Row314FootRank.b243_197, Row314FootRank.b243_203, Row314FootRank.b243_222, Row314FootRank.b243_227, Row314FootRank.b729_5, Row314FootRank.b729_45, Row314FootRank.b729_59, Row314FootRank.b729_72, Row314FootRank.b729_86, Row314FootRank.b729_92, Row314FootRank.b729_98, Row314FootRank.b729_124, Row314FootRank.b729_155, Row314FootRank.b729_166, Row314FootRank.b729_170, Row314FootRank.b729_173, Row314FootRank.b729_219, Row314FootRank.b729_233, Row314FootRank.b729_248, Row314FootRank.b729_288, Row314FootRank.b729_302, Row314FootRank.b729_315, Row314FootRank.b729_329, Row314FootRank.b729_335, Row314FootRank.b729_341, Row314FootRank.b729_358, Row314FootRank.b729_367, Row314FootRank.b729_398, Row314FootRank.b729_409, Row314FootRank.b729_416, Row314FootRank.b729_462, Row314FootRank.b729_476, Row314FootRank.b729_491, Row314FootRank.b729_531, Row314FootRank.b729_558, Row314FootRank.b729_572, Row314FootRank.b729_578, Row314FootRank.b729_584, Row314FootRank.b729_610, Row314FootRank.b729_641, Row314FootRank.b729_652, Row314FootRank.b729_656, Row314FootRank.b729_659, Row314FootRank.b729_705, Row314FootRank.b729_719, Row314FootRank.b2187_21, Row314FootRank.b2187_317, Row314FootRank.b2187_492, Row314FootRank.b2187_666, Row314FootRank.b2187_724, Row314FootRank.b2187_750, Row314FootRank.b2187_849, Row314FootRank.b2187_889, Row314FootRank.b2187_920, Row314FootRank.b2187_1046, Row314FootRank.b2187_1395, Row314FootRank.b2187_1453, Row314FootRank.b2187_1479, Row314FootRank.b2187_1578, Row314FootRank.b2187_1618, Row314FootRank.b2187_1775, Row314FootRank.b2187_1950, Row314FootRank.b2187_2124, Row314FootRank.b2187_2182, Row314FootRank.b6561_263, Row314FootRank.b6561_290, Row314FootRank.b6561_342, Row314FootRank.b6561_600, Row314FootRank.b6561_843, Row314FootRank.b6561_858, Row314FootRank.b6561_1100, Row314FootRank.b6561_1617, Row314FootRank.b6561_1959, Row314FootRank.b6561_2367, Row314FootRank.b6561_2450, Row314FootRank.b6561_2477, Row314FootRank.b6561_2529, Row314FootRank.b6561_2787, Row314FootRank.b6561_2889, Row314FootRank.b6561_3045, Row314FootRank.b6561_3287, Row314FootRank.b6561_3665, Row314FootRank.b6561_4637, Row314FootRank.b6561_4664, Row314FootRank.b6561_4974, Row314FootRank.b6561_5076, Row314FootRank.b6561_5217, Row314FootRank.b6561_5232, Row314FootRank.b6561_5474, Row314FootRank.b6561_5852, Row314FootRank.b19683_431, Row314FootRank.b19683_501, Row314FootRank.b19683_560, Row314FootRank.b19683_639, Row314FootRank.b19683_799, Row314FootRank.b19683_1028, Row314FootRank.b19683_1092, Row314FootRank.b19683_1695, Row314FootRank.b19683_2243, Row314FootRank.b19683_2618, Row314FootRank.b19683_2748, Row314FootRank.b19683_3208, Row314FootRank.b19683_3215, Row314FootRank.b19683_3258, Row314FootRank.b19683_3279, Row314FootRank.b19683_3657, Row314FootRank.b19683_3882, Row314FootRank.b19683_3903, Row314FootRank.b19683_4068, Row314FootRank.b19683_4430, Row314FootRank.b19683_4875, Row314FootRank.b19683_5445, Row314FootRank.b19683_5645, Row314FootRank.b19683_5908, Row314FootRank.b19683_6069, Row314FootRank.b19683_6174, Row314FootRank.b19683_6255, Row314FootRank.b19683_6617, Row314FootRank.b19683_6992, Row314FootRank.b19683_7062, Row314FootRank.b19683_7121, Row314FootRank.b19683_7200, Row314FootRank.b19683_7360, Row314FootRank.b19683_7470, Row314FootRank.b19683_7589, Row314FootRank.b19683_7653, Row314FootRank.b19683_8256, Row314FootRank.b19683_8277, Row314FootRank.b19683_8804, Row314FootRank.b19683_9179, Row314FootRank.b19683_9249, Row314FootRank.b19683_9309, Row314FootRank.b19683_9776, Row314FootRank.b19683_9840, Row314FootRank.b19683_10218, Row314FootRank.b19683_10443, Row314FootRank.b19683_10464, Row314FootRank.b19683_10629, Row314FootRank.b19683_10748, Row314FootRank.b19683_10991, Row314FootRank.b19683_11436, Row314FootRank.b19683_12006, Row314FootRank.b19683_12206, Row314FootRank.b19683_12469, Row314FootRank.b19683_12630, Row314FootRank.b19683_12735, Row314FootRank.b19683_12816, Row314FootRank.b19683_13178, Row314FootRank.b19683_13553, Row314FootRank.b19683_13623, Row314FootRank.b19683_13682, Row314FootRank.b19683_13921, Row314FootRank.b19683_14150, Row314FootRank.b19683_14214, Row314FootRank.b19683_14817, Row314FootRank.b19683_15365, Row314FootRank.b19683_15608, Row314FootRank.b19683_15740, Row314FootRank.b19683_15810, Row314FootRank.b19683_15870, Row314FootRank.b19683_16337, Row314FootRank.b19683_16380, Row314FootRank.b19683_16401, Row314FootRank.b19683_16779, Row314FootRank.b19683_17004, Row314FootRank.b19683_17190, Row314FootRank.b19683_17552, Row314FootRank.b19683_17795, Row314FootRank.b19683_17997, Row314FootRank.b19683_18567, Row314FootRank.b19683_18767, Row314FootRank.b19683_19030, Row314FootRank.b19683_19191, Row314FootRank.b19683_19212, Row314FootRank.b19683_19296, Row314FootRank.b19683_19377, Row314FootRank.b729_35, Row314FootRank.b729_60, Row314FootRank.b729_105, Row314FootRank.b729_141, Row314FootRank.b729_278, Row314FootRank.b729_303, Row314FootRank.b729_348, Row314FootRank.b729_384, Row314FootRank.b729_521, Row314FootRank.b729_546, Row314FootRank.b729_591, Row314FootRank.b729_627, Row314FootRank.b2187_115, Row314FootRank.b2187_545, Row314FootRank.b2187_601, Row314FootRank.b2187_844, Row314FootRank.b2187_1142, Row314FootRank.b2187_1274, Row314FootRank.b2187_1330, Row314FootRank.b2187_1573, Row314FootRank.b2187_2059, Row314FootRank.b6561_160, Row314FootRank.b6561_191, Row314FootRank.b6561_1649, Row314FootRank.b6561_2307, Row314FootRank.b6561_2378, Row314FootRank.b6561_3408, Row314FootRank.b6561_3836, Row314FootRank.b6561_4494, Row314FootRank.b6561_4534, Row314FootRank.b6561_4565, Row314FootRank.b6561_5595, Row314FootRank.b6561_6023, Row314FootRank.b19683_180, Row314FootRank.b19683_702, Row314FootRank.b19683_992, Row314FootRank.b19683_1478, Row314FootRank.b19683_3030, Row314FootRank.b19683_3804, Row314FootRank.b19683_4146, Row314FootRank.b19683_4554, Row314FootRank.b19683_4716, Row314FootRank.b19683_5991, Row314FootRank.b19683_6333, Row314FootRank.b19683_6741, Row314FootRank.b19683_7263, Row314FootRank.b19683_7553, Row314FootRank.b19683_8039, Row314FootRank.b19683_9591, Row314FootRank.b19683_10365, Row314FootRank.b19683_10707, Row314FootRank.b19683_11115, Row314FootRank.b19683_11277, Row314FootRank.b19683_12552, Row314FootRank.b19683_12894, Row314FootRank.b19683_13302, Row314FootRank.b19683_13824, Row314FootRank.b19683_14114, Row314FootRank.b19683_16152, Row314FootRank.b19683_16301, Row314FootRank.b19683_16926, Row314FootRank.b19683_17268, Row314FootRank.b19683_17676, Row314FootRank.b19683_17838, Row314FootRank.b19683_18488, Row314FootRank.b19683_19113, Row314FootRank.b19683_19455, Row314FootRank.b59049_56, Row314FootRank.b59049_909, Row314FootRank.b59049_1716, Row314FootRank.b59049_2000, Row314FootRank.b59049_2486, Row314FootRank.b59049_2688, Row314FootRank.b59049_4187, Row314FootRank.b59049_4673, Row314FootRank.b59049_6090, Row314FootRank.b59049_8561, Row314FootRank.b59049_9047, Row314FootRank.b59049_9769, Row314FootRank.b59049_9819, Row314FootRank.b59049_11234, Row314FootRank.b59049_12651, Row314FootRank.b59049_13761, Row314FootRank.b59049_14031, Row314FootRank.b59049_14838, Row314FootRank.b59049_15122, Row314FootRank.b59049_16330, Row314FootRank.b59049_17025, Row314FootRank.b59049_17309, Row314FootRank.b59049_19739, Row314FootRank.b59049_20592, Row314FootRank.b59049_21399, Row314FootRank.b59049_21683, Row314FootRank.b59049_22169, Row314FootRank.b59049_22371, Row314FootRank.b59049_23870, Row314FootRank.b59049_24356, Row314FootRank.b59049_25773, Row314FootRank.b59049_28244, Row314FootRank.b59049_28730, Row314FootRank.b59049_29452, Row314FootRank.b59049_29502, Row314FootRank.b59049_30917, Row314FootRank.b59049_32334, Row314FootRank.b59049_33444, Row314FootRank.b59049_33714, Row314FootRank.b59049_34521, Row314FootRank.b59049_34805, Row314FootRank.b59049_36013, Row314FootRank.b59049_36708, Row314FootRank.b59049_36992, Row314FootRank.b59049_39422, Row314FootRank.b59049_40275, Row314FootRank.b59049_41082, Row314FootRank.b59049_41366, Row314FootRank.b59049_41852, Row314FootRank.b59049_42054, Row314FootRank.b59049_43553, Row314FootRank.b59049_44039, Row314FootRank.b59049_45456, Row314FootRank.b59049_47927, Row314FootRank.b59049_48413, Row314FootRank.b59049_49135, Row314FootRank.b59049_49185, Row314FootRank.b59049_50600, Row314FootRank.b59049_52017, Row314FootRank.b59049_53127, Row314FootRank.b59049_53397, Row314FootRank.b59049_54204, Row314FootRank.b59049_54488, Row314FootRank.b59049_55696, Row314FootRank.b59049_56391, Row314FootRank.b59049_56675, Row314FootRank.b6561_2003, Row314FootRank.b6561_2600, Row314FootRank.b6561_4058, Row314FootRank.b6561_4787, Row314FootRank.b6561_6245, Row314FootRank.b6561_6377, Row314FootRank.b19683_120, Row314FootRank.b19683_1221, Row314FootRank.b19683_2347, Row314FootRank.b19683_6681, Row314FootRank.b19683_7782, Row314FootRank.b19683_8908, Row314FootRank.b19683_13242, Row314FootRank.b19683_14343, Row314FootRank.b19683_15469, Row314FootRank.b59049_3179, Row314FootRank.b59049_5366, Row314FootRank.b59049_9740, Row314FootRank.b59049_11927, Row314FootRank.b59049_14600, Row314FootRank.b59049_22862, Row314FootRank.b59049_25049, Row314FootRank.b59049_29423, Row314FootRank.b59049_31610, Row314FootRank.b59049_34283, Row314FootRank.b59049_42545, Row314FootRank.b59049_44732, Row314FootRank.b59049_49106, Row314FootRank.b59049_51293, Row314FootRank.b59049_53966, Row314FootRank.b19683_413, Row314FootRank.b19683_10751, Row314FootRank.b19683_14993, Row314FootRank.b59049_1871, Row314FootRank.b59049_4190, Row314FootRank.b59049_6974, Row314FootRank.b59049_8432, Row314FootRank.b59049_13535, Row314FootRank.b59049_17312, Row314FootRank.b59049_21554, Row314FootRank.b59049_23873, Row314FootRank.b59049_26657, Row314FootRank.b59049_28115, Row314FootRank.b59049_33218, Row314FootRank.b59049_36995, Row314FootRank.b59049_41237, Row314FootRank.b59049_43556, Row314FootRank.b59049_46340, Row314FootRank.b59049_47798, Row314FootRank.b59049_56678, Row314FootRank.b59049_52901].flatMap (fun gs => gs.map (fun g => g.form))

theorem foot_mem {b : ℕ} (hit : Row314FootRank.Foot b) :
    ∃ g ∈ footGates, b % g.slope = g.constant % g.slope := by
  obtain ⟨gs, book, g, mem, cong⟩ := hit
  refine ⟨g.form, ?_, cong⟩
  cases book <;>
    exact List.mem_flatMap.mpr ⟨_, by simp [footGates], List.mem_map.mpr ⟨g, mem, rfl⟩⟩

/-- Parametrization of the 127-clause equation per donor line:
(w0, M, t0, dt, A, B) with w = w0 + M*s, t = t0 + dt*s,
Foot argument = A + B*s. -/
def towerParam : Fin 21 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := ![
    (24,27,2134488995017294112,2305843009213693952,314743209249270120644242,340010386766614455386112),
    (3,27,85263885851660844,576460752303423488,12572671552142501478034,85002596691653613846528),
    (43,81,626186543460043988,1152921504606846976,92334962952444246359698,170005193383307227693056),
    (6,81,50966214161763397244,590295810358705651712,7515274075436983504076434,87042659012253300578844672),
    (67,81,3871171660781624221,4611686018427387904,570827488412215181196946,680020773533228910772224),
    (20,81,4781020328751818787,18446744073709551616,704990133596428191121042,2720083094132915643088896),
    (5,81,341239152849549529,4611686018427387904,50317760522583175413394,680020773533228910772224),
    (13,81,407917729363643195540,2361183241434822606848,60149916701045371041611410,348170636049013202315378688),
    (78,81,71959200143409941440,73786976294838206464,10610815816346656325041810,10880332376531662572355584),
    (50,81,743241456861379847956,1180591620717411303424,109595412262951626860265106,174085318024506601157689344),
    (32,81,58702119551833713,144115188075855872,8655979740635192049298,21250649172913403461632),
    (29,81,3415329279581995593,9223372036854775808,503610794250042742226578,1360041547066457821544448),
    (50,81,181455433804047814,288230376151711744,26756692447009674526354,42501298345826806923264),
    (2,81,170435966981868454,4611686018427387904,25131805947278394818194,680020773533228910772224),
    (7,81,7281727094848056129,73786976294838206464,1073734350497914964622994,10880332376531662572355584),
    (69,81,996260112840019580,1152921504606846976,146904531198937927253650,170005193383307227693056),
    (29,81,6670564999183585,18014398509481984,983614832519614774930,2656331146614175432704),
    (78,81,8784082048756096,9007199254740992,1295265602581378956946,1328165573307087716352),
    (22,81,20455060511975136,72057594037927936,3016221402853805719186,10625324586456701730816),
    (2,81,2663061984091695,72057594037927936,392684467926225043090,10625324586456701730816),
    (22,81,40910121023950272,144115188075855872,6032442805707611373202,21250649172913403461632)]

def selectedGates : List Form :=
  [⟨492454744210,297538935552⟩, ⟨21625767442,16529940864⟩,
   ⟨15176431954,8264970432⟩, ⟨6230707858,5509980288⟩,
   ⟨14031830674,13060694016⟩]

theorem foot_check : ∀ j : Fin 21, ∀ g ∈ footGates,
    g ∈ selectedGates ∨
    (towerParam j).2.2.2.2.1 % Nat.gcd 309237645312 g.slope ≠
      g.constant % Nat.gcd 309237645312 g.slope := by
  decide +kernel


def seedTable : Fin 21 → Fin 5 → ℕ × ℕ := ![
    ![(278232837,3486784401), (57285546,387420489), (263888223,387420489), (60219528,129140163), (1075947,4782969)],
    ![(2040140631,3486784401), (381510489,387420489), (45659730,387420489), (5825928,129140163), (3617085,4782969)],
    ![(2777992081,10460353203), (290046868,1162261467), (367401463,1162261467), (307650760,387420489), (10184902,14348907)],
    ![(1391116929,10460353203), (821017221,1162261467), (764417256,1162261467), (127932135,387420489), (1966362,14348907)],
    ![(8617940959,10460353203), (731820487,1162261467), (460593769,1162261467), (348800971,387420489), (8979727,14348907)],
    ![(1915251338,10460353203), (1105982687,1162261467), (457045274,1162261467), (235386830,387420489), (6942449,14348907)],
    ![(696883262,10460353203), (946593059,1162261467), (675366341,1162261467), (176153054,387420489), (8518694,14348907)],
    ![(7885320124,10460353203), (769226395,1162261467), (464511037,1162261467), (14824390,387420489), (8443534,14348907)],
    ![(5788333302,10460353203), (65274171,1162261467), (774735918,1162261467), (331900818,387420489), (12922170,14348907)],
    ![(2291905418,10460353203), (844594097,1162261467), (235163381,1162261467), (110631065,387420489), (11775911,14348907)],
    ![(4553400938,10460353203), (921499772,1162261467), (378075065,1162261467), (287489930,387420489), (2703488,14348907)],
    ![(8681752235,10460353203), (89646131,1162261467), (1116294239,1162261467), (285556862,387420489), (854984,14348907)],
    ![(5834591240,10460353203), (531856256,1162261467), (841274636,1162261467), (214851335,387420489), (713579,14348907)],
    ![(6927703121,10460353203), (203844116,1162261467), (1094878865,1162261467), (208245089,387420489), (11912915,14348907)],
    ![(301316767,10460353203), (389564971,1162261467), (1099026718,1162261467), (268771129,387420489), (7188109,14348907)],
    ![(7163551374,10460353203), (26560293,1162261467), (103914888,1162261467), (44164185,387420489), (4978653,14348907)],
    ![(249964490,10460353203), (251291837,1162261467), (552940049,1162261467), (215679458,387420489), (3630530,14348907)],
    ![(374140050,10460353203), (376794744,1162261467), (980091168,1162261467), (305569986,387420489), (10612293,14348907)],
    ![(2292296458,10460353203), (839801461,1162261467), (915213514,1162261467), (346622755,387420489), (6632383,14348907)],
    ![(1079611742,10460353203), (789378212,1162261467), (864790265,1162261467), (296199506,387420489), (13604762,14348907)],
    ![(3947058580,10460353203), (315157414,1162261467), (933994174,1162261467), (68568061,387420489), (13364131,14348907)]]

theorem receipt_data : ∀ j : Fin 21, ∀ i : Fin 5,
    (Row314ExceptionalBatchTernary.book j i).seed = (seedTable j i).1 ∧
    (Row314ExceptionalBatchTernary.book j i).period = (seedTable j i).2 := by
  decide +kernel


#print axioms virtual_false
#print axioms direct_false
#print axioms image_false
end CollatzConjecture.Row314ExceptionalFloorHull
