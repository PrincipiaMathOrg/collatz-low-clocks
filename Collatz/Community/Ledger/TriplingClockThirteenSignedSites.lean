import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge

/-!
# Funded signed sites for upper clock 13
The upper arm meets the orbit of an explicit site B/F−1. A checked route
from the site ends at a positive value whose product by 38 is strictly below
the original parent rank. The lower arm is funded after stripping its twos.
The finite physical parametrization uses the clock-21 progression argument.
-/
namespace CollatzConjecture.TriplingClockThirteenSignedSites
open TriplingAffineRoute

private def digits (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private structure Row where
  depth : ℕ
  phase : ℕ
  seed : ℕ
  factor : ℕ
  site : EarlySignedAffine
  clocks : ℕ × ℕ
  route : String

private def row (i : Fin 51) : Row := match i.val with
  | 0 => ⟨7, 10, 32153, 4, ⟨1028895, 4718592⟩, (21, 19), "OOOOOHOHHORHI"⟩
  | 1 => ⟨8, 11, 130867, 4, ⟨8375487, 9437184⟩, (22, 20), "OOOOOOHOHHORHOHOH"⟩
  | 2 => ⟨9, 11, 98099, 8, ⟨6278335, 9437184⟩, (23, 20), "OOOOOOHOHHORH"⟩
  | 3 => ⟨9, 12, 103697, 4, ⟨13273215, 18874368⟩, (23, 21), "OOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩
  | 4 => ⟨10, 12, 87313, 8, ⟨11176063, 18874368⟩, (24, 21), "OOOOOOOHOHHORHI"⟩
  | 5 => ⟨10, 13, 40027, 4, ⟨10246911, 37748736⟩, (24, 22), "OOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩
  | 6 => ⟨11, 13, 105563, 8, ⟨27024127, 37748736⟩, (25, 22), "OOOOOOOOHOHHORHOHOHODDIDDIDIDIIRH"⟩
  | 7 => ⟨11, 14, 138953, 4, ⟨71143935, 75497472⟩, (25, 23), "OOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩
  | 8 => ⟨12, 14, 24265, 8, ⟨12423679, 75497472⟩, (26, 23), "OOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩
  | 9 => ⟨12, 15, 84547, 4, ⟨86576127, 150994944⟩, (26, 24), "OOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩
  | 10 => ⟨13, 15, 100931, 8, ⟨103353343, 150994944⟩, (27, 24), "OOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩
  | 11 => ⟨13, 16, 22721, 4, ⟨46532607, 301989888⟩, (27, 25), "ODGOHHOHOOHOOHHOOOOHHIDIIRHH"⟩
  | 12 => ⟨14, 16, 104641, 8, ⟨214304767, 301989888⟩, (28, 25), "OOOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩
  | 13 => ⟨14, 17, 29419, 4, ⟨120500223, 603979776⟩, (28, 26), "ODGOHHOHOOHOOHOHHORHHOOHH"⟩
  | 14 => ⟨15, 17, 144107, 4, ⟨1180524543, 1207959552⟩, (29, 27), "ODGOHHOHOOHOOHOOOOOOOHHHHORDIDIDIIRHH"⟩
  | 15 => ⟨15, 18, 119033, 4, ⟨975118335, 1207959552⟩, (29, 27), "OOOOOOOOOOOOOHOHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHI"⟩
  | 16 => ⟨16, 18, 102649, 4, ⟨1681801215, 2415919104⟩, (30, 28), "ODGOHHOHOOHOOHOOHHOOOOHHIDIIRHHOOHH"⟩
  | 17 => ⟨16, 19, 45139, 4, ⟨739557375, 2415919104⟩, (30, 28), "ODGOHHOHOOHOOHOOHHHOOOHHHHHHI"⟩
  | 18 => ⟨17, 19, 110675, 4, ⟨3626598399, 4831838208⟩, (31, 29), "ODGOHHOHOOHOOHOOHOHHORHHOOHH"⟩
  | 19 => ⟨17, 20, 91505, 4, ⟨2998435839, 4831838208⟩, (31, 29), "ODGOHHOHOOHOOHOOHOHOHHOHOHHHHII"⟩
  | 20 => ⟨18, 20, 124273, 4, ⟨8144355327, 9663676416⟩, (32, 30), "OOOOOOOOOOOOOOOOHHHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHI"⟩
  | 21 => ⟨18, 21, 117883, 4, ⟨7725580287, 9663676416⟩, (32, 30), "OOOOOOOOOOOOOOOOHOHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHIDDDIDROOHHOHH"⟩
  | 22 => ⟨19, 21, 134267, 4, ⟨17598644223, 19327352832⟩, (33, 31), "ODGOHHOHOOHOOHOOHOOHHHOOOHHHHHHII"⟩
  | 23 => ⟨19, 22, 82985, 4, ⟨10877009919, 19327352832⟩, (33, 31), "ODGOHHOHOOHOOHOOHOOHHOOHHIDROOHHOHHH"⟩
  | 24 => ⟨20, 22, 17449, 4, ⟨4574150655, 38654705664⟩, (34, 32), "ODGOHHOHOOHOOHOOHOOHOHOHHOHOHHHHIDGOHHIDIIDDDIIDIDIDDDIIIDIIIIGHOOHHOHHHHHHHH"⟩
  | 25 => ⟨20, 23, 49507, 4, ⟨12977963007, 38654705664⟩, (34, 32), "ODGOHHOHOOHOOHOOHOOHOHHOROOHHOHHH"⟩
  | 26 => ⟨21, 23, 16739, 4, ⟨8776056831, 77309411328⟩, (35, 33), "OOOOOOOOOOOOOOOOOOOHHHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHIDDDIDROOHHOHH"⟩
  | 27 => ⟨22, 24, 109345, 4, ⟨114656542719, 154618822656⟩, (36, 34), "ODGOHHOHOOHOOHOOHOOHOOHHOOHHIDROOHHOHHH"⟩
  | 28 => ⟨22, 25, 47371, 4, ⟨49672093695, 154618822656⟩, (36, 34), "ODGOHHOHOOHOOHOOHOOHOOHHHOHHHOOHHHH"⟩
  | 29 => ⟨23, 25, 112907, 4, ⟨236783140863, 309237645312⟩, (37, 35), "ODGOHHOHOOHOOHOOHOOHOOHOHHOROOHHOHHH"⟩
  | 30 => ⟨24, 27, 134515, 4, ⟨564196802559, 618475290624⟩, (38, 36), "ODGOHHOHOOHOOHOOHOOHOOHOOOOOOHHHOHHHHIIDIDROOHODDIRH"⟩
  | 31 => ⟨25, 27, 3443, 4, ⟨28881977343, 1236950581248⟩, (39, 37), "ODGOHHOHOOHOOHOOHOOHOOHOOHHHOHHHOOHHHH"⟩
  | 32 => ⟨25, 28, 88529, 4, ⟨742635077631, 1236950581248⟩, (39, 37), "ODGOHHOHOOHOOHOOHOOHOOHOOHHOOOHHHHHOHHHH"⟩
  | 33 => ⟨26, 29, 2203, 4, ⟨36960206847, 2473901162496⟩, (40, 38), "ODGOHHOHOOHOOHOOHOOHOOHOOHOHHORHOR"⟩
  | 34 => ⟨27, 29, 116891, 4, ⟨3922211110911, 4947802324992⟩, (41, 39), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOOOOOHHHOHHHHIIDIDROOHODDIRH"⟩
  | 35 => ⟨28, 30, 93577, 4, ⟨6279846166527, 9895604649984⟩, (42, 40), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHHOOOHHHHHOHHHH"⟩
  | 36 => ⟨28, 31, 42115, 4, ⟨2826289807359, 9895604649984⟩, (42, 40), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHHHOOHHHOOHODDIRDIDROOHH"⟩
  | 37 => ⟨29, 31, 107651, 4, ⟨14448672636927, 19791209299968⟩, (43, 41), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOHHORHOR"⟩
  | 38 => ⟨29, 32, 90497, 4, ⟨12146301730815, 19791209299968⟩, (43, 41), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOHOHHHOHOOHODDIRDIDROOHHH"⟩
  | 39 => ⟨31, 33, 35627, 4, ⟨19127099981823, 79164837199872⟩, (45, 43), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHHHOOHHHOOHODDIRDIDROOHHH"⟩
  | 40 => ⟨31, 34, 99257, 4, ⟨53288196112383, 79164837199872⟩, (45, 43), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHHOOHOHOHHHHIIDDDIIIR"⟩
  | 41 => ⟨32, 34, 33721, 4, ⟨36207648047103, 158329674399744⟩, (46, 44), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOHOHHHOHOOHODDIRDIDROOHHH"⟩
  | 42 => ⟨32, 35, 104083, 4, ⟨111758270267391, 158329674399744⟩, (46, 44), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHHHHOHHH"⟩
  | 43 => ⟨33, 36, 94769, 4, ⟨203514877837311, 316659348799488⟩, (47, 45), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOOHOHHORHHOHHH"⟩
  | 44 => ⟨34, 36, 78385, 4, ⟨336661011496959, 633318697598976⟩, (48, 46), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHHOOHOHOHHHHIIDDDIIIR"⟩
  | 45 => ⟨34, 37, 135355, 4, ⟨581345298350079, 633318697598976⟩, (48, 46), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHHHOHOHHHOHHHH"⟩
  | 46 => ⟨35, 37, 53435, 4, ⟨459003154923519, 1266637395197952⟩, (49, 47), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHHHHOHHH"⟩
  | 47 => ⟨36, 38, 105193, 4, ⟨1807201979072511, 2533274790395904⟩, (50, 48), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOOHOHHORHHOHHHH"⟩
  | 48 => ⟨37, 39, 78755, 4, ⟨2706001195171839, 5066549580791808⟩, (51, 49), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHHHOHOHHHOHHHH"⟩
  | 49 => ⟨37, 40, 64481, 4, ⟨2215550289707007, 5066549580791808⟩, (51, 49), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHHOOOOOHOHHHHOODDDDDDIDDIIDIDIIIIIIIIIIIIIIIIIIIIIIIII"⟩
  | _ => ⟨38, 41, 92491, 4, ⟨6355933122789375, 10133099161583616⟩, (52, 50), "ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHORHHHII"⟩

/-- Physical depth and exponent pairs admitted by this certificate. -/
def clockThirteenSignedSiteProfiles : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin 51 => ((row i).depth,(row i).phase)

private def base (i : Fin 51) : EarlySignedAffine :=
  ⟨2^(row i).depth*(row i).seed, 2^(row i).depth*147456⟩
private def upper (i : Fin 51) : EarlySignedAffine :=
  ⟨9*(base i).seed-1, 9*(base i).stride⟩
private def good (i : Fin 51) : Prop :=
  let r := row i
  6≤r.depth ∧ 0<r.seed ∧ r.seed<147456 ∧ (3^r.phase*r.seed)%16384=8193 ∧
  Nat.gcd 16384 (3^r.phase)=1 ∧ (2^r.depth*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.depth)=1 ∧
  r.factor*r.site.seed≤(base i).seed ∧ r.factor*r.site.stride≤(base i).stride ∧
  earlySignedCheck (base i) r.site 0 r.clocks (upper i) []=true ∧
  checkIntervalRoute r.site.seed r.site.stride r.factor 38 (digits r.route)=true
private instance (i : Fin 51) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem allRows : ∀ i : Fin 51, good i := by decide +kernel

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- The table's full physical progressions at upper clock 13, for every compatible rank. -/
theorem triplingClockThirteenFundedSignedSiteProfiles {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (profile : (d,D) ∈ clockThirteenSignedSiteProfiles)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp profile
  have hid : (row i).depth=d := congrArg Prod.fst hi
  have hiD : (row i).phase=D := congrArg Prod.snd hi
  obtain ⟨depth,positive,small,r₂,g₂,r₉,g₉,seedBudget,strideBudget,joinPath,pass⟩ := allRows i
  rw [hiD] at r₂ g₂
  rw [hid] at r₉ g₉
  have h₂ : 3^D*u ≡ 3^D*(row i).seed [MOD 16384] := by
    change (3^D*u)%16384 = (3^D*(row i).seed)%16384
    rw [physical, r₂]
    obtain ⟨v',hv'⟩ := hv
    change (1+8192*v)%16384=8193
    omega
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  rw [g₂, Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*(row i).seed [MOD 9] := adm.trans r₉.symm
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉, Nat.div_one] at hu₉
  have congruence := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 16384)).mp ⟨hu₉,hu₂⟩
  change u%147456 = (row i).seed%147456 at congruence
  rw [Nat.mod_eq_of_lt small] at congruence
  have raw : (row i).seed + 147456*(u/147456) = u := by
    rw [← congruence, Nat.mod_add_div]
  have start : (base i).value (u/147456) = 2^d*u := by
    simp only [base, EarlySignedAffine.value, hid, Nat.mul_assoc, ← Nat.mul_add, raw]
  have basePositive : 0 < (base i).seed :=
    Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have finish : (upper i).value (u/147456) = 9*(2^d*u)-1 := by
    rw [← start]
    simp only [upper, EarlySignedAffine.value, Nat.mul_add, Nat.mul_assoc]
    omega

  let k := u/147456
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have cap : (row i).factor*((row i).site.seed+(row i).site.stride*k) ≤ (base i).value k := by
    simp only [EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add seedBudget (Nat.mul_le_mul_right k strideBudget)
  have budget := cap.trans (start.le.trans rank)
  obtain ⟨y, yPos, fee, labels⟩ := TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw pass k budget below
  have left := earlySignedCheck_sound hp hw joinPath k start.le below
  rw [finish] at left
  have pay := TriplingInitialInterval38.initial_interval hp hw below yPos (fee.trans_le budget)
  have hu : 0<u := by clear * - raw positive; omega
  rw [hid] at depth
  have lowPrice := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^6)
    (Nat.pow_le_pow_right (by decide) depth)) hu
  have low := (strip hp d u).trans (TriplingInitialInterval38.initial_interval hp hw below hu (lowPrice.trans_le rank))
  exact low.trans (left.trans (labels.trans pay)).symm

#print axioms triplingClockThirteenFundedSignedSiteProfiles
end CollatzConjecture.TriplingClockThirteenSignedSites
