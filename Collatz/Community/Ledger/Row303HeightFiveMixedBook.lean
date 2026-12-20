import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row303HeightFiveMixedBook

open ThreeHeightSixGateCertificates
open ThreeCompanionSevenRank (Cheap7)
open private endpoints_labels mod_val from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def Row (c : ℕ) : Prop := c % 288 = 244 ∨ c % 288 = 82

instance (c : ℕ) : Decidable (Row c) := by
  unfold Row
  infer_instance

def GoodGate (source : Form) (g : Gate) : Prop :=
  g.Valid source ∧ Row g.form.constant ∧ g.form.slope % 288 = 0

instance (source : Form) (g : Gate) : Decidable (GoodGate source g) := by
  unfold GoodGate
  infer_instance

private theorem fee {source : Form} {g : Gate} (ok : GoodGate source g) (u : ℕ) :
    Cheap7 (value g.form u) ∧ Row (value g.form u) ∧ 0 < value g.form u ∧
      value g.form u % 9 = 1 ∧ value g.form u ≤ 2^34 * value source u := by
  obtain ⟨⟨pos,_,safe,constant,slope⟩,row,fixed⟩ := ok
  obtain ⟨cheap,_,unit⟩ := safe_at safe u
  have sameRow : Row (value g.form u) :=
    row.elim (fun h => Or.inl (mod_val g.form u _ _ h fixed))
      (fun h => Or.inr (mod_val g.form u _ _ h fixed))
  refine ⟨cheap,sameRow,by unfold value; omega,unit,?_⟩
  calc
    _ ≤ 2^34 * source.constant + (2^34 * source.slope) * u :=
      Nat.add_le_add constant (Nat.mul_le_mul_right u slope)
    _ = _ := by unfold value; ring

abbrev Buy (P : ℕ → Prop) (caller : ℕ) : Prop :=
  ∀ c, Cheap7 c → Row c → 0 < c → c % 9 = 1 → c ≤ 2^34 * caller → (P c ↔ P (9*c-1))

private theorem gate_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : GoodGate source g) (u : ℕ)
    (buy : Buy P (value source u)) :
    P (value g.entry u) ↔ P (value g.exit u) := by
  obtain ⟨cheap,row,pos,unit,cap⟩ := fee ok u
  have pay := buy _ cheap row pos unit cap
  obtain ⟨low,high⟩ := endpoints_labels inv (k:=u) ok.1.1 ok.1.2.1
  have forward := low.symm.trans (pay.trans high)
  cases direction : g.backwards
  · simpa [Gate.entry,Gate.exit,direction] using forward
  · simpa [Gate.entry,Gate.exit,direction] using forward.symm

private theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {path : List Gate} {a b : Form}
    (fees : path.all (fun g => decide (GoodGate source g)) = true)
    (valid : connects a path b = true) (u : ℕ) (buy : Buy P (value source u)) :
    P (value a u) ↔ P (value b u) := by
  induction path generalizing a with
  | nil =>
    rw [show a=b from of_decide_eq_true valid]
  | cons g tail ih =>
    have ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp fees
    have ⟨first,next⟩ := Bool.and_eq_true_iff.mp valid
    rw [show a=g.entry from of_decide_eq_true first]
    exact (gate_sound inv (of_decide_eq_true ok) u buy).trans (ih rest next)

structure Leaf where
  seed : ℕ
  period : ℕ
  clock : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨523+576*l.seed,576*l.period⟩

def Leaf.Valid (l : Leaf) : Prop :=
  2^l.clock ∣ l.source.slope ∧ l.gates.all (fun g => decide (GoodGate l.source g)) = true ∧
    connects (endpoint l.source l.clock) l.gates (endpoint (upper l.source) l.clock) = true

instance (l : Leaf) : Decidable l.Valid := by
  unfold Leaf.Valid
  infer_instance

theorem Leaf.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (ok : l.Valid) (u : ℕ) (buy : Buy P (value l.source u)) :
    P (value l.source u) ↔ P (9 * value l.source u - 1) := by
  obtain ⟨precision,fees,path⟩ := ok
  have pos : 0 < l.source.constant := by change 0 < 523+576*l.seed; omega
  obtain ⟨low,high⟩ := endpoints_labels inv (k:=u) pos precision
  exact low.trans ((path_sound inv fees path u buy).trans high.symm)

private def case634 : Leaf := ⟨634, 98304, 21, [
  ⟨⟨15603508, 2415919104⟩, 28, false⟩,
  ⟨⟨5991744340, 927712935936⟩, 35, false⟩,
  ⟨⟨45499805812, 7044820107264⟩, 30, false⟩,
  ⟨⟨4493807956, 695784701952⟩, 33, true⟩
]⟩

private def case1518 : Leaf := ⟨1518, 6144, 17, [
  ⟨⟨1343833876, 5435817984⟩, 26, false⟩,
  ⟨⟨290268123058, 1174136684544⟩, 29, true⟩,
  ⟨⟨9332146, 37748736⟩, 22, true⟩
]⟩

private def case1658 : Leaf := ⟨1658, 6144, 17, [
  ⟨⟨67186, 248832⟩, 10, true⟩,
  ⟨⟨7256404, 26873856⟩, 12, false⟩,
  ⟨⟨5096404, 18874368⟩, 21, true⟩,
  ⟨⟨81556498, 301989888⟩, 25, false⟩,
  ⟨⟨10439230258, 38654705664⟩, 32, false⟩,
  ⟨⟨45875476, 169869312⟩, 21, true⟩,
  ⟨⟨734011156, 2717908992⟩, 25, false⟩,
  ⟨⟨20878545394, 77309411328⟩, 33, false⟩,
  ⟨⟨20389204, 75497472⟩, 23, true⟩
]⟩

private def case2426 : Leaf := ⟨2426, 12288, 18, [
  ⟨⟨5591602, 28311552⟩, 20, false⟩,
  ⟨⟨45806425876, 231928233984⟩, 33, true⟩,
  ⟨⟨954293716, 4831838208⟩, 29, false⟩,
  ⟨⟨238573396, 1207959552⟩, 27, true⟩
]⟩

private def case2670 : Leaf := ⟨2670, 12288, 18, [
  ⟨⟨16803954964, 77309411328⟩, 33, true⟩,
  ⟨⟨8401981204, 38654705664⟩, 32, true⟩,
  ⟨⟨16410034, 75497472⟩, 23, true⟩
]⟩

private def case2682 : Leaf := ⟨2682, 12288, 18, [
  ⟨⟨527481172, 2415919104⟩, 28, false⟩,
  ⟨⟨455743739314, 2087354105856⟩, 33, true⟩,
  ⟨⟨18989322580, 86973087744⟩, 30, true⟩
]⟩

private def case3566 : Leaf := ⟨3566, 6144, 17, [
  ⟨⟨8218162, 14155776⟩, 19, false⟩,
  ⟨⟨11220528340, 19327352832⟩, 31, false⟩,
  ⟨⟨130876242990868, 225434243432448⟩, 35, true⟩,
  ⟨⟨5610263986, 9663676416⟩, 30, true⟩
]⟩

private def case3706 : Leaf := ⟨3706, 6144, 17, [
  ⟨⟨150130, 248832⟩, 10, true⟩,
  ⟨⟨1457615188, 2415919104⟩, 28, false⟩,
  ⟨⟨259424020, 429981696⟩, 16, false⟩,
  ⟨⟨1457614036, 2415919104⟩, 28, true⟩
]⟩

private def case4730 : Leaf := ⟨4730, 24576, 19, [
  ⟨⟨59528598868, 309237645312⟩, 35, false⟩,
  ⟨⟨7232724762580, 37572373905408⟩, 34, false⟩,
  ⟨⟨1525652879572, 7925422620672⟩, 27, true⟩,
  ⟨⟨535757392306, 2783138807808⟩, 35, true⟩,
  ⟨⟨33484837204, 173946175488⟩, 31, true⟩
]⟩

private def case5614 : Leaf := ⟨5614, 6144, 17, [
  ⟨⟨12936754, 14155776⟩, 19, false⟩,
  ⟨⟨141303834676, 154618822656⟩, 34, false⟩,
  ⟨⟨5722805304244, 6262062317568⟩, 33, false⟩,
  ⟨⟨141303833812, 154618822656⟩, 34, true⟩
]⟩

private def case5754 : Leaf := ⟨5754, 6144, 17, [
  ⟨⟨233074, 248832⟩, 10, true⟩,
  ⟨⟨70717204, 75497472⟩, 23, true⟩,
  ⟨⟨1105012, 1179648⟩, 17, true⟩
]⟩

private def case6522 : Leaf := ⟨6522, 12288, 18, [
  ⟨⟨264178, 497664⟩, 11, true⟩,
  ⟨⟨246235623346, 463856467968⟩, 34, false⟩,
  ⟨⟨1282477204, 2415919104⟩, 28, true⟩
]⟩

private def case6766 : Leaf := ⟨6766, 12288, 18, [
  ⟨⟨340589678932, 618475290624⟩, 36, false⟩,
  ⟨⟨997821298, 1811939328⟩, 26, true⟩,
  ⟨⟨170294863060, 309237645312⟩, 35, true⟩
]⟩

private def case6778 : Leaf := ⟨6778, 12288, 18, [
  ⟨⟨166598452, 301989888⟩, 25, false⟩,
  ⟨⟨63973802836, 115964116992⟩, 32, false⟩,
  ⟨⟨485801062516, 880602513408⟩, 27, false⟩,
  ⟨⟨47980351828, 86973087744⟩, 30, true⟩
]⟩

private def case8826 : Leaf := ⟨8826, 98304, 21, [
  ⟨⟨1735440724, 19327352832⟩, 31, false⟩,
  ⟨⟨54232498, 603979776⟩, 26, true⟩
]⟩

private def case10618 : Leaf := ⟨10618, 12288, 18, [
  ⟨⟨260970292, 301989888⟩, 25, false⟩,
  ⟨⟨3131643412, 3623878656⟩, 27, false⟩,
  ⟨⟨66808393012, 77309411328⟩, 33, true⟩
]⟩

private def case10862 : Leaf := ⟨10862, 12288, 18, [
  ⟨⟨25028146, 28311552⟩, 20, false⟩,
  ⟨⟨17085879892, 19327352832⟩, 31, false⟩,
  ⟨⟨1230183348436, 1391569403904⟩, 34, true⟩
]⟩

private def case10874 : Leaf := ⟨10874, 12288, 18, [
  ⟨⟨66815506, 75497472⟩, 23, true⟩,
  ⟨⟨6263956, 7077888⟩, 18, true⟩,
  ⟨⟨133630804, 150994944⟩, 24, false⟩,
  ⟨⟨7216063858, 8153726976⟩, 25, true⟩,
  ⟨⟨18265662676, 20639121408⟩, 20, true⟩,
  ⟨⟨37583668, 42467328⟩, 19, true⟩
]⟩

private def case12922 : Leaf := ⟨12922, 24576, 19, [
  ⟨⟨317593396, 603979776⟩, 26, false⟩,
  ⟨⟨121955861332, 231928233984⟩, 33, false⟩,
  ⟨⟨926102319220, 1761205026816⟩, 28, false⟩,
  ⟨⟨91466895700, 173946175488⟩, 31, true⟩
]⟩

private def case21114 : Leaf := ⟨21114, 24576, 19, [
  ⟨⟨4151359828, 4831838208⟩, 29, false⟩,
  ⟨⟨597795811156, 695784701952⟩, 33, false⟩,
  ⟨⟨66421756756, 77309411328⟩, 33, true⟩
]⟩

private def case33402 : Leaf := ⟨33402, 98304, 21, [
  ⟨⟨6567278932, 19327352832⟩, 31, false⟩,
  ⟨⟨2393773174900, 7044820107264⟩, 30, false⟩,
  ⟨⟨236422041940, 695784701952⟩, 33, true⟩
]⟩

private def case41594 : Leaf := ⟨41594, 98304, 21, [
  ⟨⟨255559186, 603979776⟩, 26, true⟩,
  ⟨⟨23958676, 56623104⟩, 21, true⟩,
  ⟨⟨511118164, 1207959552⟩, 27, false⟩,
  ⟨⟨130846255156, 309237645312⟩, 35, true⟩
]⟩

private def case66170 : Leaf := ⟨66170, 98304, 21, [
  ⟨⟨406554130, 603979776⟩, 26, true⟩,
  ⟨⟨38114452, 56623104⟩, 21, true⟩,
  ⟨⟨813108052, 1207959552⟩, 27, false⟩,
  ⟨⟨1405050713812, 2087354105856⟩, 33, false⟩,
  ⟨⟨13009728340, 19327352832⟩, 31, true⟩
]⟩

private def case74362 : Leaf := ⟨74362, 98304, 21, [
  ⟨⟨1827542836, 2415919104⟩, 28, false⟩,
  ⟨⟨21930513940, 28991029248⟩, 30, false⟩,
  ⟨⟨467850964276, 618475290624⟩, 36, true⟩
]⟩

def book : List Leaf := [
  case634, case1518, case1658, case2426, case2670, case2682,
  case3566, case3706, case4730, case5614, case5754, case6522,
  case6766, case6778, case8826, case10618, case10862, case10874,
  case12922, case21114, case33402, case41594, case66170, case74362
]

private theorem book_valid : (book.all fun l => decide l.Valid) = true := by
  decide +kernel

def accepts (k : ℕ) : Bool := book.any fun l => decide (k % l.period = l.seed)

/-- The eight residual classes in the published height-five partial cover. -/
def ReportedResidue (k : ℕ) : Prop :=
  k % 32768 = 634 ∨
  k % 32768 = 8826 ∨
  k % 8192 = 4730 ∨
  k % 4096 = 2682 ∨
  k % 4096 = 2426 ∨
  k % 4096 = 2670 ∨
  k % 2048 = 1658 ∨
  k % 2048 = 1518

theorem covers_reported (k : ℕ) (hit : ReportedResidue k) : accepts k = true := by
  unfold ReportedResidue at hit
  rcases hit with case0 | case1 | case2 | case3 | case4 | case5 | case6 | case7
  · have lifted : (k % 98304) % 32768 = 634 :=
      (Nat.mod_mod_of_dvd k (by decide : 32768 ∣ 98304)).trans case0
    have range := Nat.mod_lt k (by decide : 0 < 98304)
    rcases (show k % 98304 = 634 ∨ k % 98304 = 33402 ∨ k % 98304 = 66170 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case634, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case33402, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case66170, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 98304) % 32768 = 8826 :=
      (Nat.mod_mod_of_dvd k (by decide : 32768 ∣ 98304)).trans case1
    have range := Nat.mod_lt k (by decide : 0 < 98304)
    rcases (show k % 98304 = 8826 ∨ k % 98304 = 41594 ∨ k % 98304 = 74362 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case8826, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case41594, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case74362, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 24576) % 8192 = 4730 :=
      (Nat.mod_mod_of_dvd k (by decide : 8192 ∣ 24576)).trans case2
    have range := Nat.mod_lt k (by decide : 0 < 24576)
    rcases (show k % 24576 = 4730 ∨ k % 24576 = 12922 ∨ k % 24576 = 21114 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case4730, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case12922, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case21114, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 12288) % 4096 = 2682 :=
      (Nat.mod_mod_of_dvd k (by decide : 4096 ∣ 12288)).trans case3
    have range := Nat.mod_lt k (by decide : 0 < 12288)
    rcases (show k % 12288 = 2682 ∨ k % 12288 = 6778 ∨ k % 12288 = 10874 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case2682, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case6778, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case10874, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 12288) % 4096 = 2426 :=
      (Nat.mod_mod_of_dvd k (by decide : 4096 ∣ 12288)).trans case4
    have range := Nat.mod_lt k (by decide : 0 < 12288)
    rcases (show k % 12288 = 2426 ∨ k % 12288 = 6522 ∨ k % 12288 = 10618 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case2426, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case6522, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case10618, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 12288) % 4096 = 2670 :=
      (Nat.mod_mod_of_dvd k (by decide : 4096 ∣ 12288)).trans case5
    have range := Nat.mod_lt k (by decide : 0 < 12288)
    rcases (show k % 12288 = 2670 ∨ k % 12288 = 6766 ∨ k % 12288 = 10862 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case2670, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case6766, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case10862, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 6144) % 2048 = 1658 :=
      (Nat.mod_mod_of_dvd k (by decide : 2048 ∣ 6144)).trans case6
    have range := Nat.mod_lt k (by decide : 0 < 6144)
    rcases (show k % 6144 = 1658 ∨ k % 6144 = 3706 ∨ k % 6144 = 5754 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case1658, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case3706, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case5754, by simp [book], decide_eq_true h⟩
  · have lifted : (k % 6144) % 2048 = 1518 :=
      (Nat.mod_mod_of_dvd k (by decide : 2048 ∣ 6144)).trans case7
    have range := Nat.mod_lt k (by decide : 0 < 6144)
    rcases (show k % 6144 = 1518 ∨ k % 6144 = 3566 ∨ k % 6144 = 5614 by omega) with h | h | h
    · exact List.any_eq_true.mpr ⟨case1518, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case3566, by simp [book], decide_eq_true h⟩
    · exact List.any_eq_true.mpr ⟨case5614, by simp [book], decide_eq_true h⟩
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (covered : accepts k = true) (buy : Buy P (523 + 576*k)) :
    P (523 + 576*k) ↔ P (9 * (523 + 576*k) - 1) := by
  obtain ⟨l,member,hit⟩ := List.any_eq_true.mp covered
  have valid := of_decide_eq_true (List.all_eq_true.mp book_valid l member)
  let u := k / l.period
  have phase : k % l.period = l.seed := of_decide_eq_true hit
  have split : k = l.seed + l.period * u := by
    simpa only [phase,u] using (Nat.mod_add_div k l.period).symm
  have price : 523+576*k = value l.source u := calc
    _ = 523+576*(l.seed+l.period*u) := congrArg (fun j : ℕ => 523+576*j) split
    _ = _ := by unfold value Leaf.source; ring
  rw [price] at buy ⊢
  exact Leaf.pay inv valid u buy

theorem pay_reported {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (covered : ReportedResidue k) (buy : Buy P (523 + 576*k)) :
    P (523 + 576*k) ↔ P (9 * (523 + 576*k) - 1) :=
  pay inv (covers_reported k covered) buy

#print axioms pay_reported
end CollatzConjecture.Row303HeightFiveMixedBook
