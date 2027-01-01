import Collatz.Community.Ledger.WeightedCentreUnitPhaseBlockNow

namespace CollatzConjecture.WeightedCentreAmortizedDigitTableNow
open Function TriplingNineStackedThree WeightedCentreUnitPhaseBlockNow
set_option maxHeartbeats 5000000

/-- The eighteen abstract pairs of unit residues with equal residue
modulo three. No physical grade or trajectory enumeration. -/
def indices (x y : ℕ) : ℕ × ℕ :=
  match x%9,y%9 with
  | 1,1 => (2,2)
  | 4,4 => (2,2)
  | 7,7 => (4,4)
  | 2,2 => (1,1)
  | 5,5 => (3,3)
  | 8,8 => (1,1)
  | 1,7 => (2,4)
  | 4,1 => (2,4)
  | 7,4 => (6,2)
  | 2,8 => (3,1)
  | 5,2 => (3,1)
  | 8,5 => (1,5)
  | 1,4 => (4,2)
  | 4,7 => (2,6)
  | 7,1 => (4,2)
  | 2,5 => (1,3)
  | 5,8 => (5,1)
  | 8,2 => (1,3)
  | _,_ => (0,0)

def leftIndex (x y : ℕ) : ℕ := (indices x y).1
def rightIndex (x y : ℕ) : ℕ := (indices x y).2
def clock (x y : ℕ) : ℕ := max (leftIndex x y) (rightIndex x y)
def newResidue (x y : ℕ) : ℕ := out (clock x y) (leftIndex x y) x % 3
def potential (r : ℕ) : ℕ := if r%3=1 then 1 else 0

/-- Natural amortized cost. Subtraction is exact on the selected
unit table, as table_sound also states. -/
def charge (x y : ℕ) : ℕ :=
  clock x y + potential (newResidue x y) - potential x

def label (x y : ℕ) : ℕ :=
  if x%9=y%9 then
    if charge x y=1 then 3 else if charge x y=2 then 4 else 5
  else charge x y

/-- Explicit soundness of each selected pair, including the unit
residue and cost profile. -/
theorem table_sound : ∀ x y : Fin 9,
    x.val%3≠0 → x.val%3=y.val%3 →
    let X := x.val
    let Y := y.val
    let ix := leftIndex X Y
    let iy := rightIndex X Y
    let K := clock X Y
    0 < ix ∧ ix ≤ K ∧ 0 < iy ∧ iy ≤ K ∧ K≤6 ∧
    0<base ix X ∧ base ix X%3≠0 ∧ 3*base ix X+1=2^ix*X ∧
    0<base iy Y ∧ base iy Y%3≠0 ∧ 3*base iy Y+1=2^iy*Y ∧
    out K iy Y%3=newResidue X Y ∧ newResidue X Y≠0 ∧
    charge X Y+potential X=K+potential (newResidue X Y) ∧
    label X Y≥3 ∧ label X Y≤5 ∧ charge X Y≤label X Y := by
  decide +kernel

def input (r : ℕ) (t : Fin 3) : ℕ := r+3*t.val
def other (r d : ℕ) (t : Fin 3) : ℕ := (input r t+9-d)%9

/-- For a fixed old difference modulo nine and fixed common unit
digit, all three lookahead children receive distinct labels.
The actual cost profile is {1,2,4} or {3,4,5}. -/
theorem profile : ∀ r : Fin 3, r.val≠0 → ∀ d : Fin 3,
    ∀ u v : Fin 3, u≠v →
      label (input r.val u) (other r.val (3*d.val) u) ≠
        label (input r.val v) (other r.val (3*d.val) v) := by
  decide +kernel

theorem exact_charge : ∀ r : Fin 3, r.val≠0 → ∀ d : Fin 3, ∀ u : Fin 3,
    let X := input r.val u
    let Y := other r.val (3*d.val) u
    charge X Y = if d.val=0 then
      (if label X Y=3 then 1 else if label X Y=4 then 2 else 4)
      else label X Y := by
  decide +kernel

/-- Actual lookup on a complete lookahead phase: equal new residues,
the two literal contacts, cleared balances and integer charge. -/
theorem actual_pair (x y : ℕ) (hx : x%3≠0) (he : x%3=y%3) :
    let r := x%9
    let s := y%9
    let ix := leftIndex r s
    let iy := rightIndex r s
    let K := clock r s
    let X := out K ix x
    let Y := out K iy y
    0<X ∧ 0<Y ∧ X%3=Y%3 ∧ X%3≠0 ∧
      shortcutStep^[K] X=x ∧ shortcutStep^[K] Y=y ∧
      3*X+2^(K-ix)=2^K*x ∧ 3*Y+2^(K-iy)=2^K*y ∧
      K+potential X=charge r s+potential x ∧
      charge r s≤label r s ∧ label r s≤5 ∧
      (x≠y → X≠Y) := by
  dsimp
  let r : Fin 9 := ⟨x%9,Nat.mod_lt _ (by decide)⟩
  let s : Fin 9 := ⟨y%9,Nat.mod_lt _ (by decide)⟩
  have hr : r.val%3≠0 := by dsimp [r];omega
  have he' : r.val%3=s.val%3 := by dsimp [r,s];omega
  obtain ⟨hi,hiK,hj,hjK,hK,hpx,hux,hbx,hpy,huy,hby,hy',hu',hc,hl,hl',hcl⟩ :=
    table_sound r s hr he'
  obtain ⟨hX,hXu,hTx,hBx,hXr⟩ :=
    lift_nine _ _ x r.val hi hiK rfl hpx hux hbx
  obtain ⟨hY,hYu,hTy,hBy,hYr⟩ :=
    lift_nine _ _ y s.val hj hjK rfl hpy huy hby
  have hs : out (clock r.val s.val) (leftIndex r.val s.val) x%3 =
      out (clock r.val s.val) (rightIndex r.val s.val) y%3 :=
    hXr.trans (hy'.symm.trans hYr.symm)
  refine ⟨hX,hY,hs,hXu,hTx,hTy,hBx,hBy,?_,hcl,hl',?_⟩
  · have hp : potential (out (clock r.val s.val) (leftIndex r.val s.val) x)=
        potential (newResidue r.val s.val) := by
      unfold potential newResidue
      rw [hXr,Nat.mod_mod]
    have hp' : potential x=potential r.val := by
      unfold potential
      dsimp [r]
      rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)]
    rw [hp,hp']
    exact hc.symm
  · intro hn eq
    apply hn
    rw [←hTx,eq,hTy]

#print axioms table_sound
#print axioms profile
#print axioms exact_charge
#print axioms actual_pair
end CollatzConjecture.WeightedCentreAmortizedDigitTableNow
