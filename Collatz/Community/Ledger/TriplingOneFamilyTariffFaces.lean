import Collatz.Community.Ledger.TriplingTowerForkRoute

/-! Direct physical comparisons at the two largest original one-family tariffs. -/
namespace CollatzConjecture.TriplingOneFamilyTariffFaces
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 5000

def Gate (P : ℕ → Prop) (B : ℕ) := P B ↔ P (9*B-1)
def SmallSegment (P : ℕ → Prop) (B : ℕ) :=
  ∀ x, 0<x → 196609*x<B → (P x ↔ P 1)

private theorem native {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (x y : Form) (w : String) (ok : follow (fun _ => false) x (digits w)=some y) :
    P (value x u) ↔ P (value y u) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits w) x y ok

private theorem square {a b c d : Prop} (l : a ↔ c) (r : b ↔ d) :
    (a ↔ b) ↔ (c ↔ d) :=
  ⟨fun h => l.symm.trans (h.trans r),fun h => l.trans (h.trans r.symm)⟩

/-- The same two ordinary towers occur on both physical source rows. -/
theorem common_towers {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (m u : ℕ) (hu : 0<u)
    (meet : P (3*(3^(m+1)*u)-1) ↔ P (3^(m+1)*u-1)) :
    P (9*(2^m*u)-1) ↔ P (3*(2^m*u)-1) := by
  have l := iter_label hp (adaptive_odd_shift m (9*u) (by omega))
  have r := iter_label hp (adaptive_odd_shift m (3*u) (by omega))
  rw [show 2^m*(9*u)=9*(2^m*u) by ring,
      show 3^m*(9*u)=3*(3^(m+1)*u) by ring] at l
  rw [show 2^m*(3*u)=3*(2^m*u) by ring,
      show 3^m*(3*u)=3^(m+1)*u by ring] at r
  exact l.trans (meet.trans r.symm)

private theorem quarter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {y : ℕ} (phase : y%4=3) : P (3*y-1) ↔ P (y-1) := by
  let k:=y/4
  have left := native hp k (8,12) (2,3) "HH" (by decide +kernel)
  have right := native hp k (2,4) (2,3) "HO" (by decide +kernel)
  rw [show 3*y-1=8+12*k by dsimp [k]; omega,
      show y-1=2+4*k by dsimp [k]; omega]
  exact left.trans right.symm

def parent12068 (t : ℕ) := 22412235390346+21134460321792*t
def head12068 (t : ℕ) := 136947890+129140163*t

theorem faces12068 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Gate P (parent12068 t) ↔ (P (head12068 t) ↔ P (3*head12068 t-2)) := by
  have left : P (parent12068 t) ↔ P (head12068 t) :=
    native hp t (22412235390346,21134460321792) (136947890,129140163) "HOHHHOHHHOHHHHHOHHHOHHHHOOHHHO" (by decide +kernel)
  have right : P (9*parent12068 t-1) ↔ P (3*head12068 t-2) := by
    rw [show 9*parent12068 t-1=201710118513113+190210142896128*t by unfold parent12068; omega,
        show 3*head12068 t-2=410843668+387420489*t by unfold head12068; omega]
    exact native hp t (201710118513113,190210142896128) (410843668,387420489) "OHOOHHHHHOHHHHOHHOHHHHHHHHHHOH" (by decide +kernel)
  exact square left right

/-- A physical comparison, valid at every outer height satisfying the displayed source phase. -/
theorem direct12068 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t m u : ℕ)
    (hu : 0<u) (shape : head12068 t+2=2^(m+3)*u)
    (meeting : P (3*(3^(m+1)*u)-1) ↔ P (3^(m+1)*u-1)) : Gate P (parent12068 t) := by
  let x := 2^m*u
  have positive : 0<x := Nat.mul_pos (pow_pos (by decide) _) hu
  let k:=x-1
  have hx : head12068 t+2=8*x := by rw [shape]; dsimp [x]; ring
  have lk : head12068 t=6+8*k := by dsimp [k]; omega
  have rk : 3*head12068 t-2=16+24*k := by dsimp [k]; omega
  have ul : 9*x-1=8+9*k := by dsimp [k]; omega
  have ur : 3*x-1=2+3*k := by dsimp [k]; omega
  have l : P (head12068 t) ↔ P (9*x-1) := by
    rw [lk,ul]
    exact native hp k (6,8) (8,9) "HOO" (by decide +kernel)
  have r : P (3*head12068 t-2) ↔ P (3*x-1) := by
    rw [rk,ur]
    exact native hp k (16,24) (2,3) "HHH" (by decide +kernel)
  exact (faces12068 hp t).mpr (l.trans ((common_towers hp m u hu meeting).trans r.symm))

theorem direct12068_mod4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t m u : ℕ)
    (hu : 0<u) (shape : head12068 t+2=2^(m+3)*u)
    (phase : (3^(m+1)*u)%4=3) : Gate P (parent12068 t) :=
  direct12068 hp t m u hu shape (quarter hp phase)

def parent12176 (t : ℕ) := 326743752981898+253613523861504*t
def head12176 (t : ℕ) := 13476627791+10460353203*t

theorem faces12176 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Gate P (parent12176 t) ↔ (P (head12176 t) ↔ P (3*head12176 t-7)) := by
  have left : P (parent12176 t) ↔ P (head12176 t) :=
    native hp t (326743752981898,253613523861504) (13476627791,10460353203) "HOHHHOHHHOHHHHHOHHHOHHHHOOOOOHHO" (by decide +kernel)
  have right : P (9*parent12176 t-1) ↔ P (3*head12176 t-7) := by
    rw [show 9*parent12176 t-1=2940693776837081+2282521714753536*t by unfold parent12176; omega,
        show 3*head12176 t-7=40429883366+31381059609*t by unfold head12176; omega]
    exact native hp t (2940693776837081,2282521714753536) (40429883366,31381059609) "OHOOHHHHHOHHHHOHHOHHHHHHHHOHOHOO" (by decide +kernel)
  exact square left right

/-- A physical comparison, valid at every outer height satisfying the displayed source phase. -/
theorem direct12176 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t m u : ℕ)
    (hu : 0<u) (shape : head12176 t+3=2^(m+4)*u)
    (meeting : P (3*(3^(m+1)*u)-1) ↔ P (3^(m+1)*u-1)) : Gate P (parent12176 t) := by
  let x := 2^m*u
  have positive : 0<x := Nat.mul_pos (pow_pos (by decide) _) hu
  let k:=x-1
  have hx : head12176 t+3=16*x := by rw [shape]; dsimp [x]; ring
  have lk : head12176 t=13+16*k := by dsimp [k]; omega
  have rk : 3*head12176 t-7=32+48*k := by dsimp [k]; omega
  have ul : 9*x-1=8+9*k := by dsimp [k]; omega
  have ur : 3*x-1=2+3*k := by dsimp [k]; omega
  have l : P (head12176 t) ↔ P (9*x-1) := by
    rw [lk,ul]
    exact native hp k (13,16) (8,9) "OHHO" (by decide +kernel)
  have r : P (3*head12176 t-7) ↔ P (3*x-1) := by
    rw [rk,ur]
    exact native hp k (32,48) (2,3) "HHHH" (by decide +kernel)
  exact (faces12176 hp t).mpr (l.trans ((common_towers hp m u hu meeting).trans r.symm))

theorem direct12176_mod4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t m u : ℕ)
    (hu : 0<u) (shape : head12176 t+3=2^(m+4)*u)
    (phase : (3^(m+1)*u)%4=3) : Gate P (parent12176 t) :=
  direct12176 hp t m u hu shape (quarter hp phase)

/-- Only the source-aware paid segment is a hypothesis; both physical arms are ordinary. -/
theorem paid12068 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (small : SmallSegment P (22412235390346+84537841287168*t)) : Gate P (22412235390346+84537841287168*t) := by
  have left : P (22412235390346+84537841287168*t) ↔ P (91298593+344373768*t) :=
    native hp t (22412235390346,84537841287168) (91298593,344373768) "HOHHHOHHHOHHHHHOHHHOHHHHOOHHH" (by decide +kernel)
  have right : P (9*(22412235390346+84537841287168*t)-1) ↔ P (102710917+387420489*t) := by
    rw [show 9*(22412235390346+84537841287168*t)-1=201710118513113+760840571584512*t by omega]
    exact native hp t (201710118513113,760840571584512) (102710917,387420489) "OHOOHHHHHOHHHHOHHOHHHHHHHHHHOHHH" (by decide +kernel)
  have y := small (91298593+344373768*t) (by omega) (by omega)
  have z := small (102710917+387420489*t) (by omega) (by omega)
  exact left.trans (y.trans (z.symm.trans right.symm))

/-- Only the source-aware paid segment is a hypothesis; both physical arms are ordinary. -/
theorem paid12176 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (small : SmallSegment P (2862878991596938+8115632763568128*t)) : Gate P (2862878991596938+8115632763568128*t) := by
  have left : P (2862878991596938+8115632763568128*t) ↔ P (12286143743+34828517376*t) :=
    native hp t (2862878991596938,8115632763568128) (12286143743,34828517376) "HOHHHOHHHOHHHHHOHHHOHHHHIII" (by decide +kernel)
  have right : P (9*(2862878991596938+8115632763568128*t)-1) ↔ P (11070014983+31381059609*t) := by
    rw [show 9*(2862878991596938+8115632763568128*t)-1=25765910924372441+73040694872113152*t by omega]
    exact native hp t (25765910924372441,73040694872113152) (11070014983,31381059609) "OHOOHHHHHOHHHHOHHOHHHHHHHHOHOHOOHHHHH" (by decide +kernel)
  have y := small (12286143743+34828517376*t) (by omega) (by omega)
  have z := small (11070014983+31381059609*t) (by omega) (by omega)
  exact left.trans (y.trans (z.symm.trans right.symm))
#print axioms common_towers
#print axioms faces12068
#print axioms direct12068
#print axioms direct12068_mod4
#print axioms faces12176
#print axioms direct12176
#print axioms direct12176_mod4
#print axioms paid12068
#print axioms paid12176
end CollatzConjecture.TriplingOneFamilyTariffFaces
