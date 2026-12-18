import Collatz.Community.Ledger.OneFamilySparse12206OddPaths
namespace CollatzConjecture.OneFamilySparse12206OppositeSigns
open OneFamilySparse12206OddPaths TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd

structure Entry where
  residue : ℕ
  depth : ℕ
  lower : ℕ
  upper : ℕ
deriving DecidableEq

def words : List Entry := [
  ⟨256,11,11,11⟩,
  ⟨2816,12,12,12⟩,
  ⟨64,10,10,10⟩,
  ⟨320,11,11,11⟩,
  ⟨3904,12,12,12⟩,
  ⟨192,9,9,9⟩,
  ⟨1120,12,12,12⟩,
  ⟨1040,11,11,11⟩,
  ⟨1552,12,12,12⟩,
  ⟨2800,12,12,12⟩,
  ⟨2536,12,12,12⟩,
  ⟨260,12,12,12⟩,
  ⟨36,6,6,6⟩,
  ⟨148,8,8,8⟩,
  ⟨596,10,10,10⟩,
  ⟨2388,12,12,12⟩,
  ⟨852,11,11,11⟩,
  ⟨212,9,9,9⟩,
  ⟨52,7,7,7⟩,
  ⟨332,11,11,11⟩,
  ⟨844,12,12,12⟩,
  ⟨3356,12,12,12⟩,
  ⟨1180,11,11,11⟩,
  ⟨668,12,12,12⟩,
  ⟨924,10,10,10⟩,
  ⟨316,9,9,9⟩,
  ⟨188,12,12,12⟩,
  ⟨1724,11,11,11⟩,
  ⟨956,10,10,10⟩,
  ⟨124,8,8,8⟩,
  ⟨3362,12,12,12⟩,
  ⟨2253,12,12,12⟩,
  ⟨717,11,11,11⟩,
  ⟨93,11,11,11⟩,
  ⟨1629,12,12,12⟩,
  ⟨861,10,10,10⟩,
  ⟨221,12,12,12⟩,
  ⟨2109,12,12,12⟩,
  ⟨1283,12,12,12⟩,
  ⟨291,9,9,9⟩,
  ⟨2211,12,12,12⟩,
  ⟨1699,11,11,11⟩,
  ⟨931,10,10,10⟩,
  ⟨483,12,12,12⟩,
  ⟨995,11,11,11⟩,
  ⟨19,7,7,7⟩,
  ⟨307,9,9,9⟩,
  ⟨179,10,10,10⟩,
  ⟨1459,11,11,11⟩,
  ⟨2995,12,12,12⟩,
  ⟨243,8,8,8⟩,
  ⟨1755,12,12,12⟩,
  ⟨3963,12,12,12⟩,
  ⟨1275,12,12,12⟩,
  ⟨1787,11,11,11⟩,
  ⟨507,10,10,10⟩,
  ⟨1991,12,12,12⟩,
  ⟨1191,12,12,12⟩,
  ⟨1703,11,11,11⟩,
  ⟨615,10,10,10⟩,
  ⟨359,11,11,11⟩,
  ⟨2919,12,12,12⟩,
  ⟨487,9,9,9⟩,
  ⟨2135,12,12,12⟩,
  ⟨599,11,11,11⟩,
  ⟨2551,12,12,12⟩,
  ⟨2079,12,12,12⟩,
  ⟨1183,12,12,12⟩,
  ⟨671,11,11,11⟩,
  ⟨927,10,10,10⟩]

theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h x : ℕ, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (label_iterate inv h _)

private def data (x h step : ℕ) := (shortcutStep^[h] x,shortcutSlope h x*(step/2^h))
private def valid (w : Entry) := decide (2^w.lower ∣ 3*2^w.depth ∧ 2^w.upper ∣ 27*2^w.depth ∧
  data (2+3*w.residue) w.lower (3*2^w.depth) = data (20+27*w.residue) w.upper (27*2^w.depth))
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem checked : words.all valid = true := by decide +kernel

def licensed (k : ℕ) : Prop := ∃ w ∈ words, ∃ j, k=w.residue+2^w.depth*j
private theorem affine (x h step j : ℕ) (stride : 2^h ∣ step) :
    shortcutStep^[h] (x+step*j) = (data x h step).1+(data x h step).2*j := by
  obtain ⟨r,rfl⟩ := stride
  unfold data
  rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) (ok : licensed k) :
    P (2+3*k) ↔ P (20+27*k) := by
  obtain ⟨w,mem,j,rfl⟩ := ok
  have pv := List.all_eq_true.mp checked w mem
  obtain ⟨lo,hi,same⟩ := of_decide_eq_true pv
  have l := affine (2+3*w.residue) w.lower (3*2^w.depth) j lo
  have u := affine (20+27*w.residue) w.upper (27*2^w.depth) j hi
  rw [same] at l
  rw [show 2+3*(w.residue+2^w.depth*j)=(2+3*w.residue)+(3*2^w.depth)*j by ring,
      show 20+27*(w.residue+2^w.depth*j)=(20+27*w.residue)+(27*2^w.depth)*j by ring]
  have a := label_iterate inv w.lower ((2+3*w.residue)+(3*2^w.depth)*j)
  have b := label_iterate inv w.upper ((20+27*w.residue)+(27*2^w.depth)*j)
  rw [l] at a
  rw [u] at b
  exact a.trans b.symm

/-- A finite return proof on the reduced two labels. No call to a second wallet occurs. -/
inductive Route : ℕ → Prop where
  | accepted {x a m : ℕ} (pos : 0 < m) (shell : x + 1 = 2^(a+4)*m)
      (phase : (3^(a+2)*m)%4=1) : Route x
  | word {x a m k : ℕ} (pos : 0 < m) (shell : x + 1 = 2^(a+4)*m)
      (phase : 3^(a+2)*m=3+4*k) (ok : licensed k) : Route x
  | again {x a m j : ℕ} (pos : 0 < m) (shell : x + 1 = 2^(a+4)*m)
      (phase : 3^(a+2)*m=3+8*j) (further : Route (1+3*j)) : Route x

theorem route_divides {x : ℕ} (route : Route x) : 16 ∣ x+1 := by
  have common {z a m : ℕ} (shell : z+1=2^(a+4)*m) : 16 ∣ z+1 := by
    refine ⟨2^a*m,?_⟩;rw [shell,pow_add];ring
  cases route with
  | accepted _ shell _ => exact common shell
  | word _ shell _ _ => exact common shell
  | again _ shell _ _ => exact common shell

private theorem ev (n : ℕ) : shortcutStep (2*n)=n := by
  have h : Even (2*n) := ⟨n,by omega⟩
  simp [shortcutStep,h]
private theorem od (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  have h : ¬Even (2*n+1) := by rintro ⟨j,eqn⟩;omega
  simp [shortcutStep,h];omega

private theorem split_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (3*(3+4*k)-1) ↔ P (2+3*k)) ∧ (P (9*(3+4*k)-1) ↔ P (20+27*k)) := by
  have l := label_iterate inv 2 (3*(3+4*k)-1)
  have u := label_iterate inv 2 (9*(3+4*k)-1)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at l u
  rw [show 3*(3+4*k)-1=2*(2*(2+3*k)) by omega,ev,ev] at l
  rw [show 9*(3+4*k)-1=2*(2*(6+9*k)+1) by omega,ev,od,
    show 3*(6+9*k)+2=20+27*k by omega] at u
  rw [show 2*(2*(2+3*k))=3*(3+4*k)-1 by omega] at l
  rw [show 2*(2*(6+9*k)+1)=9*(3+4*k)-1 by omega] at u
  exact ⟨l,u⟩

theorem route_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {x : ℕ}
    (route : Route x) : P (9*x+1) ↔ P x := by
  induction route with
  | @accepted x a m pos shell phase =>
    obtain ⟨l,u⟩ := normalized_ports inv x a m pos shell
    let y := 3^(a+2)*m
    change y%4=1 at phase
    obtain ⟨k,hk⟩ : ∃ k,3*y=4*k+3 := ⟨(3*y)/4,by omega⟩
    have l2 := label_iterate inv 2 (3*y-1)
    have u2 := label_iterate inv 2 (9*y-1)
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at l2 u2
    rw [show 3*y-1=2*(2*k+1) by omega,ev,od] at l2
    rw [show 9*y-1=2*(2*(3*k+2)) by omega,ev,ev] at u2
    rw [show 2*(2*k+1)=3*y-1 by omega] at l2
    rw [show 2*(2*(3*k+2))=9*y-1 by omega] at u2
    exact l.trans (l2.trans (u2.symm.trans u.symm))
  | @word x a m k pos shell phase ok =>
    obtain ⟨l,u⟩ := normalized_ports inv x a m pos shell
    rw [phase] at l u
    obtain ⟨p,q⟩ := split_labels inv k
    exact l.trans (p.trans ((labels inv k ok).trans (q.symm.trans u.symm)))
  | @again x a m j pos shell phase further ih =>
    obtain ⟨l,u⟩ := normalized_ports inv x a m pos shell
    rw [phase,show 3+8*j=3+4*(2*j) by omega] at l u
    obtain ⟨p,q⟩ := split_labels inv (2*j)
    have lp := inv (2*(1+3*j));rw [ev] at lp
    have up := inv (2*(9*(1+3*j)+1));rw [ev] at up
    rw [show 2+3*(2*j)=2*(1+3*j) by omega] at p
    rw [show 20+27*(2*j)=2*(9*(1+3*j)+1) by omega] at q
    exact l.trans (p.trans (lp.trans (ih.symm.trans (up.symm.trans (q.symm.trans u.symm)))))

#print axioms route_sound
#print axioms checked
#print axioms labels
end CollatzConjecture.OneFamilySparse12206OppositeSigns
