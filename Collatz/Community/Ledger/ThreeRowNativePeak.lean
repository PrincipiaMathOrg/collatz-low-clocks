import Collatz.Ledger.MixedResiduesMore

/-!
A simultaneous obstruction to native paths of small height on rows 224, 303 and 314.
At every large scale N there is one label respecting all shortcut edges through
height 3^q - 2, with N < 2^(q+28), that separates a pair in each row and a
pair (2t-1,4t-1). The label records the size of the first sufficiently large
even input. No claim about separation without the height restriction is made.
-/

namespace CollatzConjecture.ThreeRowNativePeak
open Function
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def Stop (a n : ℕ) : Prop := n % 2 = 0 ∧ a ≤ n+1

private def Win (a b n : ℕ) : Prop :=
  ∃ j, Stop a (shortcutStep^[j] n) ∧ b ≤ shortcutStep^[j] n + 1 ∧
    ∀ i < j, ¬ Stop a (shortcutStep^[i] n)

private theorem pass {a b n : ℕ} (h : ¬ Stop a n) :
    Win a b n ↔ Win a b (shortcutStep n) := by
  constructor
  · rintro ⟨j, hit, big, first⟩
    cases j with
    | zero => exact (h hit).elim
    | succ j =>
      refine ⟨j, hit, big, ?_⟩
      intro i hi
      exact first (i+1) (by omega)
  · rintro ⟨j, hit, big, first⟩
    refine ⟨j+1, hit, big, ?_⟩
    intro i hi
    cases i with
    | zero => exact h
    | succ i => exact first i (by omega)

private theorem at_stop {a b n : ℕ} (h : Stop a n) : Win a b n ↔ b ≤ n+1 := by
  constructor
  · rintro ⟨j, _, big, first⟩
    cases j with
    | zero => exact big
    | succ j => exact (first 0 (by omega) h).elim
  · exact fun e => ⟨0,h,e,by intros; omega⟩

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3*n+1) / 2 := rfl

private theorem small_prefix {a b : ℕ} (j n : ℕ) (sm : 2^j*(n+1) < a) :
    Win a b n ↔ Win a b (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => exact Iff.rfl
  | succ j ih =>
    rw [pow_succ, Nat.mul_assoc] at sm
    have low : n+1 < a := by
      have h := Nat.le_mul_of_pos_left (2*(n+1)) (Nat.two_pow_pos j)
      omega
    have st : shortcutStep n + 1 ≤ 2*(n+1) := by
      rw [step_def]
      split <;> omega
    rw [iterate_succ_apply]
    exact (pass (a:=a) (n:=n) (by unfold Stop; omega)).trans
      (ih _ (lt_of_le_of_lt (Nat.mul_le_mul_left _ st) sm))

private theorem climb (a b l z : ℕ) (pos : 0 < z) :
    Win a b (2^l*z-1) ↔ Win a b (3^l*z-1) := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    have hp : 0 < 2^l*z := Nat.mul_pos (Nat.two_pow_pos l) pos
    rw [pow_succ, pow_succ, show 2^l*2*z=2*(2^l*z) by ring,
        Nat.mul_assoc (3^l) 3 z]
    have next : shortcutStep (2*(2^l*z)-1) = 2^l*(3*z)-1 := by
      rw [step_def, show 2^l*(3*z)=3*(2^l*z) by ring]
      split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
    refine (pass (by unfold Stop; omega)).trans ?_
    rw [next]
    exact ih _ (by omega)

private theorem at_power {a b n l m : ℕ} (sm : 2^40*(n+1) < a)
    (hit : shortcutStep^[40] n + 1 = 2^l*3^m) (high : a ≤ 3^(l+m)) :
    Win a b n ↔ b ≤ 3^(l+m) := by
  have odd : ∀ k : ℕ, 3^k % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have last : Stop a (3^(l+m)-1) := by
    have := odd (l+m)
    unfold Stop
    omega
  rw [small_prefix 40 n sm, show shortcutStep^[40] n=2^l*3^m-1 by omega,
    climb a b l _ (by positivity), ← pow_add, at_stop last,
    Nat.sub_add_cancel (by have := odd (l+m); omega)]

/-! Replay each of six affine prefixes at just one representative. -/

private theorem head40 (l f c m : ℕ)
    (data : c ≤ f*2^40 ∧ shortcutStep^[40] (f*2^40-c)+1=3^m ∧
       shortcutSlope 40 (f*2^40-c)*f=3^m) :
    shortcutStep^[40] (f*2^(l+40)-c)+1=2^l*3^m := by
  obtain ⟨small, ht, hs⟩ := data
  have shift : f*2^(l+40)-c = f*2^40-c + 2^40*(f*(2^l-1)) := by
    have sum : f*2^(l+40) = f*2^40 + 2^40*(f*(2^l-1)) := by
      calc
        _ = f*((2^l-1+1)*2^40) := by
          rw [Nat.sub_add_cancel (Nat.two_pow_pos l), pow_add]
        _ = _ := by ring
    rw [sum]
    omega
  rw [shift, shortcutIterate_add_pow, ← Nat.mul_assoc, hs, Nat.add_right_comm, ht,
      Nat.mul_sub, Nat.mul_one, Nat.mul_comm (3^m) (2^l)]
  have hh := Nat.le_mul_of_pos_left (3^m) (Nat.two_pow_pos l)
  omega

private theorem pair {a b x l c i j : ℕ} (xx : x = 2^(l+40))
    (bound : 2^40*(9*x+1) < a) (hc : c < x)
    (lo : shortcutStep^[40] (1*2^(l+40)-c)+1=2^l*3^i)
    (hi : shortcutStep^[40] (9*2^(l+40)-(9*c+1))+1=2^l*3^j)
    (cuts : a ≤ 3^(l+j) ∧ 3^(l+j) < b ∧ b ≤ 3^(l+i)) :
    Win a b (x-c) ∧ ¬ Win a b (9*(x-c)-1) := by
  rw [← xx, one_mul] at lo
  rw [← xx, show 9*x-(9*c+1)=9*(x-c)-1 by omega] at hi
  obtain ⟨u,v,w⟩ := cuts
  exact ⟨(at_power (by omega) lo (by omega)).mpr w,
    fun e => (not_le_of_gt v) ((at_power (by omega) hi u).mp e)⟩

private theorem scale (N : ℕ) (h : 2^183 ≤ N) :
    ∃ k : ℕ, 2^(6*k+183) ≤ N ∧ N < 2^(6*k+189) := by
  have ex : ∃ k : ℕ, N < 2^(6*k+189) := by
    exact ⟨N, lt_of_le_of_lt (by omega : N ≤ 6*N+189) (Nat.lt_two_pow_self)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases he : Nat.find ex with
  | zero => exact h
  | succ k =>
    have hh : ¬ N < 2^(6*k+189) := Nat.find_min ex (m:=k) (by omega)
    rw [show 6*(k+1)+183=6*k+189 by omega]
    omega

private theorem power_address (i : ℕ) : 2^(6*i+181) % 288 = 128 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [show 6*(i+1)+181 = (6*i+181)+6 by omega, pow_add]
    omega

private theorem down_to_D {a b u : ℕ}
    (small : 2^40*(36*u+1)<a) (row : u%9 = 1)
    (link : Win a b u ∧ ¬ Win a b (9*u-1)) :
    ∃ t, t%4=3 ∧ t ≤ 4*u ∧ Win a b (2*t-1) ∧ ¬ Win a b (4*t-1) := by
  let j := u/9
  let t := 32*j+3
  have uj : u=1+9*j := by unfold j; omega
  have lo : shortcutStep^[6] (2*t-1) = u := by
    rw [show 2*t-1 = 5+2^6*j by unfold t; omega, shortcutIterate_add_pow,
        show shortcutStep^[6] 5 = 1 by decide +kernel,
        show shortcutSlope 6 5 = 9 by decide +kernel]
    exact uj.symm
  have hi : shortcutStep^[7] (4*t-1) = 9*u-1 := by
    rw [show 4*t-1 = 11+2^7*j by unfold t; omega, shortcutIterate_add_pow,
        show shortcutStep^[7] 11 = 8 by decide +kernel,
        show shortcutSlope 7 11 = 81 by decide +kernel]
    omega
  have bound : t ≤ 4*u := by unfold t; omega
  refine ⟨t, by unfold t; omega, bound, ?_, ?_⟩
  · rw [small_prefix 6 _ (by omega), lo]
    exact link.1
  · rw [small_prefix 7 _ (by omega), hi]
    exact link.2

/-- A binary label invariant on every edge with starting value at most H.
This is slightly stronger than asking it only on edges internal to [1,H]. -/
def Local (P : ℕ → Prop) (H : ℕ) : Prop := ∀ n ≤ H, P n ↔ P (shortcutStep n)

/-- A witnessed failure on a single arithmetic progression. -/
def Failure (P : ℕ → Prop) (N r m : ℕ) : Prop :=
  ∃ u, u ≤ N ∧ u%m=r ∧ P u ∧ ¬ P (9*u-1)

/-- At every sufficiently large scale, one label separates pairs on all three
rows and on the adjacent tower comparison. The inequalities in q give a
necessary height of order at least N^(log₂ 3) using only native edges. -/
theorem simultaneous (N : ℕ) (hn : 2^183 ≤ N) :
    ∃ (q : ℕ) (P : ℕ → Prop), N < 2^(q+28) ∧ 9*N ≤ 3^q-2 ∧ Local P (3^q-2) ∧
      Failure P N 244 288 ∧ Failure P N 91 144 ∧ Failure P N 82 288 ∧
      (∃ t ≤ N, t%4=3 ∧ P (2*t-1) ∧ ¬ P (4*t-1)) := by
  obtain ⟨k, lower, higher⟩ := scale N hn
  let q := 6*k+161
  let x := 2^(6*k+181)
  have xp : 2^181 ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
  have xN : 4*x ≤ N := by
    rw [show 6*k+183=6*k+181+2 by omega, pow_add] at lower
    unfold x
    omega
  have address : x % 288 = 128 := power_address k
  have room : 2^40*(36*N+1)<3^q := by
    have cmp : 2^(6*k) ≤ 3^(6*k) := Nat.pow_le_pow_left (by decide) _
    rw [pow_add] at higher
    unfold q
    rw [pow_add]
    omega
  let P := Win (3^q) (3^(q+7))
  have safe : Local P (3^q-2) := by
    intro n le
    exact pass (by unfold Stop; omega)
  have a224 : P (x-172) ∧ ¬ P (9*(x-172)-1) := by
    refine pair (l:=6*k+141) (i:=32) (j:=25) rfl (by omega) (by omega)
      (head40 _ 1 172 32 (by decide +kernel)) (head40 _ 9 (9*172+1) 25 (by decide +kernel)) ?_
    change 3^(6*k+161) ≤ 3^(6*k+166) ∧ 3^(6*k+166) < 3^(6*k+168) ∧ 3^(6*k+168) ≤ 3^(6*k+173)
    exact ⟨Nat.pow_le_pow_right (by decide) (by omega), Nat.pow_lt_pow_right (by decide) (by omega),
      Nat.pow_le_pow_right (by decide) (by omega)⟩
  have a303 : P (x-325) ∧ ¬ P (9*(x-325)-1) := by
    refine pair (l:=6*k+141) (i:=27) (j:=20) rfl (by omega) (by omega)
      (head40 _ 1 325 27 (by decide +kernel)) (head40 _ 9 (9*325+1) 20 (by decide +kernel)) ?_
    exact ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (by omega), le_rfl⟩
  have a314 : P (4*x-142) ∧ ¬ P (9*(4*x-142)-1) := by
    have x4 : 4*x=2^(6*k+143+40) := by
      rw [show 6*k+143+40=6*k+181+2 by omega, pow_add]
      unfold x
      omega
    refine pair (i:=30) (j:=23) x4 (by omega) (by omega)
      (head40 _ 1 142 30 (by decide +kernel)) (head40 _ 9 (9*142+1) 23 (by decide +kernel)) ?_
    exact ⟨Nat.pow_le_pow_right (by decide) (by omega), Nat.pow_lt_pow_right (by decide) (by omega),
      Nat.pow_le_pow_right (by decide) (by omega)⟩
  obtain ⟨t,tt,tu,th⟩ := down_to_D (by omega) (by omega) a224
  exact ⟨q,P,higher,by omega,safe,⟨x-172,by omega,by omega,a224⟩,
    ⟨x-325,by omega,by omega,a303⟩,⟨4*x-142,by omega,by omega,a314⟩,⟨t,by omega,tt,th⟩⟩

/-- Undirected paths with both vertices of every native edge in [1,H]. -/
def Path (H : ℕ) := Relation.ReflTransGen fun u v : ℕ =>
  0 < u ∧ u ≤ H ∧ 0 < v ∧ v ≤ H ∧ (shortcutStep u = v ∨ shortcutStep v = u)

theorem path_preserves {H u v : ℕ} {P : ℕ → Prop}
    (inv : Local P H) (p : Path H u v) : P u ↔ P v := by
  induction p with
  | refl => exact Iff.rfl
  | @tail x y _ edge ih =>
    obtain ⟨_,xs,_,ys,eq|eq⟩ := edge
    · exact ih.trans (eq ▸ inv x xs : P x ↔ P y)
    · have h := inv y ys
      rw [eq] at h
      exact ih.trans h.symm

def Missing (N H r m : ℕ) : Prop := ∃ u ≤ N, u%m=r ∧ ¬ Path H u (9*u-1)

private theorem missing_of_failure {P : ℕ → Prop} {N H r m : ℕ}
    (inv : Local P H) (e : Failure P N r m) : Missing N H r m := by
  obtain ⟨u,small,row,lo,hi⟩ := e
  exact ⟨u,small,row,fun p => hi ((path_preserves inv p).mp lo)⟩

/-- No upper bound on the length of the attempted paths is imposed. -/
theorem native_peak (N : ℕ) (hn : 2^183 ≤ N) :
    ∃ q : ℕ, N < 2^(q+28) ∧ 9*N ≤ 3^q-2 ∧
      Missing N (3^q-2) 244 288 ∧ Missing N (3^q-2) 91 144 ∧
      Missing N (3^q-2) 82 288 ∧
      ∃ t ≤ N, t%4=3 ∧ ¬ Path (3^q-2) (2*t-1) (4*t-1) := by
  obtain ⟨q,P,lo,hi,p,a,b,c,t,tn,row,left,right⟩ := simultaneous N hn
  exact ⟨q,lo,hi,missing_of_failure p a,missing_of_failure p b,missing_of_failure p c,
    t,tn,row,fun w => right ((path_preserves p w).mp left)⟩

#print axioms simultaneous
#print axioms native_peak
end CollatzConjecture.ThreeRowNativePeak
