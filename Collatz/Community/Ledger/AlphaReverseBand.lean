import Mathlib

/-! A finite reverse certificate for even first-below chains.
Exact division and the four cleared edge shapes are explicit hypotheses.
No upper bound is imposed on any intermediate vertex or on q. -/

namespace CollatzConjecture.AlphaReverseBand

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def Edge (x y : ℕ) : Prop :=
  x % 2 = 0 ∧ ∃ q : ℕ,
    y*3^q = (2*x-1)*2^q ∨ y*3^q = (4*x-2)*2^q ∨
    y*3^q = (8*x-7)*2^q ∨ y*3^q = (16*x-10)*2^q

/-- A nonempty path from v whose nonterminal vertices are at least v. -/
inductive Path (v : ℕ) : ℕ → Prop
  | first {y} : Edge v y → Path v y
  | step {x y} : Path v x → v ≤ x → Edge x y → Path v y

/-- Replace each factor 2 by 3. Zero signals insufficient fuel. -/
def recover : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, y => if y%2 = 0 then recover n (3*(y/2)) else y

theorem recover_eq {n y a q : ℕ} (ha : a%2=1) (he : y*3^q = a*2^q)
    (ok : recover n y ≠ 0) : recover n y = a := by
  induction n generalizing y q with
  | zero => exact (ok rfl).elim
  | succ n ih =>
    cases q with
    | zero =>
      simp only [pow_zero, mul_one] at he
      simp [he, recover, ha]
    | succ q =>
      have h3 (i : ℕ) : 3^i%2=1 := by
        induction i with
        | zero => rfl
        | succ i hi => rw [pow_succ, Nat.mul_mod, hi]
      have hy : y%2=0 := by
        have h := congrArg (fun t : ℕ => t%2) he
        change y*3^(q+1)%2 = a*2^(q+1)%2 at h
        rw [Nat.mul_mod y, h3, pow_succ 2, ← mul_assoc, Nat.mul_mod _ 2 2] at h
        omega
      rw [recover, ite_eq_left hy] at ok ⊢
      apply ih (q:=q) _ ok
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc
        _ = (2*(y/2))*3^(q+1) := by rw [pow_succ]; ring
        _ = y*3^(q+1) := by rw [show 2*(y/2)=y by omega]
        _ = 2*(a*2^q) := by rw [he, pow_succ]; ring

theorem recover_forms {x y n : ℕ} (hx : 0 < x) (e : Edge x y)
    (ok : recover n y ≠ 0) :
    recover n y + 1 = 2*x ∨ recover n y + 3 = 6*x ∨
    recover n y + 7 = 8*x ∨ recover n y + 15 = 24*x := by
  obtain ⟨ev,q,h|h|h|h⟩ := e
  · have := recover_eq (by omega) h ok
    omega
  · have h' : y*3^(q+1) = (6*x-3)*2^(q+1) := by
      rw [pow_succ, pow_succ, ← mul_assoc, h,
        show 4*x-2=2*(2*x-1) by omega, show 6*x-3=3*(2*x-1) by omega]
      ring
    have := recover_eq (by omega) h' ok
    omega
  · have := recover_eq (by omega) h ok
    omega
  · have h' : y*3^(q+1) = (24*x-15)*2^(q+1) := by
      rw [pow_succ, pow_succ, ← mul_assoc, h,
        show 16*x-10=2*(8*x-5) by omega, show 24*x-15=3*(8*x-5) by omega]
      ring
    have := recover_eq (by omega) h' ok
    omega

def test (v : ℕ) (f : ℕ → Bool) (t a : ℕ) : Bool :=
  decide (t % (2*a) ≠ 0) || decide (t/a < v) || (decide (v < t/a) && f (t/a))

def closed (v : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, y =>
    let t := recover 32 y
    let g := test v (closed v n)
    decide (t ≠ 0) && g (t+1) 2 && g (t+3) 6 && g (t+7) 8 && g (t+15) 24

private theorem test_ok {v x t a : ℕ} {f : ℕ → Bool} (pa : 0<a) (hx : x%2=0)
    (lo : v≤x) (eq : t=a*x) (pass : test v f t a = true) : v<x ∧ f x = true := by
  have div : t/a=x := by rw [eq, Nat.mul_div_cancel_left _ pa]
  have m : t%(2*a)=0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨x/2, ?_⟩
    calc
      t = a*(2*(x/2)) := by rw [show 2*(x/2)=x by omega, eq]
      _ = _ := by ring
  simpa [test, div, m, Nat.not_lt.mpr lo] using pass

theorem step_back {v n x y : ℕ} (pv : 0<v) (lo : v≤x)
    (e : Edge x y) (pass : closed v (n+1) y = true) :
    v<x ∧ closed v n x = true := by
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨ok,a⟩,b⟩,c⟩,d⟩ := pass
  rcases recover_forms (lt_of_lt_of_le pv lo) e ok with h|h|h|h
  · exact test_ok (by decide) e.1 lo h a
  · exact test_ok (by decide) e.1 lo h b
  · exact test_ok (by decide) e.1 lo h c
  · exact test_ok (by decide) e.1 lo h d

theorem excludes {v y n : ℕ} (pv : 0<v) (pass : closed v n y = true) : ¬ Path v y := by
  intro path
  induction path generalizing n with
  | first e =>
    cases n with
    | zero => cases pass
    | succ n => exact (lt_irrefl v) (step_back pv le_rfl e pass).1
  | step _ lo e ih =>
    cases n with
    | zero => cases pass
    | succ n => exact ih (step_back pv lo e pass).2

def start (k : ℕ) := 328+1152*k
def band (k : ℕ) := (List.range 26).all fun j =>
  closed (start k) 20 (start k - 2*(j+1))

theorem certificate : (List.range 46).all band = true := by decide +kernel

/-- No first strict descent can drop by 52 or less at any finite depth. -/
theorem drop_ge_54 {k y : ℕ} (hk : k≤45) (evenY : y%2=0)
    (lt : y<start k) (path : Path (start k) y) : y+54 ≤ start k := by
  by_contra! small
  have b : band k = true :=
    List.all_eq_true.mp certificate k (List.mem_range.mpr (by omega))
  let j := (start k-y)/2-1
  have ev : start k%2=0 := by unfold start; omega
  have hj : j<26 := by unfold j; omega
  have chk := List.all_eq_true.mp b j (List.mem_range.mpr hj)
  have ey : start k-2*(j+1)=y := by unfold j; omega
  change closed (start k) 20 (start k-2*(j+1)) = true at chk
  rw [ey] at chk
  exact excludes (by unfold start; omega) chk path

end CollatzConjecture.AlphaReverseBand
