/- Dyadic transport budget and odd-landing state triple
   (part lean-ba02b55ff64b, triage classification n-0b16f3c3b0,
   source tcejvan19 n-7459cca457).

   Standalone, no imports.  For the shortcut Collatz step
   T x = x/2 (x even), (3x+1)/2 (x odd), and o_k(a) the number of
   odd terms among a, T a, ..., T^(k-1) a, the exact transport
   identity
     T^k (a + 2^N u) = T^k a + 3^(o_k a) * 2^(N-k) * u    (k <= N)
   holds, so parities agree before step N.  An odd landing state
   (b, R, w), representing b + 2^R w with b odd, whose next odd
   landing is v steps later with v < R, transports to
   (T^v b, R - v, 3w): the high part is multiplied by 3, not
   descended.  The budget condition is sharp: at v = R the high
   part w already decides the landing parity in both directions,
   and lifts a, a + 2^N have opposite parity at step N.

   Exact transport arithmetic only.  It proves no cross-scale
   control, no JointShell emptiness, no callback, and not Collatz;
   the JointShell exists_smallExitWeight link remains explicit. -/

namespace DyadicTransportBudget

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

/-- One shortcut step on a value plus an even transported term:
    the term halves, with an extra factor 3 exactly when the
    unshifted value is odd. -/
theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport: a high part `2^N * u` is carried
    through `k <= N` shortcut steps, multiplied by `3` once per
    odd term and halved once per step. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      -- transported term at step k is twice the step-(k+1) unit
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]

/-- Parities of a lift and its truncation agree before step `N`. -/
theorem parity_agree (i N a u : Nat) (hi : i < N) :
    iter i (a + 2 ^ N * u) % 2 = iter i a % 2 := by
  rw [transport i N a u (by omega)]
  have hpow : 2 ^ (N - i) = 2 * 2 ^ (N - i - 1) := by
    have e : N - i = (N - i - 1) + 1 := by omega
    rw [e]
    exact (Nat.pow_succ 2 (N - i - 1)).trans (Nat.mul_comm _ _)
  rw [hpow]
  have heven : 3 ^ oddCount i a * (2 * 2 ^ (N - i - 1)) * u
      = 2 * (3 ^ oddCount i a * 2 ^ (N - i - 1) * u) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [heven]
  omega

/-- Odd count of a lift agrees with its truncation up to step `N`. -/
theorem oddCount_agree (k N a u : Nat) (hk : k ≤ N) :
    oddCount k (a + 2 ^ N * u) = oddCount k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [oddCount_succ', oddCount_succ', ih (by omega),
        parity_agree k N a u hk]

/-- The odd-landing state triple transition.  State `(b, R, w)`
    represents `b + 2^R * w` with `b` odd.  If the next odd landing
    of `b` is `v` steps later (intermediate terms even) and the
    budget satisfies `v < R`, the transported state is
    `(T^v b, R - v, 3 * w)`: the high part is multiplied by `3`. -/
theorem odd_landing_transition (b R w v : Nat)
    (hb : b % 2 = 1) (hv0 : 0 < v) (hv : v < R)
    (hmid : ∀ i, 0 < i → i < v → iter i b % 2 = 0)
    (hland : iter v b % 2 = 1) :
    iter v (b + 2 ^ R * w) = iter v b + 2 ^ (R - v) * (3 * w)
      ∧ iter v (b + 2 ^ R * w) % 2 = 1
      ∧ 0 < R - v := by
  have hcount : oddCount v b = 1 := by
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have hzero : ∀ k x : Nat, (∀ i, i < k → iter i x % 2 = 0) →
        oddCount k x = 0 := by
      intro k
      induction k with
      | zero => intro x _; rfl
      | succ k ihk =>
          intro x hx
          have h0 : x % 2 = 0 := hx 0 (by omega)
          have hrest : oddCount k (T x) = 0 := by
            apply ihk
            intro i hi
            have := hx (i + 1) (by omega)
            exact this
          simp [oddCount, h0, hrest]
    have hrest : oddCount v' (T b) = 0 := by
      apply hzero
      intro i hi
      have := hmid (i + 1) (by omega) (by omega)
      exact this
    simp [oddCount, hb, hrest]
  have htrans := transport v R b w (by omega)
  rw [hcount] at htrans
  refine ⟨?_, ?_, by omega⟩
  · rw [htrans]
    simp [Nat.mul_left_comm, Nat.mul_comm]
  · rw [htrans]
    have hpow : 2 ^ (R - v) = 2 * 2 ^ (R - v - 1) := by
      have e : R - v = (R - v - 1) + 1 := by omega
      rw [e]
      exact (Nat.pow_succ 2 (R - v - 1)).trans (Nat.mul_comm _ _)
    rw [hpow]
    have heven : 3 ^ 1 * (2 * 2 ^ (R - v - 1)) * w
        = 2 * (3 ^ 1 * 2 ^ (R - v - 1) * w) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [heven]
    omega

/-- Sharpness at exhaustion, direction one: at `v = R` the high
    part already decides the landing parity.  With `b = 1`,
    `R = v = 1`, the landing is even for `w = 0` and odd for
    `w = 1`, although `b` alone lands even. -/
theorem exhaustion_w_decides_even_to_odd :
    iter 1 (1 + 2 ^ 1 * 0) % 2 = 0
      ∧ iter 1 (1 + 2 ^ 1 * 1) % 2 = 1 := by
  decide

/-- Sharpness at exhaustion, direction two: with `b = 3`,
    `R = v = 1`, the landing is odd for `w = 0` and even for
    `w = 1`, although `b` alone lands odd. -/
theorem exhaustion_w_decides_odd_to_even :
    iter 1 (3 + 2 ^ 1 * 0) % 2 = 1
      ∧ iter 1 (3 + 2 ^ 1 * 1) % 2 = 0 := by
  decide

/-- Sharp lifts: `a` and `a + 2^N` can have opposite parity at
    step `N`, in both directions, for every `N`. -/
theorem sharp_lifts_opposite_parity (N : Nat) :
    iter N 0 % 2 = 0 ∧ iter N (0 + 2 ^ N * 1) % 2 = 1
      ∧ iter N (2 ^ N) % 2 = 1
      ∧ iter N (2 ^ N + 2 ^ N * 1) % 2 = 0 := by
  have h0 : ∀ m, iter m 0 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [iter_succ', ihm]; rfl
  have hc0 : ∀ m, oddCount m 0 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [oddCount_succ', ihm, h0 m]; rfl
  have hstep : ∀ m, iter m (2 ^ (m + 1)) = 2 := by
    intro m
    have h := transport m (m + 1) 0 1 (by omega)
    rw [h0 m, hc0 m] at h
    have e1 : (0 : Nat) + 2 ^ (m + 1) * 1 = 2 ^ (m + 1) := by omega
    have e2 : m + 1 - m = 1 := by omega
    rw [e1, e2] at h
    omega
  have hpow : ∀ m, iter m (2 ^ m) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m _ =>
        rw [iter_succ', hstep m]
        rfl
  have hcount : ∀ m, oddCount m (2 ^ m) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m _ =>
        rw [oddCount_succ', hstep m]
        have hagree : oddCount m (2 ^ (m + 1)) = 0 := by
          have h := oddCount_agree m (m + 1) 0 1 (by omega)
          rw [hc0 m] at h
          have e : (0 : Nat) + 2 ^ (m + 1) * 1 = 2 ^ (m + 1) := by omega
          rw [e] at h
          exact h
        simp [hagree]
  have h2pow : iter N (2 ^ N + 2 ^ N * 1) = 2 := by
    have h := transport N N (2 ^ N) 1 (by omega)
    rw [hpow N, hcount N] at h
    rw [h]
    simp
  refine ⟨by rw [h0 N], ?_, by rw [hpow N], by rw [h2pow]⟩
  have e : (0 : Nat) + 2 ^ N * 1 = 2 ^ N := by omega
  rw [e, hpow N]

#print axioms transport
#print axioms parity_agree
#print axioms oddCount_agree
#print axioms odd_landing_transition
#print axioms sharp_lifts_opposite_parity

end DyadicTransportBudget
