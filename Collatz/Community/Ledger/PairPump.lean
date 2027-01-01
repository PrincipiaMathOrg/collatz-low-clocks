import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314CommonRank

/-! # Pair pump: one loop word and one exit word merge a residue class at every lap count

Pair state `(k, c)`: the second arm is `y = 3^k·x + c` (`c ∈ ℤ`), the pair-walk state of
n-d7081c731c / n-9aa25f8099 / n-87a4841548.

* `move`: a parity word of length `q` at residue `r mod 2^q` carries state `(k,c)` to `(k',c')`.
  It is certified by the two base iterates and the two `shortcutSlope`s at one base point.
* `merge`: an exit word of length `t` at residue `e mod 2^t` makes the two arms equal.
  It has the same kind of certificate.
* `pump`: for any relation `R` preserved by a loop and merged by an exit, `n` laps followed by
  the exit give `T^(s·n+t) x = T^(s·n+t) y`.
* `laps_class`: the inputs that follow `n` laps and then the exit form one residue class mod
  `2^(s·n+t)`. This holds for every `n`, with no hypothesis beyond `r < 2^s`, `e < 2^t`.
* `pair_pump`: all of the above for the pair state, with a prefix word, as one statement with
  the unbounded parameter `n` and clock `q + s·n + t`.
-/

namespace CollatzConjecture.PairPump
open Function

/-- Pair state `(k,c)`: `y = 3^k·x + c` over `ℤ`. -/
def Pair (k : ℕ) (c : ℤ) (x y : ℕ) : Prop := (y : ℤ) = 3^k * (x : ℤ) + c

private theorem split_mod {x q r : ℕ} (hx : x % 2^q = r) : x = r + 2^q * (x / 2^q) := by
  rw [← hx]; exact (Nat.mod_add_div x (2^q)).symm

/-- **Move.** A certified word carries one pair state to another on its whole residue class. -/
theorem move {k k' q r y0 : ℕ} {c c' : ℤ}
    (base : (y0 : ℤ) = 3^k * r + c)
    (land : ((shortcutStep^[q] y0 : ℕ) : ℤ) = 3^k' * ((shortcutStep^[q] r : ℕ) : ℤ) + c')
    (slope : shortcutSlope q y0 * 3^k = 3^k' * shortcutSlope q r)
    {x y : ℕ} (hx : x % 2^q = r) (hy : Pair k c x y) :
    Pair k' c' (shortcutStep^[q] x) (shortcutStep^[q] y) := by
  have ex := split_mod hx
  set u := x / 2^q
  have ey : y = y0 + 2^q * (3^k * u) := by
    unfold Pair at hy
    have : (y : ℤ) = (y0 : ℤ) + 2^q * (3^k * (u : ℤ)) := by
      rw [hy, base, ex]; push_cast; ring
    exact_mod_cast this
  rw [ex, ey]
  unfold Pair
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow]
  have sl : ((shortcutSlope q y0 : ℕ) : ℤ) * 3^k = 3^k' * ((shortcutSlope q r : ℕ) : ℤ) := by
    exact_mod_cast slope
  push_cast
  linear_combination land + (u : ℤ) * sl

/-- **Merge.** A certified exit word makes both arms equal on its whole residue class. -/
theorem merge {k t e y0 : ℕ} {c : ℤ}
    (base : (y0 : ℤ) = 3^k * e + c)
    (meet : shortcutStep^[t] e = shortcutStep^[t] y0)
    (slope : shortcutSlope t e = shortcutSlope t y0 * 3^k)
    {x y : ℕ} (hx : x % 2^t = e) (hy : Pair k c x y) :
    shortcutStep^[t] x = shortcutStep^[t] y := by
  have ex := split_mod hx
  set u := x / 2^t
  have ey : y = y0 + 2^t * (3^k * u) := by
    unfold Pair at hy
    have : (y : ℤ) = (y0 : ℤ) + 2^t * (3^k * (u : ℤ)) := by
      rw [hy, base, ex]; push_cast; ring
    exact_mod_cast this
  rw [ex, ey, shortcutIterate_add_pow, shortcutIterate_add_pow, meet, slope, mul_assoc]

/-- `Laps s r n x`: the first `n` laps of length `s` each start in the class `r mod 2^s`. -/
def Laps (s r : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, x => x % 2^s = r ∧ Laps s r n (shortcutStep^[s] x)

/-- **Pump.** Any relation kept by a loop and merged by an exit merges after `n` laps and the
exit, for every `n`, at clock `s·n + t`. -/
theorem pump {R : ℕ → ℕ → Prop} {s r t e : ℕ}
    (loop : ∀ x y, x % 2^s = r → R x y → R (shortcutStep^[s] x) (shortcutStep^[s] y))
    (exit : ∀ x y, x % 2^t = e → R x y → shortcutStep^[t] x = shortcutStep^[t] y) :
    ∀ n x y, Laps s r n x → (shortcutStep^[s*n] x) % 2^t = e → R x y →
      shortcutStep^[s*n+t] x = shortcutStep^[s*n+t] y
  | 0, x, y, _, he, hR => by
    simp only [Nat.mul_zero, Nat.zero_add, iterate_zero, id_eq] at he ⊢
    exact exit x y he hR
  | n+1, x, y, ⟨hx, rest⟩, he, hR => by
    rw [show s*(n+1) = s*n+s by ring, iterate_add_apply] at he
    have key := pump loop exit n _ _ rest he (loop x y hx hR)
    rw [show s*(n+1)+t = (s*n+t)+s by ring, iterate_add_apply shortcutStep (s*n+t) s x,
      iterate_add_apply shortcutStep (s*n+t) s y]
    exact key

/-! ### The lap classes are residue classes -/

theorem slope_odd : ∀ k n, shortcutSlope k n % 2 = 1
  | 0, _ => by simp [shortcutSlope]
  | k+1, n => by
    have ih := slope_odd k (shortcutStep n)
    simp only [shortcutSlope]
    split_ifs <;> omega

private theorem solve {A : ℕ} (hA : A % 2 = 1) (m a b : ℕ) :
    ∃ u, (a + A*u) % 2^m = b % 2^m := by
  have h2 : Nat.Coprime 2 A := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hc : Nat.Coprime A (2^m) := (h2.pow_left m).symm
  set M := 2^m with hM
  have Mp : 0 < M := by positivity
  obtain ⟨i, hi⟩ : ∃ i, A * i % M = (b + M*a - a) % M := by
    first
    | exact (Nat.exists_mul_mod_eq_of_coprime (b + M*a - a) hc (by omega)).imp fun _ h => h.2
    | exact (Nat.exists_mul_emod_eq_of_coprime (b + M*a - a) hc (by omega)).imp fun _ h => h.2
  refine ⟨i, ?_⟩
  have le : a ≤ M*a := Nat.le_mul_of_pos_left a Mp
  have step : a + A*i ≡ a + (b + M*a - a) [MOD M] := Nat.ModEq.add_left a hi
  rw [show a + (b + M*a - a) = b + M*a by omega] at step
  exact step.trans (Nat.add_mul_mod_self_left b M a)

/-- **One lift.** Inputs in the class `r mod 2^s` whose `s`-th iterate lies in a prescribed class
mod `2^m` form one residue class mod `2^(s+m)`. -/
theorem lift {s r : ℕ} (hr : r < 2^s) (m ρ : ℕ) :
    ∃ ρ' < 2^(s+m), ∀ x, x % 2^(s+m) = ρ' →
      x % 2^s = r ∧ shortcutStep^[s] x % 2^m = ρ % 2^m := by
  obtain ⟨u0, hu0⟩ := solve (slope_odd s r) m (shortcutStep^[s] r) ρ
  have pw : 2^(s+m) = 2^s * 2^m := pow_add 2 s m
  refine ⟨(r + 2^s*u0) % 2^(s+m), Nat.mod_lt _ (by positivity), fun x hx => ?_⟩
  have mx : x ≡ r + 2^s*u0 [MOD 2^(s+m)] := by
    show x % 2^(s+m) = (r + 2^s*u0) % 2^(s+m)
    rw [hx]
  have xr : x % 2^s = r := by
    have := Nat.ModEq.of_dvd (show 2^s ∣ 2^(s+m) from pow_dvd_pow 2 (by omega)) mx
    unfold Nat.ModEq at this
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  refine ⟨xr, ?_⟩
  have ex := split_mod xr
  set u := x / 2^s
  have uu : u ≡ u0 [MOD 2^m] := by
    rw [ex, pw] at mx
    exact Nat.ModEq.mul_left_cancel' (by positivity : 2^s ≠ 0) (Nat.ModEq.add_left_cancel' r mx)
  rw [ex, shortcutIterate_add_pow]
  exact (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ uu)).trans hu0

/-- **Lap classes.** For every `n`, the inputs that make `n` laps in `r mod 2^s` and then reach
the exit class `e mod 2^t` form one (nonempty) residue class mod `2^(s·n+t)`. -/
theorem laps_class {s r t e : ℕ} (hr : r < 2^s) (he : e < 2^t) :
    ∀ n, ∃ ρ < 2^(s*n+t), ∀ x, x % 2^(s*n+t) = ρ →
      Laps s r n x ∧ shortcutStep^[s*n] x % 2^t = e
  | 0 => ⟨e, by simpa using he, fun x hx => ⟨trivial, by simpa using hx⟩⟩
  | n+1 => by
    obtain ⟨ρ, hρ, cls⟩ := laps_class hr he n
    obtain ⟨ρ', hρ', step⟩ := lift hr (s*n+t) ρ
    have ee : s*(n+1)+t = s+(s*n+t) := by ring
    refine ⟨ρ', by rw [ee]; exact hρ', fun x hx => ?_⟩
    rw [ee] at hx
    obtain ⟨xr, nx⟩ := step x hx
    rw [Nat.mod_eq_of_lt hρ] at nx
    obtain ⟨laps, last⟩ := cls _ nx
    refine ⟨⟨xr, laps⟩, ?_⟩
    rw [show s*(n+1) = s*n+s by ring, iterate_add_apply]
    exact last

/-! ### The pair pump with a prefix -/

/-- **Pair pump.** A prefix word carrying `(k₀,c₀)` to `(k,c)`, a loop word returning `(k,c)` to
itself and an exit word merging `(k,c)`, each with a numeric certificate. Then for every `n` one
residue class mod `2^(q+(s·n+t))` merges at clock `q + (s·n + t)`. -/
theorem pair_pump {k₀ k q π a s r b t e d : ℕ} {c₀ c : ℤ}
    (hπ : π < 2^q) (hr : r < 2^s) (he : e < 2^t)
    -- prefix certificate
    (pb : (a : ℤ) = 3^k₀ * π + c₀)
    (pl : ((shortcutStep^[q] a : ℕ) : ℤ) = 3^k * ((shortcutStep^[q] π : ℕ) : ℤ) + c)
    (ps : shortcutSlope q a * 3^k₀ = 3^k * shortcutSlope q π)
    -- loop certificate
    (lb : (b : ℤ) = 3^k * r + c)
    (ll : ((shortcutStep^[s] b : ℕ) : ℤ) = 3^k * ((shortcutStep^[s] r : ℕ) : ℤ) + c)
    (ls : shortcutSlope s b * 3^k = 3^k * shortcutSlope s r)
    -- exit certificate
    (eb : (d : ℤ) = 3^k * e + c)
    (em : shortcutStep^[t] e = shortcutStep^[t] d)
    (es : shortcutSlope t e = shortcutSlope t d * 3^k) (n : ℕ) :
    ∃ ρ < 2^(q+(s*n+t)), (∀ x, x % 2^(q+(s*n+t)) = ρ → x % 2^q = π) ∧
      ∀ x y, x % 2^(q+(s*n+t)) = ρ → Pair k₀ c₀ x y →
        shortcutStep^[q+(s*n+t)] x = shortcutStep^[q+(s*n+t)] y := by
  obtain ⟨ρ, hρ, cls⟩ := laps_class hr he n
  obtain ⟨ρ', hρ', step⟩ := lift hπ (s*n+t) ρ
  refine ⟨ρ', hρ', fun x hx => (step x hx).1, fun x y hx hy => ?_⟩
  obtain ⟨xπ, nx⟩ := step x hx
  rw [Nat.mod_eq_of_lt hρ] at nx
  obtain ⟨laps, last⟩ := cls _ nx
  have moved := move pb pl ps xπ hy
  have key := pump (R := Pair k c) (fun x y hx hy => move lb ll ls hx hy)
    (fun x y hx hy => merge eb em es hx hy) n _ _ laps last moved
  rw [Nat.add_comm q, iterate_add_apply shortcutStep (s*n+t) q x,
    iterate_add_apply shortcutStep (s*n+t) q y]
  exact key


/-! ### Instance: the direct pair of `parent h`, a loop at the trivial-cycle point 2

State `(2,−1)` is `(B, 9B−1)`. Prefix `01011` (`B ≡ 18 mod 32`, forced for every `parent h`)
gives `(2,−16)`. Loop `01` (`x ≡ 2 mod 4`; `T²(2+4t) = 2+3t`, centre 2 of the trivial cycle)
keeps `(2,−16)`. Exit `0000101100` (`x ≡ 400 mod 2^10`) merges the arms. -/

theorem direct_pair (B : ℕ) (hB : 0 < B) : Pair 2 (-1) B (9*B-1) := by
  unfold Pair; push_cast [Nat.cast_sub (by omega : 1 ≤ 9*B)]; ring

theorem centre_two_pump (n : ℕ) :
    ∃ ρ < 2^(5+(2*n+10)), (∀ x, x % 2^(5+(2*n+10)) = ρ → x % 2^5 = 18) ∧
      ∀ x y, x % 2^(5+(2*n+10)) = ρ → Pair 2 (-1) x y →
        shortcutStep^[5+(2*n+10)] x = shortcutStep^[5+(2*n+10)] y :=
  pair_pump (k₀ := 2) (k := 2) (q := 5) (π := 18) (a := 161) (s := 2) (r := 2) (b := 2)
    (t := 10) (e := 400) (d := 3584) (c₀ := -1) (c := -16)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by rw [(by decide +kernel : shortcutStep^[5] 161 = 137),
      (by decide +kernel : shortcutStep^[5] 18 = 17)] <;> norm_num)
    (by decide +kernel)
    (by norm_num)
    (by rw [(by decide +kernel : shortcutStep^[2] 2 = 2)] <;> norm_num)
    (by decide +kernel)
    (by norm_num)
    (by decide +kernel)
    (by decide +kernel) n


/-- **Every lap count pays a nonempty class of callers.** For every `n` there is a residue class
of `parent h` mod `2^(2n+15)`, met by some `h₀`, on which `Merged (parent h)` holds at clock
`2n+15`, so `Row314CommonRank.Paid W h` holds for every weight `W`. -/
theorem centre_two_paid (n : ℕ) :
    ∃ ρ < 2^(5+(2*n+10)), (∃ h₀, (82+288*h₀) % 2^(5+(2*n+10)) = ρ) ∧
      ∀ h, (82+288*h) % 2^(5+(2*n+10)) = ρ →
        shortcutStep^[5+(2*n+10)] (82+288*h) = shortcutStep^[5+(2*n+10)] (9*(82+288*h)-1) ∧
        ∀ W, Row314CommonRank.Paid W h := by
  obtain ⟨ρ, hρ, low, all⟩ := centre_two_pump n
  refine ⟨ρ, hρ, ?_, fun h hh => ?_⟩
  · have r18 : ρ % 32 = 18 := low ρ (Nat.mod_eq_of_lt hρ)
    obtain ⟨h₀, e₀⟩ := solve (A := 9) (by norm_num) (2*n+10) 2 (ρ / 32)
    refine ⟨h₀, ?_⟩
    have m1 : 2 + 9*h₀ ≡ ρ / 32 [MOD 2^(2*n+10)] := e₀
    have m2 := Nat.ModEq.add_left 18 (Nat.ModEq.mul_left' 32 m1)
    have pw : 2^(5+(2*n+10)) = 32 * 2^(2*n+10) := by rw [pow_add]; norm_num
    have l : 82+288*h₀ = 18 + 32*(2+9*h₀) := by ring
    have rr : 18 + 32*(ρ/32) = ρ := by omega
    rw [pw, l]
    have := m2
    unfold Nat.ModEq at this
    rw [this, rr, ← pw, Nat.mod_eq_of_lt hρ]
  · have eq := all _ _ hh (direct_pair _ (by omega))
    exact ⟨eq, fun W => Or.inl ⟨_, eq⟩⟩

#print axioms move
#print axioms merge
#print axioms pump
#print axioms laps_class
#print axioms pair_pump
#print axioms centre_two_paid

end CollatzConjecture.PairPump
