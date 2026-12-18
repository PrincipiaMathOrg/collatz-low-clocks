import Collatz.Community.Ledger.PairedTerminalWindow
import Collatz.Community.Ledger.OddAncestorSwitch

/-!
Inverse and companion tests at arbitrary binary suffixes. A representative
need not be a small positive start. Only the true start is charged.
Uses Chat 4's backward words and Chat 9's odd-run switch.
-/
namespace CollatzConjecture.TerminalWordMerger
open Function Q5InversePrefix PairedTerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem lift_suffix (n h d i y : ℕ) (hi : i ≤ d) (hy : shortcutStep^[h] n % 2^d = y) :
    ∃ t : ℕ, shortcutStep^[h+i] n =
      shortcutStep^[i] y + 3^(odds y i) * (2^(d-i)*t) := by
  let x := shortcutStep^[h] n
  refine ⟨x/2^d,?_⟩
  have hx : x=y+2^i*(2^(d-i)*(x/2^d)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi,←hy]
    exact (Nat.mod_add_div x (2^d)).symm
  rw [Nat.add_comm h i, iterate_add_apply]
  change shortcutStep^[i] x=_
  conv_lhs => rw [hx,shortcutIterate_add_pow,slope_count]

theorem total_odds (n h d i y : ℕ) (hi : i ≤ d) (hy : shortcutStep^[h] n % 2^d = y) :
    odds n (h+i) = odds n h + odds y i := by
  rw [odds_add,odds_residue (shortcutStep^[h] n) i d hi,hy]

/-- Only trits gained since the start of the suffix are used. -/
theorem terminal_inverse (n h d i y : ℕ) (w : List Bool) (hn : 2048 ≤ n)
    (hi : i ≤ d) (hy : shortcutStep^[h] n % 2^d = y)
    (hk : 1 < mul3 w) (hdiv : mul3 w ∣ 3^(odds y i))
    (hf : Fits w (shortcutStep^[i] y))
    (hb : 2^w.length * 6145^(odds n h+odds y i) ≤
      mul3 w * (2^(h+i) * 2048^(odds n h+odds y i))) : MeetsSmaller n := by
  obtain ⟨t,ht⟩ := lift_suffix n h d i y hi hy
  apply phase w n (h+i) (shortcutStep^[i] y) hn hk hf
  · rw [ht]
    have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv (2^(d-i)*t))
    unfold Nat.ModEq
    rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]
  · rw [total_odds n h d i y hi hy]
    exact hb

/-- All inverse words at the half-companion are allowed, including the
empty one. The height inequality always uses the original n. -/
theorem phase_companion (n h j v : ℕ) (w : List Bool) (hn : 2048 ≤ n)
    (hx : shortcutStep^[h] n+1=2^(j+1)*v)
    (he : 3^j*v%4=3) (hf : Fits w (2^j*v-1))
    (hb : 2^w.length * 6145^(odds n h) ≤
      mul3 w * (2^(h+1) * 2048^(odds n h))) : MeetsSmaller n := by
  by_contra hno
  obtain ⟨hp,hphase⟩ := phase_bound n h hn hno
  have hn' : n ≤ shortcutStep^[h] n := by
    by_contra! hs
    exact hno (via_target n _ h 0 hp hs rfl)
  have hv : 0 < v := by
    by_contra! h0
    rw [show v=0 by omega,mul_zero] at hx
    omega
  let u := 2^j*v-1
  have hX : shortcutStep^[h] n+1=2*(2^j*v) := by rw [hx,pow_succ]; ring
  have hu : 0 < u := by dsimp [u]; omega
  have hux : 2*u < shortcutStep^[h] n := by dsimp [u]; omega
  obtain ⟨m,hm,ht,hval⟩ := realize w u hu hf
  let Q := 2^h * 2048^(odds n h)
  have hlt : 2*Q*(2^w.length*u) < 2*Q*(mul3 w*n) := by
    calc
      _ = 2^w.length*(Q*(2*u)) := by ring
      _ < 2^w.length*(Q*shortcutStep^[h] n) := by
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_left hux (by dsimp [Q]; positivity)) (by positivity)
      _ ≤ 2^w.length*(6145^(odds n h)*n) := Nat.mul_le_mul_left _ hphase
      _ = (2^w.length*6145^(odds n h))*n := by ring
      _ ≤ (mul3 w*(2^(h+1)*2048^(odds n h)))*n := Nat.mul_le_mul_right n hb
      _ = _ := by dsimp [Q]; rw [pow_succ]; ring
  have hs : 2^w.length*u < mul3 w*n := Nat.lt_of_mul_lt_mul_left hlt
  have hm' : m < n := Nat.lt_of_mul_lt_mul_left (show mul3 w*m < mul3 w*n by omega)
  apply hno
  apply via_target n m ((3+j)+h) ((2+j)+w.length) hm hm'
  rw [iterate_add_apply,ht]
  have hxn : shortcutStep^[h] n=2^(j+1)*v-1 := by omega
  conv_rhs => rw [iterate_add_apply,hxn]
  exact (OddAncestorSwitch.run_switch j v hv he).symm

/-- A representative alone certifies the entire odd run, the two even
steps, the companion's inverse word and the price at every lift. -/
theorem terminal_companion (n h d i y j v : ℕ) (w : List Bool)
    (hn : 2048 ≤ n) (hi : i+(j+3) ≤ d)
    (hy : shortcutStep^[h] n % 2^d=y)
    (hrep : shortcutStep^[i] y+1=2^(j+1)*v)
    (he : 3^j*v%4=3) (hdiv : mul3 w ∣ 3^(odds y i))
    (hf : Fits w (2^j*v-1))
    (hb : 2^w.length * 6145^(odds n h+odds y i) ≤
      mul3 w * (2^(h+i+1) * 2048^(odds n h+odds y i))) : MeetsSmaller n := by
  obtain ⟨t,ht⟩ := lift_suffix n h d i y (by omega) hy
  let a := 2^(d-i-(j+3))*t
  let b := 3^(odds y i)*a
  have hx : shortcutStep^[h+i] n+1=2^(j+1)*(v+4*b) := by
    have hp : (2:ℕ)^(d-i)=2^(j+1)*4*2^(d-i-(j+3)) := by
      rw [show (4:ℕ)=2^2 by norm_num,←pow_add,←pow_add]
      congr 1
      omega
    rw [ht,hp,mul_add,←hrep]
    dsimp [b,a]
    ring
  have he' : 3^j*(v+4*b)%4=3 := by
    rw [show 3^j*(v+4*b)=3^j*v+4*(3^j*b) by ring]
    omega
  apply phase_companion n (h+i) j (v+4*b) w hn hx he'
  · have hv : 0 < v := by
      by_contra! h0
      rw [show v=0 by omega,mul_zero] at hrep
      omega
    have hp : 0 < 2^j*v := by positivity
    have hu : 2^j*(v+4*b)-1 = (2^j*v-1)+(2^j*4)*b := by
      rw [mul_add,←mul_assoc (2^j) 4 b]
      omega
    have hd : mul3 w ∣ (2^j*4)*b :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv a) _
    have hmod : 2^j*(v+4*b)-1 ≡ 2^j*v-1 [MOD mul3 w] := by
      rw [hu]
      unfold Nat.ModEq
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
    exact (hmod.mul_left (2^w.length)).trans hf
  · rw [total_odds n h d i y (by omega) hy]
    exact hb

#print axioms lift_suffix
#print axioms terminal_inverse
#print axioms phase_companion
#print axioms terminal_companion
end CollatzConjecture.TerminalWordMerger
