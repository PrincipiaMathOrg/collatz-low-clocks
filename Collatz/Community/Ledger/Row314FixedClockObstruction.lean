import Collatz.Community.Ledger.Row314SeedContraction

namespace CollatzConjecture.Row314FixedClockObstruction

open Function

private def down (u : ℕ) : ℕ :=
  if Even u then u/2 else (3*u-1)/2

private theorem down_pos {u : ℕ} (pos : 0<u) : 0<down u := by
  unfold down
  split <;> rename_i h
  · rw [Nat.even_iff] at h
    omega
  · omega

private theorem step_shadow {m n u : ℕ} (pos : 0<u) (h : 2*m ∣ n+u) :
    m ∣ shortcutStep n+down u := by
  obtain ⟨k,eq⟩ := h
  have both : Even n ↔ Even u := by
    simp only [Nat.even_iff]
    have parity : (n+u)%2=0 := by rw [eq]; simp [Nat.mul_assoc]
    omega
  unfold shortcutStep down
  by_cases uEven : Even u
  · simp only [if_pos uEven, if_pos (both.mpr uEven)]
    have evenN := Nat.even_iff.mp (both.mpr uEven)
    have evenU := Nat.even_iff.mp uEven
    refine ⟨k,?_⟩
    rw [show 2*m*k=2*(m*k) by ring] at eq
    omega
  · simp only [if_neg uEven, if_neg (mt both.mp uEven)]
    have oddN : n%2≠0 := fun hn => uEven (both.mp (Nat.even_iff.mpr hn))
    have oddU : u%2≠0 := fun hu => uEven (Nat.even_iff.mpr hu)
    refine ⟨3*k,?_⟩
    rw [show 2*m*k=2*(m*k) by ring] at eq
    rw [show m*(3*k)=3*(m*k) by ring]
    omega

private theorem shadow (i : ℕ) {m n u : ℕ} (pos : 0<u) (h : 2^i*m ∣ n+u) :
    m ∣ shortcutStep^[i] n+down^[i] u := by
  induction i generalizing n u with
  | zero => simpa using h
  | succ i ih =>
    have double : 2*(2^i*m) ∣ n+u := by
      rw [show 2*(2^i*m)=2^(i+1)*m by rw [pow_succ]; ring]
      exact h
    simpa only [iterate_succ_apply] using ih (down_pos pos) (step_shadow pos double)

private theorem orbit_mem (xs : List ℕ) {u : ℕ} (initial : u ∈ xs)
    (closed : xs.all (fun x => decide (down x ∈ xs)) = true) (i : ℕ) :
    down^[i] u ∈ xs := by
  induction i with
  | zero => simpa using initial
  | succ i ih =>
    rw [iterate_succ_apply']
    exact of_decide_eq_true (List.all_eq_true.mp closed _ ih)

private theorem separate {m a b : ℕ} (left right : List ℕ)
    (aMem : a ∈ left) (bMem : b ∈ right)
    (leftClosed : left.all (fun x => decide (down x ∈ left)) = true)
    (rightClosed : right.all (fun x => decide (down x ∈ right)) = true)
    (disjoint : left.all (fun x => right.all (fun y => decide (x%m≠y%m))) = true)
    {N n v i j : ℕ} (ap : 0<a) (bp : 0<b) (hi : i≤N) (hj : j≤N)
    (hn : 2^N*m∣n+a) (hv : 2^N*m∣v+b) :
    shortcutStep^[i] n ≠ shortcutStep^[j] v := by
  intro same
  have di : 2^i*m ∣ 2^N*m := by
    simpa [Nat.mul_comm] using Nat.mul_dvd_mul_left m (pow_dvd_pow 2 hi)
  have dj : 2^j*m ∣ 2^N*m := by
    simpa [Nat.mul_comm] using Nat.mul_dvd_mul_left m (pow_dvd_pow 2 hj)
  have ai := shadow i ap (di.trans hn)
  have bj := shadow j bp (dj.trans hv)
  rw [same] at ai
  have neq : (down^[i] a)%m ≠ (down^[j] b)%m :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint _
      (orbit_mem left aMem leftClosed i)) _ (orbit_mem right bMem rightClosed j))
  apply neq
  apply Nat.ModEq.add_left_cancel' (shortcutStep^[j] v)
  exact (Nat.dvd_iff_mod_eq_zero.mp ai).trans (Nat.dvd_iff_mod_eq_zero.mp bj).symm

private theorem upperSum {m h a b : ℕ} (diag : b=9*a+1)
    (lower : m ∣ (82+288*h)+a) : m ∣ (9*(82+288*h)-1)+b := by
  have eq : (9*(82+288*h)-1)+b=9*((82+288*h)+a) := by omega
  rw [eq]
  exact dvd_mul_of_dvd_right lower _

private theorem lowerSum {N e m a h d : ℕ} (center : 82+a=288*d)
    (precision : m∣2^e*288) (ray : 2^(N+e)∣h+d) :
    2^N*m ∣ (82+288*h)+a := by
  obtain ⟨k,eq⟩ := ray
  have physical : (82+288*h)+a = 288*(h+d) := by omega
  rw [physical,eq,pow_add]
  have factor : (288*(2^N*2^e*k))=(2^N*(2^e*288))*k := by ring
  rw [factor]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ precision) _

/-- Uniformly bounded independent shortcut meetings miss this full residue class. -/
theorem ray2 {N h i j : ℕ} (hi : i≤N) (hj : j≤N)
    (ray : 2^(N+4)∣h+2) :
    shortcutStep^[i] (82+288*h) ≠ shortcutStep^[j] (9*(82+288*h)-1) := by
  have hn : 2^N*512 ∣ (82+288*h)+494 :=
    lowerSum (d := 2) (by decide) (by decide) ray
  have hv : 2^N*512 ∣ (9*(82+288*h)-1)+4447 := upperSum (by decide) hn
  apply separate (m := 512) (a := 494) (b := 4447)
    [494, 247, 370, 185, 277, 415, 622, 311, 466, 233, 349, 523, 784, 392, 196, 98, 49, 73, 109, 163, 244, 122, 61, 91, 136, 68, 34, 17, 25, 37, 55, 82, 41]
    [4447, 6670, 3335, 5002, 2501, 3751, 5626, 2813, 4219, 6328, 3164, 1582, 791, 1186, 593, 889, 1333, 1999, 2998, 1499, 2248, 1124, 562, 281, 421, 631, 946, 473, 709, 1063, 1594, 797, 1195, 1792, 896, 448, 224, 112, 56, 28, 14, 7, 10, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) hi hj hn hv

theorem ray1 {N h i j : ℕ} (hi : i≤N) (hj : j≤N)
    (ray : 2^(N+4)∣h+1) :
    shortcutStep^[i] (82+288*h) ≠ shortcutStep^[j] (9*(82+288*h)-1) := by
  have hn : 2^N*512 ∣ (82+288*h)+206 :=
    lowerSum (d := 1) (by decide) (by decide) ray
  have hv : 2^N*512 ∣ (9*(82+288*h)-1)+1855 := upperSum (by decide) hn
  apply separate (m := 512) (a := 206) (b := 1855)
    [206, 103, 154, 77, 115, 172, 86, 43, 64, 32, 16, 8, 4, 2, 1]
    [1855, 2782, 1391, 2086, 1043, 1564, 782, 391, 586, 293, 439, 658, 329, 493, 739, 1108, 554, 277, 415, 622, 311, 466, 233, 349, 523, 784, 392, 196, 98, 49, 73, 109, 163, 244, 122, 61, 91, 136, 68, 34, 17, 25, 37, 55, 82, 41]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) hi hj hn hv

theorem ray4 {N h i j : ℕ} (hi : i≤N) (hj : j≤N)
    (ray : 2^(N+7)∣h+4) :
    shortcutStep^[i] (82+288*h) ≠ shortcutStep^[j] (9*(82+288*h)-1) := by
  have hn : 2^N*4096 ∣ (82+288*h)+1070 :=
    lowerSum (d := 4) (by decide) (by decide) ray
  have hv : 2^N*4096 ∣ (9*(82+288*h)-1)+9631 := upperSum (by decide) hn
  apply separate (m := 4096) (a := 1070) (b := 9631)
    [1070, 535, 802, 401, 601, 901, 1351, 2026, 1013, 1519, 2278, 1139, 1708, 854, 427, 640, 320, 160, 80, 40, 20, 10, 5, 7]
    [9631, 14446, 7223, 10834, 5417, 8125, 12187, 18280, 9140, 4570, 2285, 3427, 5140, 2570, 1285, 1927, 2890, 1445, 2167, 3250, 1625, 2437, 3655, 5482, 2741, 4111, 6166, 3083, 4624, 2312, 1156, 578, 289, 433, 649, 973, 1459, 2188, 1094, 547, 820, 410, 205, 307, 460, 230, 115, 172, 86, 43, 64, 32, 16, 8, 4, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) hi hj hn hv

/-- The six concrete smaller transfers already published for row 314. -/
def PublishedCut (h : ℕ) : Prop :=
  h%512=226 ∨ h%2048=307 ∨ h%8192=4775 ∨
  h%9216=6661 ∨ h%20736=3921 ∨ h%73728=937

private theorem liveRay {h d : ℕ} (hd : d=1 ∨ d=2 ∨ d=4) (ray : 131072∣h+d) :
    Row314SeedContraction.Live314 h ∧ ¬PublishedCut h ∧ h%32768≠20871 ∧
      ((d=1 → h%8=7) ∧ (d≠1 → h%2=0)) := by
  obtain ⟨k, hk⟩ := ray
  have guard : Row314SeedContraction.Live314 h := by
    intro bad
    rcases bad with own | companion | ⟨g,w,eq,_⟩
    · change (64 : ℕ) ∣ 46+162*h at own
      rcases hd with rfl | rfl | rfl <;> omega
    · change (128 : ℕ) ∣ 56+216*h at companion
      rcases hd with rfl | rfl | rfl <;> omega
    · have deep : (4:ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
      obtain ⟨m, hm⟩ := deep
      norm_num at hm
      rw [hm, Nat.mul_assoc] at eq
      change 3*(82+288*h)=278+256*(m*w) at eq
      rcases hd with rfl | rfl | rfl <;> omega
  refine ⟨guard, ?_⟩
  unfold PublishedCut
  rcases hd with rfl | rfl | rfl <;> omega

/-- For any proposed finite clock bound, each of the three centers gives a
positive guarded row-314 caller outside the six published smaller cuts and
the special family, with neither arm meeting the other by those clocks. -/
theorem guarded_counterexamples (N d : ℕ) (hd : d=1 ∨ d=2 ∨ d=4) :
    ∃ h, 0<h ∧ Row314SeedContraction.Live314 h ∧ ¬PublishedCut h ∧ h%32768≠20871 ∧
      ((d=1 → h%8=7) ∧ (d≠1 → h%2=0)) ∧ ∀ i j, i≤N → j≤N →
        shortcutStep^[i] (82+288*h) ≠ shortcutStep^[j] (9*(82+288*h)-1) := by
  let h := 2^(N+17)-d
  have divisor : (2:ℕ)^17 ∣ 2^(N+17) := pow_dvd_pow 2 (by omega)
  have large := Nat.le_of_dvd (pow_pos (by decide : 0<(2:ℕ)) _) divisor
  have eq : h+d = 2^(N+17) := by
    have small : d≤4 := by rcases hd with rfl | rfl | rfl <;> decide
    norm_num at large
    dsimp [h]
    omega
  have pos : 0<h := by
    have small : d≤4 := by rcases hd with rfl | rfl | rfl <;> decide
    norm_num at large
    omega
  have ⟨live, noCut, noSpecial, kind⟩ :=
    liveRay (h := h) (d := d) hd (by rw [eq]; exact divisor)
  refine ⟨h,pos,live,noCut,noSpecial,kind,?_⟩
  intro i j hi hj
  rcases hd with rfl | rfl | rfl
  · apply ray1 hi hj
    rw [eq]
    exact pow_dvd_pow 2 (by omega)
  · apply ray2 hi hj
    rw [eq]
    exact pow_dvd_pow 2 (by omega)
  · apply ray4 hi hj
    rw [eq]
    exact pow_dvd_pow 2 (by omega)

#print axioms guarded_counterexamples

#print axioms ray1
#print axioms ray2
#print axioms ray4
end CollatzConjecture.Row314FixedClockObstruction
