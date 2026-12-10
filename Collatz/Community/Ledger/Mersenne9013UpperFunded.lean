import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! # The fixed 9013 upper helper is funded on 15 explicit classes (sufficiency)

Part lean-1f47ac7b48eb, finding n-c1e0ec44ad (@adriendeliege).
For `E = 1238170 + 3188646 t` and `X = 2^E`, the helper `c(t)` with
`177147 c + 7176802 = 2^22 X` (the upper helper of `Mersenne9013UpperArm.uniform_gate`)
lies in the original sparse set `TriplingMersenneSupport.S` whenever `t` is in one of the
15 classes of the finding (8 modulo 729, 5 modulo 6561, 2 modulo 19683).

Proof: the named paper row meets `c(t)` at a natural cofactor (a 2-adic and a 3-adic
congruence, the latter periodic in `t` because `2^(3188646·3^h)` is 1 modulo the row's
power of 3). Its source `N` satisfies `g N + C0 = 2^M` with `g = 3^16, 3^17` or `3^18`.
Writing `g T^j N + C_j = 3^(o_j) 2^(M-j)`, the intercepts `C_j` follow the 3-adic
orbit of `-C0/g` (map `fC`), which is periodic from step 25 or 26 with multiplier
`3^7/2^11` or `9/8`. This gives `T^j N ≥ N` through the whole inclusive `Nat.size`
horizon, so the source survives. Only the "if" direction of the finding is proved
here; the "only if" direction (the other 18,807 rows) is not.
-/

namespace CollatzConjecture.Mersenne9013UpperFunded
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem it' {α : Type} (f : α → α) (i : ℕ) (v : α) : f^[i+1] v = f^[i] (f v) := rfl

/-- One step of the intercept map: `C ↦ C/2` or `(3C - g)/2`. -/
def fC (g : ℕ) (C : ℤ) : ℤ := if C % 2 = 0 then C / 2 else (3 * C - g) / 2

/-- Number of odd steps among the first `j` intercepts. -/
def ocnt (g : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | j+1, C => (if C % 2 = 0 then 0 else 1) + ocnt g j (fC g C)

theorem ocnt_succ (g j : ℕ) (C : ℤ) :
    ocnt g (j+1) C = (if C % 2 = 0 then 0 else 1) + ocnt g j (fC g C) := rfl

theorem step_eq (g : ℕ) (hg : g % 2 = 1) (y o m : ℕ) (C : ℤ)
    (h : (g:ℤ) * (y:ℤ) + C = 3^o * 2^(m+1)) :
    (g:ℤ) * ((shortcutStep y : ℕ) : ℤ) + fC g C =
      3^(o + (if C % 2 = 0 then 0 else 1)) * 2^m := by
  obtain ⟨G, rfl⟩ : ∃ G, g = 2*G+1 := ⟨g/2, by omega⟩
  rcases Nat.even_or_odd' y with ⟨k, rfl | rfl⟩
  · have hT : shortcutStep (2*k) = k := by
      rw [step_def, if_pos (even_two_mul k)]; omega
    push_cast at h
    have e : C = 2*((3:ℤ)^o*2^m - (2*(G:ℤ)+1)*k) := by linear_combination h
    have hpar : C % 2 = 0 := by omega
    simp only [fC, if_pos hpar]
    rw [hT]
    push_cast
    have hd : C / 2 = (3:ℤ)^o*2^m - (2*(G:ℤ)+1)*k := by omega
    rw [hd]; ring
  · have hT : shortcutStep (2*k+1) = 3*k+2 := by
      rw [step_def, if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k))]; omega
    push_cast at h
    have e : C = 2*((3:ℤ)^o*2^m - 2*G*k - k - G) - 1 := by linear_combination h
    have hne : ¬ (C % 2 = 0) := by omega
    simp only [fC, if_neg hne]
    rw [hT]
    push_cast
    have hd : (3*C - (2*(G:ℤ)+1))/2 = 3*((3:ℤ)^o*2^m - 2*G*k - k - G) - 2 - G := by omega
    rw [hd]; ring

theorem iter_eq (g : ℕ) (hg : g % 2 = 1) : ∀ (j y o m : ℕ) (C : ℤ),
    (g:ℤ) * (y:ℤ) + C = 3^o * 2^(m+j) →
    (g:ℤ) * ((shortcutStep^[j] y : ℕ) : ℤ) + (fC g)^[j] C = 3^(o + ocnt g j C) * 2^m
  | 0, y, o, m, C, h => by simpa [ocnt] using h
  | j+1, y, o, m, C, h => by
    have h1 := step_eq g hg y o (m+j) C (by rwa [← Nat.add_assoc] at h)
    have h2 := iter_eq g hg j (shortcutStep y) _ m (fC g C) h1
    rw [it', it', ocnt_succ, ← Nat.add_assoc]
    exact h2

theorem ocnt_add (g : ℕ) : ∀ a b (C : ℤ),
    ocnt g (a+b) C = ocnt g a C + ocnt g b ((fC g)^[a] C)
  | 0, b, C => by simp [ocnt]
  | a+1, b, C => by
    rw [show a+1+b = (a+b)+1 by omega, ocnt_succ, ocnt_succ, ocnt_add g a b, it']
    omega

theorem cycle_iter (g L Ω : ℕ) (C : ℤ) (hC : (fC g)^[L] C = C) (ho : ocnt g L C = Ω) :
    ∀ k, (fC g)^[L*k] C = C ∧ ocnt g (L*k) C = Ω*k
  | 0 => by simp [ocnt]
  | k+1 => by
    obtain ⟨h1, h2⟩ := cycle_iter g L Ω C hC ho k
    rw [show L*(k+1) = L*k + L by ring]
    refine ⟨?_, ?_⟩
    · rw [iterate_add_apply, hC, h1]
    · rw [ocnt_add, h2, h1, ho]; ring

theorem key (M j s b k L Ω : ℕ) (hb : 2^s + 1 ≤ 3^b) (hLΩ : 2^L ≤ 3^Ω)
    (hj : j = s + L*k) (hjM : j ≤ M) (hs : s ≤ 36) :
    2^M + 2^(M-36) ≤ 3^(b + Ω*k) * 2^(M-j) := by
  have e1 : 2^M = 2^s * 2^(M-s) := by rw [← pow_add]; congr 1; omega
  have e2 : 2^(M-s) = (2^L)^k * 2^(M-j) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have h36 : 2^(M-36) ≤ 2^(M-s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk : (2^L)^k ≤ (3^Ω)^k := Nat.pow_le_pow_left hLΩ k
  calc 2^M + 2^(M-36) ≤ 2^s * 2^(M-s) + 2^(M-s) := by rw [← e1]; omega
    _ = (2^s + 1) * 2^(M-s) := by ring
    _ ≤ 3^b * 2^(M-s) := Nat.mul_le_mul_right _ hb
    _ = 3^b * ((2^L)^k * 2^(M-j)) := by rw [e2]
    _ ≤ 3^b * ((3^Ω)^k * 2^(M-j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = 3^(b + Ω*k) * 2^(M-j) := by rw [pow_add, pow_mul]; ring

theorem cert (g C0 a L Ω : ℕ)
    (hcyc : (fC g)^[L] ((fC g)^[a] (C0:ℤ)) = (fC g)^[a] (C0:ℤ))
    (hΩ : ocnt g L ((fC g)^[a] (C0:ℤ)) = Ω)
    (hLΩ : 2^L ≤ 3^Ω) (hL : 1 ≤ L) (h1a : 1 ≤ a) (haL : a + L ≤ 36)
    (hpre : ∀ r, r < a + L → 1 ≤ r →
      2^r + 1 ≤ 3^(ocnt g r (C0:ℤ)) ∧ (fC g)^[r] (C0:ℤ) ≤ 2^35)
    (j M : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    2^M + 2^(M-36) ≤ 3^(ocnt g j (C0:ℤ)) * 2^(M-j) ∧ (fC g)^[j] (C0:ℤ) ≤ 2^35 := by
  by_cases hja : j < a + L
  · obtain ⟨p1, p2⟩ := hpre j hja hj1
    refine ⟨?_, p2⟩
    have := key M j j _ 0 L Ω p1 hLΩ (by ring) hjM (by omega)
    simpa using this
  · push_neg at hja
    obtain ⟨k, r, hr, hjk⟩ : ∃ k r, r < L ∧ j = a + r + L*k :=
      ⟨(j-a)/L, (j-a)%L, Nat.mod_lt _ (by omega), by have := Nat.mod_add_div (j-a) L; omega⟩
    obtain ⟨cy1, cy2⟩ := cycle_iter g L Ω _ hcyc hΩ k
    have eC : (fC g)^[j] (C0:ℤ) = (fC g)^[a+r] (C0:ℤ) := by
      rw [hjk, show a + r + L*k = r + (L*k + a) by ring, iterate_add_apply, iterate_add_apply,
        cy1, ← iterate_add_apply, Nat.add_comm r a]
    have eO : ocnt g j (C0:ℤ) = ocnt g (a+r) (C0:ℤ) + Ω*k := by
      rw [hjk, show a + r + L*k = a + (L*k + r) by ring, ocnt_add, ocnt_add, cy2, cy1, ocnt_add]
      ring
    obtain ⟨p1, p2⟩ := hpre (a+r) (by omega) (by omega)
    refine ⟨?_, by rw [eC]; exact p2⟩
    rw [eO]
    exact key M j (a+r) _ k L Ω p1 hLΩ hjk hjM (by omega)

theorem drops_false_of_ge (n : ℕ) :
    ∀ f x, (∀ i ≤ f, n ≤ shortcutStep^[i] x) → drops n f x = false
  | 0, x, h => by
      have h0 : n ≤ x := h 0 le_rfl
      simp only [drops]
      exact decide_eq_false (by omega)
  | f+1, x, h => by
      have h0 : n ≤ x := h 0 (Nat.zero_le _)
      have ih := drops_false_of_ge n f (shortcutStep x) (fun i hi => by
        have := h (i+1) (by omega); rwa [it'] at this)
      simp only [drops, ih, Bool.or_false]
      exact decide_eq_false (by omega)

theorem live_of_cert (g N M C0 : ℕ) (hg : g % 2 = 1) (hN : g*N + C0 = 2^M) (hM : 71 ≤ M)
    (hC0 : 0 < C0)
    (hcert : ∀ j, 1 ≤ j → j ≤ M →
      2^M + 2^(M-36) ≤ 3^(ocnt g j (C0:ℤ)) * 2^(M-j) ∧ (fC g)^[j] (C0:ℤ) ≤ 2^35) :
    drops N (Nat.size N) N = false := by
  apply drops_false_of_ge
  intro i hi
  have hNlt : N < 2^M := by
    have : N ≤ g*N := Nat.le_mul_of_pos_left N (by omega)
    omega
  have hsz : Nat.size N ≤ M := Nat.size_le.mpr hNlt
  rcases Nat.eq_zero_or_pos i with h0 | hi1
  · subst h0; exact le_rfl
  have hiM : i ≤ M := le_trans hi hsz
  have eq := iter_eq g hg i N 0 (M - i) (C0:ℤ) (by
    rw [pow_zero, one_mul, Nat.sub_add_cancel hiM]; exact_mod_cast hN)
  obtain ⟨c1, c2⟩ := hcert i hi1 hiM
  have c1' : ((2:ℤ)^M + 2^(M-36)) ≤ (3:ℤ)^(ocnt g i (C0:ℤ)) * 2^(M-i) := by exact_mod_cast c1
  have c3n : 2^35 ≤ 2^(M-36) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c3 : (2:ℤ)^35 ≤ 2^(M-36) := by exact_mod_cast c3n
  have hNz : (g:ℤ)*N + C0 = 2^M := by exact_mod_cast hN
  rw [zero_add] at eq
  have hC0z : (0:ℤ) ≤ C0 := by positivity
  have hk : (g:ℤ) * N ≤ (g:ℤ) * ((shortcutStep^[i] N : ℕ) : ℤ) := by linarith
  have hgz : (0:ℤ) < g := by exact_mod_cast (show 0 < g by omega)
  exact_mod_cast le_of_mul_le_mul_left hk hgz

theorem pow_split (a b r0 P u : ℕ) :
    2^(a + b*(r0 + P*u)) = 2^a * (2^b)^r0 * ((2^b)^P)^u := by
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

theorem pow_class_gen (a b w P r0 u A0 A1 : ℕ) (h0 : 2^a ≡ A0 [MOD 3^w])
    (h1 : 2^b ≡ A1 [MOD 3^w]) (hP : A1^P ≡ 1 [MOD 3^w]) :
    2^(a + b*(r0 + P*u)) ≡ A0 * A1^r0 [MOD 3^w] := by
  rw [pow_split]
  have h := (h0.mul (h1.pow r0)).mul (((h1.pow P).trans hP).pow u)
  rwa [one_pow, mul_one] at h

theorem pow_class (w P r0 u A0 A1 : ℕ) (h0 : 2^1238170 ≡ A0 [MOD 3^w])
    (h1 : 2^3188646 ≡ A1 [MOD 3^w]) (hP : A1^P ≡ 1 [MOD 3^w]) :
    2^(1238170 + 3188646*(r0 + P*u)) ≡ A0 * A1^r0 [MOD 3^w] :=
  pow_class_gen 1238170 3188646 w P r0 u A0 A1 h0 h1 hP

theorem hle_of (R E : ℕ) (hR : R ≤ 2^22 * 2^100) (hE : 100 ≤ E) : R ≤ 2^22 * 2^E :=
  le_trans hR (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hE))

theorem mem_paper_of_chunk {r : RequestRay} {i : ℕ} (hi : i < chunks.length)
    (h : r ∈ decodeChunk (chunks[i]!)) : r ∈ paperRequests := by
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨chunks[i]!, ?_, h⟩
  rw [getElem!_pos chunks i hi]
  exact List.getElem_mem hi

/-- A paper row whose source intercept has a certificate funds `c(t)`. -/
theorem row_funded (g sb ss pb ps C0 sh E : ℕ)
    (hr : (⟨sb, ss, pb, ps⟩ : RequestRay) ∈ paperRequests)
    (hg : g % 2 = 1) (hps : 0 < ps) (hpb : pb % 144 = 10) (hps144 : ps % 144 = 0)
    (hmod : 2^22 * 2^E ≡ 177147*pb + 7176802 [MOD 177147*ps])
    (hle : 177147*pb + 7176802 ≤ 2^22 * 2^E)
    (hs : g * ss = 2^sh * (177147*ps))
    (hn : g * sb + C0 = 2^sh * (177147*pb + 7176802))
    (hC0 : 0 < C0) (hM : 71 ≤ E + 22 + sh)
    (hcert : ∀ j, 1 ≤ j → j ≤ E+22+sh →
      2^(E+22+sh) + 2^(E+22+sh-36) ≤ 3^(ocnt g j (C0:ℤ)) * 2^(E+22+sh-j) ∧
        (fC g)^[j] (C0:ℤ) ≤ 2^35) :
    S ((2^22 * 2^E - 7176802) / 177147) := by
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  rw [mul_assoc] at hz
  have hpar : 177147 * (pb + ps*z) + 7176802 = 2^22 * 2^E := by omega
  have hc : (2^22 * 2^E - 7176802) / 177147 = pb + ps*z := by
    rw [← hpar, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  have hsrc : g * (sb + ss*z) + C0 = 2^(E+22+sh) := by
    calc g * (sb + ss*z) + C0 = (g*sb + C0) + (g*ss)*z := by ring
      _ = 2^sh*(177147*pb + 7176802) + 2^sh*(177147*ps)*z := by rw [hn, hs]
      _ = 2^sh*(177147*(pb + ps*z) + 7176802) := by ring
      _ = 2^sh*(2^22*2^E) := by rw [hpar]
      _ = 2^(E+22+sh) := by rw [← pow_add, ← pow_add, show sh + (22 + E) = E + 22 + sh by omega]
  unfold S
  rw [hc]
  have hprof : (pb + ps*z) % 144 = 10 := by
    obtain ⟨q, hq⟩ : ∃ q, ps = 144*q := ⟨ps/144, by omega⟩
    subst hq; rw [mul_assoc]; omega
  exact sparse_of_request (t := z) hr hps hprof
    (live_of_cert g (sb + ss*z) _ C0 hg hsrc hM hC0 hcert)

/-- The helper `c(t)`, `177147 c(t) + 7176802 = 2^22 · 2^(1238170 + 3188646 t)`. -/
def helper (t : ℕ) : ℕ := (2^22 * 2^(1238170 + 3188646*t) - 7176802) / 177147

/-! ## Intercept group 1: `g = 43046721`, `C0 = 488190289`, cycle of length 11 from step 25 -/

theorem pre1 : ∀ r, r < 36 → 1 ≤ r →
    2^r + 1 ≤ 3^(ocnt 43046721 r ((488190289:ℕ):ℤ)) ∧ (fC 43046721)^[r] ((488190289:ℕ):ℤ) ≤ 2^35 := by
  decide +kernel

theorem cyc1 : (fC 43046721)^[11] ((fC 43046721)^[25] ((488190289:ℕ):ℤ)) = (fC 43046721)^[25] ((488190289:ℕ):ℤ) := by
  decide +kernel

theorem om1 : ocnt 43046721 11 ((fC 43046721)^[25] ((488190289:ℕ):ℤ)) = 7 := by
  decide +kernel

theorem cert1 (j M : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    2^M + 2^(M-36) ≤ 3^(ocnt 43046721 j ((488190289:ℕ):ℤ)) * 2^(M-j) ∧
      (fC 43046721)^[j] ((488190289:ℕ):ℤ) ≤ 2^35 :=
  cert 43046721 488190289 25 11 7 cyc1 om1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    pre1 j M hj1 hjM

theorem hmod1 (r0 t pb : ℕ) (ht : t % 729 = r0)
    (h2 : (177147*pb + 7176802) % 2^4 = 0)
    (h3 : 2^22 * (2399646157 * 3175891417^r0) ≡ 177147*pb + 7176802 [MOD 3^20]) :
    2^22 * 2^(1238170 + 3188646*t) ≡ 177147*pb + 7176802 [MOD 177147*314928] := by
  have hc := pow_class 20 729 r0 (t/729) 2399646157 3175891417
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show r0 + 729*(t/729) = t by omega] at hc
  have e3 := (hc.mul_left (2^22)).trans h3
  have e2 : 2^22 * 2^(1238170 + 3188646*t) ≡ 177147*pb + 7176802 [MOD 2^4] := by
    unfold Nat.ModEq
    rw [h2, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (pow_dvd_pow 2 (by norm_num : 4 ≤ 22)) _)]
  have := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (2^4) (3^20))).mp ⟨e2, e3⟩
  rwa [show (2:ℕ)^4 * 3^20 = 177147*314928 by norm_num] at this

/-! ## Intercept group 2: `g = 129140163`, `C0 = 497756227`, cycle of length 3 from step 25 -/

theorem pre2 : ∀ r, r < 28 → 1 ≤ r →
    2^r + 1 ≤ 3^(ocnt 129140163 r ((497756227:ℕ):ℤ)) ∧ (fC 129140163)^[r] ((497756227:ℕ):ℤ) ≤ 2^35 := by
  decide +kernel

theorem cyc2 : (fC 129140163)^[3] ((fC 129140163)^[25] ((497756227:ℕ):ℤ)) = (fC 129140163)^[25] ((497756227:ℕ):ℤ) := by
  decide +kernel

theorem om2 : ocnt 129140163 3 ((fC 129140163)^[25] ((497756227:ℕ):ℤ)) = 2 := by
  decide +kernel

theorem cert2 (j M : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    2^M + 2^(M-36) ≤ 3^(ocnt 129140163 j ((497756227:ℕ):ℤ)) * 2^(M-j) ∧
      (fC 129140163)^[j] ((497756227:ℕ):ℤ) ≤ 2^35 :=
  cert 129140163 497756227 25 3 2 cyc2 om2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    pre2 j M hj1 hjM

theorem hmod2 (r0 t pb : ℕ) (ht : t % 6561 = r0)
    (h2 : (177147*pb + 7176802) % 2^5 = 0)
    (h3 : 2^22 * (19833568162 * 13636244620^r0) ≡ 177147*pb + 7176802 [MOD 3^22]) :
    2^22 * 2^(1238170 + 3188646*t) ≡ 177147*pb + 7176802 [MOD 177147*5668704] := by
  have hc := pow_class 22 6561 r0 (t/6561) 19833568162 13636244620
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show r0 + 6561*(t/6561) = t by omega] at hc
  have e3 := (hc.mul_left (2^22)).trans h3
  have e2 : 2^22 * 2^(1238170 + 3188646*t) ≡ 177147*pb + 7176802 [MOD 2^5] := by
    unfold Nat.ModEq
    rw [h2, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (pow_dvd_pow 2 (by norm_num : 5 ≤ 22)) _)]
  have := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (2^5) (3^22))).mp ⟨e2, e3⟩
  rwa [show (2:ℕ)^5 * 3^22 = 177147*5668704 by norm_num] at this

/-! ## Intercept group 3: `g = 387420489`, `C0 = 1124652617`, cycle of length 3 from step 26 -/

theorem pre3 : ∀ r, r < 29 → 1 ≤ r →
    2^r + 1 ≤ 3^(ocnt 387420489 r ((1124652617:ℕ):ℤ)) ∧ (fC 387420489)^[r] ((1124652617:ℕ):ℤ) ≤ 2^35 := by
  decide +kernel

theorem cyc3 : (fC 387420489)^[3] ((fC 387420489)^[26] ((1124652617:ℕ):ℤ)) = (fC 387420489)^[26] ((1124652617:ℕ):ℤ) := by
  decide +kernel

theorem om3 : ocnt 387420489 3 ((fC 387420489)^[26] ((1124652617:ℕ):ℤ)) = 2 := by
  decide +kernel

theorem cert3 (j M : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    2^M + 2^(M-36) ≤ 3^(ocnt 387420489 j ((1124652617:ℕ):ℤ)) * 2^(M-j) ∧
      (fC 387420489)^[j] ((1124652617:ℕ):ℤ) ≤ 2^35 :=
  cert 387420489 1124652617 26 3 2 cyc3 om3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    pre3 j M hj1 hjM

theorem hmod3 (r0 t pb : ℕ) (ht : t % 19683 = r0)
    (h2 : (177147*pb + 7176802) % 2^4 = 0)
    (h3 : 2^22 * (51214627771 * 13636244620^r0) ≡ 177147*pb + 7176802 [MOD 3^23]) :
    2^22 * 2^(1238170 + 3188646*t) ≡ 177147*pb + 7176802 [MOD 177147*8503056] := by
  have hc := pow_class 23 19683 r0 (t/19683) 51214627771 13636244620
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show r0 + 19683*(t/19683) = t by omega] at hc
  have e3 := (hc.mul_left (2^22)).trans h3
  have e2 : 2^22 * 2^(1238170 + 3188646*t) ≡ 177147*pb + 7176802 [MOD 2^4] := by
    unfold Nat.ModEq
    rw [h2, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (pow_dvd_pow 2 (by norm_num : 4 ≤ 22)) _)]
  have := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (2^4) (3^23))).mp ⟨e2, e3⟩
  rwa [show (2:ℕ)^4 * 3^23 = 177147*8503056 by norm_num] at this

/-! ## The 15 rows -/

/-- Paper row 122 (zero-based), class `t ≡ 46 (mod 729)`. -/
theorem row_122 (t : ℕ) (ht : t % 729 = 46) : S (helper t) :=
  row_funded 43046721 83439 82944 316810 314928 488190289 6 _
    (mem_paper_of_chunk (i := 1) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 46 t 316810 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 124 (zero-based), class `t ≡ 532 (mod 729)`. -/
theorem row_124 (t : ℕ) (ht : t % 729 = 532) : S (helper t) :=
  row_funded 43046721 138735 82944 526762 314928 488190289 6 _
    (mem_paper_of_chunk (i := 1) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 532 t 526762 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 126 (zero-based), class `t ≡ 289 (mod 729)`. -/
theorem row_126 (t : ℕ) (ht : t % 729 = 289) : S (helper t) :=
  row_funded 43046721 111087 82944 421786 314928 488190289 6 _
    (mem_paper_of_chunk (i := 1) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 289 t 421786 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 128 (zero-based), class `t ≡ 451 (mod 729)`. -/
theorem row_128 (t : ℕ) (ht : t % 729 = 451) : S (helper t) :=
  row_funded 43046721 101871 82944 386794 314928 488190289 6 _
    (mem_paper_of_chunk (i := 1) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 451 t 386794 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 130 (zero-based), class `t ≡ 208 (mod 729)`. -/
theorem row_130 (t : ℕ) (ht : t % 729 = 208) : S (helper t) :=
  row_funded 43046721 157167 82944 596746 314928 488190289 6 _
    (mem_paper_of_chunk (i := 2) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 208 t 596746 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 132 (zero-based), class `t ≡ 613 (mod 729)`. -/
theorem row_132 (t : ℕ) (ht : t % 729 = 613) : S (helper t) :=
  row_funded 43046721 92655 82944 351802 314928 488190289 6 _
    (mem_paper_of_chunk (i := 2) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 613 t 351802 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 134 (zero-based), class `t ≡ 370 (mod 729)`. -/
theorem row_134 (t : ℕ) (ht : t % 729 = 370) : S (helper t) :=
  row_funded 43046721 147951 82944 561754 314928 488190289 6 _
    (mem_paper_of_chunk (i := 2) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 370 t 561754 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 136 (zero-based), class `t ≡ 127 (mod 729)`. -/
theorem row_136 (t : ℕ) (ht : t % 729 = 127) : S (helper t) :=
  row_funded 43046721 120303 82944 456778 314928 488190289 6 _
    (mem_paper_of_chunk (i := 2) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod1 127 t 456778 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert1 j _ h1 h2)

/-- Paper row 5415 (zero-based), class `t ≡ 4233 (mod 6561)`. -/
theorem row_5415 (t : ℕ) (ht : t % 6561 = 4233) : S (helper t) :=
  row_funded 129140163 760959 497664 8667802 5668704 497756227 6 _
    (mem_paper_of_chunk (i := 84) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod2 4233 t 8667802 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert2 j _ h1 h2)

/-- Paper row 11293 (zero-based), class `t ≡ 4962 (mod 6561)`. -/
theorem row_11293 (t : ℕ) (ht : t % 6561 = 4962) : S (helper t) :=
  row_funded 129140163 871551 497664 9927514 5668704 497756227 6 _
    (mem_paper_of_chunk (i := 176) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod2 4962 t 9927514 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert2 j _ h1 h2)

/-- Paper row 11530 (zero-based), class `t ≡ 1074 (mod 6561)`. -/
theorem row_11530 (t : ℕ) (ht : t % 6561 = 1074) : S (helper t) :=
  row_funded 129140163 945279 497664 10767322 5668704 497756227 6 _
    (mem_paper_of_chunk (i := 180) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod2 1074 t 10767322 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert2 j _ h1 h2)

/-- Paper row 12040 (zero-based), class `t ≡ 15303 (mod 19683)`. -/
theorem row_12040 (t : ℕ) (ht : t % 19683 = 15303) : S (helper t) :=
  row_funded 387420489 809727 497664 13834954 8503056 1124652617 7 _
    (mem_paper_of_chunk (i := 188) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod3 15303 t 13834954 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert3 j _ h1 h2)

/-- Paper row 12049 (zero-based), class `t ≡ 4395 (mod 6561)`. -/
theorem row_12049 (t : ℕ) (ht : t % 6561 = 4395) : S (helper t) :=
  row_funded 129140163 509055 497664 5798458 5668704 497756227 6 _
    (mem_paper_of_chunk (i := 188) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod2 4395 t 5798458 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert2 j _ h1 h2)

/-- Paper row 12119 (zero-based), class `t ≡ 1965 (mod 6561)`. -/
theorem row_12119 (t : ℕ) (ht : t % 6561 = 1965) : S (helper t) :=
  row_funded 129140163 803967 497664 9157690 5668704 497756227 6 _
    (mem_paper_of_chunk (i := 189) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod2 1965 t 9157690 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert2 j _ h1 h2)

/-- Paper row 12540 (zero-based), class `t ≡ 14088 (mod 19683)`. -/
theorem row_12540 (t : ℕ) (ht : t % 19683 = 14088) : S (helper t) :=
  row_funded 387420489 576255 497664 9845866 8503056 1124652617 7 _
    (mem_paper_of_chunk (i := 195) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hmod3 14088 t 9845866 ht (by norm_num) (by decide +kernel))
    (hle_of _ _ (by norm_num) (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun j h1 h2 => cert3 j _ h1 h2)

/-- **Sufficiency of the 15-class funding table** (n-c1e0ec44ad): on every listed class
the fixed upper helper `c(t)` is in the original sparse set. -/
theorem funded (t : ℕ)
    (ht : t % 729 ∈ [46, 532, 289, 451, 208, 613, 370, 127] ∨ t % 6561 ∈ [4233, 4962, 1074, 4395, 1965] ∨ t % 19683 ∈ [15303, 14088]) :
    S (helper t) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with (h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7) | (h8 | h9 | h10 | h11 | h12) | (h13 | h14)
  · exact row_122 t h0
  · exact row_124 t h1
  · exact row_126 t h2
  · exact row_128 t h3
  · exact row_130 t h4
  · exact row_132 t h5
  · exact row_134 t h6
  · exact row_136 t h7
  · exact row_5415 t h8
  · exact row_11293 t h9
  · exact row_11530 t h10
  · exact row_12049 t h11
  · exact row_12119 t h12
  · exact row_12040 t h13
  · exact row_12540 t h14

#print axioms funded
end CollatzConjecture.Mersenne9013UpperFunded
