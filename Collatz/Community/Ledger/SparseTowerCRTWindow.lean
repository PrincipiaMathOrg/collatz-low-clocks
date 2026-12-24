import Mathlib
import Collatz.Community.Ledger.PhysicalBinaryRank

/-!
# CRT window for forced growing sparse tower meetings

For s ≥ 1, m ≥ 0, D = 15+3m, a = 7+2m and every B ≥ 2048·2^(s+D), the window
B/4 < 2^s w, 2·2^s w ≤ B contains an odd cofactor w ≡ 1 (mod 3) with
3^(s+2) w + 107 = 2^D v, v ≥ 1217 and 3^a v ≡ 15 (mod 16). At u = 2^s w both
canonical flags of PhysicalBinaryRank.SparseUnitTest are false.
-/

namespace CollatzConjecture.SparseTowerCRTWindow

open TriplingMersenneSupport (S)

private theorem fix3 (x y : ℕ) (hy : y % 3 ≠ 0) : ∃ e, e < 3 ∧ (x + y*e) % 3 = 1 := by
  by_cases h0 : (x + y*0) % 3 = 1
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : (x + y*1) % 3 = 1
  · exact ⟨1, by omega, h1⟩
  exact ⟨2, by omega, by omega⟩

private theorem unit16 (r : ℕ) (hr : r % 2 = 1) : ∃ v0, v0 < 16 ∧ (r*v0) % 16 = 15 := by
  have key : ∀ q : Fin 16, q.val % 2 = 1 → ∃ v0 : Fin 16, (q.val*v0.val) % 16 = 15 := by
    decide
  obtain ⟨v0, hv⟩ := key ⟨r % 16, Nat.mod_lt _ (by norm_num)⟩ (by show r % 16 % 2 = 1; omega)
  refine ⟨v0.val, v0.isLt, ?_⟩
  have h16 := Nat.mod_eq_of_lt v0.isLt
  rw [Nat.mul_mod, h16]; exact hv

private theorem pow_two_mod_three (n : ℕ) : (2^n) % 3 ≠ 0 := by
  intro h
  have d : 3 ∣ 2^n := Nat.dvd_of_mod_eq_zero h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three d
  omega

/-- Not an earlier sparse parent: 2·(2^s w) is divisible by four, while
every member of original S is 10 mod 144. -/
theorem not_earlier_sparse (B s w : ℕ) (hs : 1 ≤ s) :
    ¬ PhysicalBinaryRank.EarlierSparse B (2^s*w) := by
  rintro ⟨hit, _⟩
  have form := TriplingSparsePivotWallet.sparse_index hit
  change 2*(2^s*w) = 10+144*(2*(2^s*w)/144) at form
  have four : 2*(2^s*w) = 4*(2^(s-1)*w) := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  omega

private theorem core (B Q K T Y A : ℕ) (hQ : 0 < Q) (hK : 32768 ≤ K) (hK4 : K % 4 = 0)
    (hTY : T = 9*Y) (hT : 27 ≤ T) (hA : A % 2 = 1) (hM3 : (16*K) % 3 ≠ 0)
    (hinv : ∃ t, (T*t) % (16*K) = 1) (hB : 2048*(Q*K) ≤ B) :
    ∃ w v : ℕ, Odd w ∧ w%3=1 ∧ (Y*w)%4=1 ∧ B/4 < Q*w ∧ 2*(Q*w) ≤ B ∧
      T*w+107 = K*v ∧ 1217 ≤ v ∧ (A*v)%16 = 15 ∧ ¬ 196609*(8*(Q*w)-1) ≤ B := by
  obtain ⟨t, ht⟩ := hinv
  obtain ⟨v0, v016, hv0⟩ := unit16 A hA
  have v0pos : 1 ≤ v0 := by
    rcases Nat.eq_zero_or_pos v0 with h|h
    · subst h; simp at hv0
    · exact h
  obtain ⟨M, hM⟩ : ∃ M, M = 16*K := ⟨_, rfl⟩
  rw [← hM] at ht hM3
  obtain ⟨kv, hkv⟩ : ∃ kv, kv = K*v0 := ⟨_, rfl⟩
  have kvM : kv < M := by rw [hM, hkv]; nlinarith
  have kv107 : 107 ≤ kv := by rw [hkv]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = kv + M - 107 := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = (t*r) % M := ⟨_, rfl⟩
  have M1 : 1 < M := by omega
  have M0 : 0 < M := by omega
  have w0M : w0 < M := by rw [hw0]; exact Nat.mod_lt _ M0
  have Tw0 : T*w0 ≡ r [MOD M] := by
    rw [hw0]
    calc T*((t*r)%M) ≡ T*(t*r) [MOD M] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      _ = (T*t)*r := by ring
      _ ≡ 1*r [MOD M] := Nat.ModEq.mul_right _ (by
          change (T*t)%M = 1%M
          rw [ht, Nat.mod_eq_of_lt M1])
      _ = r := one_mul r
  obtain ⟨X, hX⟩ : ∃ X, X = B/(4*Q) := ⟨_, rfl⟩
  obtain ⟨e, e3, he⟩ := fix3 (w0 + M*(X/M+1)) M hM3
  obtain ⟨w, hw⟩ : ∃ w, w = w0 + M*(X/M+1) + M*e := ⟨_, rfl⟩
  rw [← hw] at he
  have Tw : T*w ≡ r [MOD M] := by
    have e1 : T*w = T*w0 + M*(T*(X/M+1+e)) := by rw [hw]; ring
    have := Tw0.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M (T*(X/M+1+e))))
    rw [e1]; simpa using this
  have c107 : (T*w + 107) % M = kv := by
    have h1 : T*w + 107 ≡ r + 107 [MOD M] := Tw.add_right 107
    have h2 : r + 107 = kv + M := by rw [hr]; omega
    rw [h2] at h1
    have h3 : kv + M ≡ kv [MOD M] := by
      have := (Nat.ModEq.refl kv).add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M))
      simpa using this
    have h4 : (T*w+107) % M = kv % M := h1.trans h3
    rw [h4, Nat.mod_eq_of_lt kvM]
  obtain ⟨q, hq⟩ : ∃ q, q = (T*w+107)/M := ⟨_, rfl⟩
  have split : T*w + 107 = M*q + kv := by
    have := Nat.div_add_mod (T*w+107) M
    rw [c107, ← hq] at this; omega
  obtain ⟨v, hv⟩ : ∃ v, v = 16*q + v0 := ⟨_, rfl⟩
  have cv : T*w + 107 = K*v := by rw [split, hv, hkv, hM]; ring
  have Av : (A*v) % 16 = 15 := by
    have : A*v = 16*(A*q) + A*v0 := by rw [hv]; ring
    rw [this]; omega
  obtain ⟨K', hK'⟩ : ∃ K', K = 4*K' := ⟨K/4, by omega⟩
  have cv4 : T*w + 107 = 4*(K'*v) := by rw [cv, hK']; ring
  have Tw9 : T*w = 9*(Y*w) := by rw [hTY]; ring
  have unit4 : (Y*w) % 4 = 1 := by omega
  have wodd : Odd w := by
    have : Odd (T*w) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp this).2
  have Q4 : 0 < 4*Q := by omega
  have Xlt : X < M*(X/M+1) := Nat.lt_mul_div_succ X M0
  have wexp : w = w0 + M*(X/M) + M + M*e := by rw [hw]; ring
  have Mdiv : M*(X/M) ≤ X := Nat.mul_div_le X M
  have Me : M*e ≤ M*2 := Nat.mul_le_mul_left M (by omega)
  have Mx : M*(X/M+1) = M*(X/M) + M := by ring
  have Xw : X + 1 ≤ w := by omega
  have wX : w ≤ X + 4*M := by omega
  have Blt : B < 4*Q*(X+1) := by rw [hX]; exact Nat.lt_mul_div_succ B Q4
  have BQX : 4*Q*X ≤ B := by rw [hX]; exact Nat.mul_div_le B (4*Q)
  have low : B < 4*(Q*w) := by
    have h := Nat.mul_le_mul_left (4*Q) Xw
    calc B < 4*Q*(X+1) := Blt
      _ ≤ 4*Q*w := h
      _ = 4*(Q*w) := by ring
  have Qw : Q*w ≤ Q*X + 64*(Q*K) := by
    have h := Nat.mul_le_mul_left Q wX
    calc Q*w ≤ Q*(X+4*M) := h
      _ = Q*X + 64*(Q*K) := by rw [hM]; ring
  have up : 2*(Q*w) ≤ B := by
    have h1 : 4*(Q*X) ≤ B := by
      calc 4*(Q*X) = 4*Q*X := by ring
        _ ≤ B := BQX
    omega
  have Xbig : 512*K ≤ X := by
    rw [hX]; apply (Nat.le_div_iff_mul_le Q4).mpr
    calc 512*K*(4*Q) = 2048*(Q*K) := by ring
      _ ≤ B := hB
  have Twbig : 27*w ≤ T*w := Nat.mul_le_mul_right w hT
  have vbig : 1217 ≤ v := by
    by_contra h
    push_neg at h
    have h2 := Nat.mul_le_mul_left K (show v ≤ 1216 by omega)
    have h3 : 27*(512*K) ≤ 27*w := Nat.mul_le_mul_left 27 (by omega)
    omega
  refine ⟨w, v, wodd, he, unit4, ?_, up, cv, vbig, Av, by omega⟩
  exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)

theorem crt_window (s m B : ℕ) (hs : 1 ≤ s) (hB : 2048*2^(s+(15+3*m)) ≤ B) :
    ∃ w v : ℕ, Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
      3^(s+2)*w+107 = 2^(15+3*m)*v ∧ 1217 ≤ v ∧ (3^(7+2*m)*v)%16 = 15 ∧
      ¬ 196609*(8*(2^s*w)-1) ≤ B ∧ ¬ PhysicalBinaryRank.EarlierSparse B (2^s*w) := by
  have Kbig : 32768 ≤ 2^(15+3*m) :=
    le_trans (by norm_num : 32768 ≤ 2^15) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e4 : 2^(15+3*m) = 4*2^(13+3*m) := by
    rw [show 15+3*m = 2+(13+3*m) by omega, pow_add]; norm_num
  have K4 : 2^(15+3*m) % 4 = 0 := by rw [e4]; omega
  have e16 : 16*2^(15+3*m) = 2^(15+3*m+4) := by rw [pow_add]; ring
  have M3 : (16*2^(15+3*m)) % 3 ≠ 0 := by rw [e16]; exact pow_two_mod_three _
  have cop : Nat.Coprime (3^(s+2)) (16*2^(15+3*m)) := by
    rw [e16]; exact Nat.Coprime.pow _ _ (by norm_num)
  have inv : ∃ t, (3^(s+2)*t) % (16*2^(15+3*m)) = 1 := by
    obtain ⟨M, hM⟩ : ∃ M, M = 16*2^(15+3*m) := ⟨_, rfl⟩
    rw [← hM] at cop ⊢
    have M1 : 1 < M := by omega
    have tot := Nat.ModEq.pow_totient cop
    have tpos : 0 < Nat.totient M :=
      Nat.pos_of_ne_zero (fun h => by rw [Nat.totient_eq_zero] at h; omega)
    refine ⟨(3^(s+2))^(Nat.totient M - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel tpos]
    rw [show (3^(s+2))^(Nat.totient M) % M = 1 % M from tot, Nat.mod_eq_of_lt M1]
  have hB' : 2048*(2^s*2^(15+3*m)) ≤ B := by rwa [← pow_add]
  have T27 : 27 ≤ 3^(s+2) :=
    le_trans (by norm_num : 27 ≤ 3^3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have TY : 3^(s+2) = 9*3^s := by rw [pow_add]; ring
  have Aodd : 3^(7+2*m) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  obtain ⟨w,v,ow,w3,w4,lo,hi,cv,vb,av,f1⟩ :=
    core B (2^s) (2^(15+3*m)) (3^(s+2)) (3^s) (3^(7+2*m)) (by positivity) Kbig K4 TY T27
      Aodd M3 inv hB'
  exact ⟨w,v,ow,w3,w4,lo,hi,cv,vb,av,f1,not_earlier_sparse B s w hs⟩

#print axioms crt_window
#print axioms not_earlier_sparse


open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)

/-- The forced growing sparse tower address at parent B and binary price u. -/
def Forced (B u : ℕ) : Prop :=
  ∃ s m w v : ℕ, 1 ≤ s ∧ u = 2^s*w ∧ 2048*2^(s+(15+3*m)) ≤ B ∧ Odd w ∧ w%3=1 ∧
    (3^s*w)%4=1 ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧ 3^(s+2)*w+107 = 2^(15+3*m)*v ∧
    1217 ≤ v ∧ (3^(7+2*m)*v)%16 = 15

/-- At every parent above the size condition the forced family is nonempty,
and its member is unmarked by both canonical flags. -/
theorem forced_unmarked (s m B : ℕ) (hs : 1 ≤ s) (hB : 2048*2^(s+(15+3*m)) ≤ B) :
    ∃ u, Forced B u ∧ ¬ 196609*(8*u-1) ≤ B ∧ ¬ PhysicalBinaryRank.EarlierSparse B u := by
  obtain ⟨w,v,ow,w3,w4,lo,hi,cv,vb,av,f1,f2⟩ := crt_window s m B hs hB
  exact ⟨2^s*w, ⟨s,m,w,v,hs,rfl,hB,ow,w3,w4,lo,hi,cv,vb,av⟩, f1, f2⟩

/-- The sparse unit test with an extra family F of prices skipped. -/
def SkipTest (F : ℕ → ℕ → Prop) : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B →
      PhysicalBinaryRank.UnitWindow P 2 B
        (fun u => 196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u ∨ F B u)

/-- The supplied meeting input: every skipped comparison holds at its parent. -/
def Paid (F : ℕ → ℕ → Prop) : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B → ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 →
      2*(2^s*w) ≤ B → F B (2^s*w) → PhysicalBinaryRank.Tower P s w

/-- Given the meeting input for F, skipping F leaves a test exactly
equivalent to Collatz (through PhysicalBinaryRank.collatz_iff_sparse_units). -/
theorem collatz_iff_skip (F : ℕ → ℕ → Prop) (paid : Paid F) :
    (∀ n, 0<n → ReachesOne n) ↔ SkipTest F := by
  classical
  rw [PhysicalBinaryRank.collatz_iff_sparse_units]
  constructor
  · intro test P inv B pos live r4 below s w odd unit near fee fresh
    exact test P inv B pos live r4 below s w odd unit near fee
      (fun h => fresh (h.elim Or.inl (fun e => Or.inr (Or.inl e))))
  · intro test P inv B pos live r4 below s w odd unit near fee fresh
    by_cases f : F B (2^s*w)
    · exact paid P inv B pos live r4 below s w odd unit near fee f
    · exact test P inv B pos live r4 below s w odd unit near fee
        (fun h => h.elim (fun c => fresh (Or.inl c))
          (fun h' => h'.elim (fun e => fresh (Or.inr e)) f))

/-- The instance for the forced growing sparse tower family. -/
theorem collatz_iff_forced_skip (paid : Paid Forced) :
    (∀ n, 0<n → ReachesOne n) ↔ SkipTest Forced :=
  collatz_iff_skip Forced paid

#print axioms forced_unmarked
#print axioms collatz_iff_skip
#print axioms collatz_iff_forced_skip

end CollatzConjecture.SparseTowerCRTWindow
