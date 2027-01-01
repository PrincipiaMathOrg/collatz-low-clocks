import Collatz.Community.Ledger.TriplingOneFamily4955SingleFee
import Collatz.Community.Ledger.TriplingBinarySurvivalRays
import Collatz.Community.Ledger.TriplingOneFamilyEvenMergers
import Collatz.Community.Ledger.TriplingOneFamilySourceExcision

namespace CollatzConjecture.TriplingSurvivingSourceTransfer
open Function TriplingBinarySurvivalRays TriplingOneFamilySourceExcision
open TriplingOneFamilyEvenMergers

/-- A source reaching a larger survivor without first dipping is itself a survivor. -/
theorem survives_predecessor {m n h : ℕ}
    (reach : shortcutStep^[h] m = n)
    (safe : ∀ i ≤ h, m ≤ shortcutStep^[i] m)
    (live : Survives n) : Survives m := by
  intro i hi
  by_cases early : i ≤ h
  · exact safe i early
  have mn := safe h le_rfl
  rw [reach] at mn
  have bits : m.size ≤ n.size := Nat.size_le.mpr
    (mn.trans_lt (Nat.size_le.mp (le_refl n.size)))
  have split : i=i-h+h := by omega
  conv_rhs => rw [split,iterate_add_apply,reach]
  exact mn.trans (live (i-h) (by omega))

private theorem iter_eq (d x : ℕ) : iter d x = shortcutStep^[d] x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [iter,ih,TriplingProfile214.stepN_eq,iterate_succ_apply]

private theorem on_ray (i a s k : ℕ) (hs : 2^i ∣ s) :
    shortcutStep^[i] (a+s*k) = iter i a + derivative i a * (s/2^i) * k := by
  have eq : 2^i*(s/2^i) = s := Nat.mul_div_cancel' hs
  calc
    _ = iter i (a+2^i*(s/2^i)*k) := by rw [eq,iter_eq]
    _ = _ := affine_iter i a (s/2^i) k

theorem ray_safe (a s h : ℕ)
    (checks : ∀ i : Fin (h+1), 2^i.val ∣ s ∧ a ≤ iter i.val a ∧
      s ≤ derivative i.val a*(s/2^i.val)) (k i : ℕ) (hi : i ≤ h) :
    a+s*k ≤ shortcutStep^[i] (a+s*k) := by
  obtain ⟨div,base,slope⟩ := checks ⟨i,by omega⟩
  rw [on_ray i a s k div]
  exact Nat.add_le_add base (Nat.mul_le_mul_right k slope)

theorem rows564_196 (z : ℕ) (live : Survives (3391691887+30958682112*z)) :
    Survives (2382093615+21743271936*z) := by
  apply survives_predecessor (n:=3391691887+30958682112*z) (h:=9)
  · rw [on_ray 9 2382093615 21743271936 z (by decide)]
    rfl
  · exact ray_safe _ _ 9 (by decide +kernel) z
  · exact live

/-- The source of the cheaper comparison can be distinct from the one requesting B. -/
theorem funded {P keep : ℕ → Prop} {m n B C h : ℕ}
    (reach : shortcutStep^[h] m = n) (safe : ∀ i ≤ h, m ≤ shortcutStep^[i] m)
    (live : Survives n) (retained : Survives m → keep C)
    (pos : 0<C) (adm : C%9=1) (smaller : C<B)
    (below : TriplingAgreementBelowWith (supportRank keep) P B)
    (physical : Comparison P C → Comparison P B) : Comparison P B := by
  apply physical
  apply below C pos adm
  have k := retained (survives_predecessor reach safe live)
  classical
  by_cases kB : keep B <;> simp [supportRank,k,kB] <;> omega


/-- The earlier source has enough safe iterations left after both paths meet. -/
theorem survives_at_common_vertex {m n j h : ℕ}
    (meet : shortcutStep^[j] m = shortcutStep^[h] n) (mn : m ≤ n)
    (prefix_ok : ∀ i ≤ j, m ≤ shortcutStep^[i] m)
    (horizon : h + m.size ≤ j + n.size) (live : Survives n) : Survives m := by
  intro i hi
  by_cases early : i≤j
  · exact prefix_ok i early
  have sufficient : i-j+h ≤ n.size := by omega
  have larger := live (i-j+h) sufficient
  rw [iterate_add_apply] at larger
  conv_rhs => rw [show i=i-j+j by omega,iterate_add_apply,meet]
  exact mn.trans larger

theorem row13_falls (z : ℕ) : ¬ Survives (144712187175+1320903770112*z) := by
  intro live
  have bits : 8 ≤ (144712187175+1320903770112*z).size := by
    by_contra bad
    have small := Nat.size_le.mp (show (144712187175+1320903770112*z).size ≤ 7 by omega)
    change 144712187175+1320903770112*z < 128 at small
    omega
  have h := live 8 bits
  rw [on_ray 8 144712187175 1320903770112 z (by decide)] at h
  change 144712187175+1320903770112*z ≤ 137363521421+1253826625536*z at h
  omega

/-- The three possible requesters and the cheaper charge are the literal
table incidences. The same implication covers a policy dropping row 4955's
target, since its local same-source implication then holds vacuously. -/
theorem whole4955 {P keep : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (candidates : ∀ n, useAt n (36178046794+330225942528*z) →
      n=144712187175+1320903770112*z ∨ n=3391691887+30958682112*z ∨
      n=119239167+1088391168*z)
    (same_source : useAt (119239167+1088391168*z) (36178046794+330225942528*z) →
      useAt (119239167+1088391168*z) (27133535098+247669456896*z))
    (other_source : useAt (2382093615+21743271936*z) (27133535098+247669456896*z))
    (retained : Needed useAt (fun n => ¬Survives n) (27133535098+247669456896*z) →
      keep (27133535098+247669456896*z))
    (active : Needed useAt (fun n => ¬Survives n) (36178046794+330225942528*z))
    (below : TriplingAgreementBelowWith (supportRank keep) P (36178046794+330225942528*z)) :
    Comparison P (36178046794+330225942528*z) := by
  classical
  obtain ⟨n,hn,use,hl⟩ := active
  have live : Survives n := not_not.mp hl
  have inside : keep (27133535098+247669456896*z) := by
    apply retained
    rcases candidates n use with h | h | h
    · subst n; exact False.elim (row13_falls z live)
    · subst n
      exact ⟨_,by omega,other_source,fun hn => hn (rows564_196 z live)⟩
    · subst n; exact ⟨_,hn,same_source use,fun h => h live⟩
  have cheap : Comparison P (27133535098+247669456896*z) := by
    apply below
    · omega
    · omega
    · by_cases k : keep (36178046794+330225942528*z) <;> simp [supportRank,inside,k] <;> omega
  have e : TriplingAffineRoute.value TriplingOneFamily4955SingleFee.fee (238+2187*z)=27133535098+247669456896*z := by
    simp only [TriplingAffineRoute.value,TriplingOneFamily4955SingleFee.fee]; omega
  have b : TriplingAffineRoute.value TriplingOneFamily4955SingleFee.parent (238+2187*z)=36178046794+330225942528*z := by
    simp only [TriplingAffineRoute.value,TriplingOneFamily4955SingleFee.parent]; omega
  have phys := TriplingOneFamily4955SingleFee.single_fee hp (238+2187*z)
  rw [e,b] at phys
  exact phys cheap

#print axioms survives_at_common_vertex
#print axioms row13_falls
#print axioms whole4955

#print axioms survives_predecessor
#print axioms ray_safe
#print axioms rows564_196
#print axioms funded
end CollatzConjecture.TriplingSurvivingSourceTransfer
