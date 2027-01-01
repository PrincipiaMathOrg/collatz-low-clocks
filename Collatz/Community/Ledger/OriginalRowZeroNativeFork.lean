import Collatz.Community.Ledger.HalfCompanionAtTime
import Collatz.Community.Ledger.TauRankReduction
import Collatz.Community.Ledger.OriginalWideSourceRankHorizon

/-! # The half-companion callback on an owned row-zero source

Fable identified the time-four specialization on the native row.
The ordinary merger uses the previously published half-companion switch in
HalfCompanionAtTime.
The opposite branch has explicit, unequal endpoints at the displayed
clocks. At time seven the published wide progression takes the merging
branch, and the entire paper request table assigns its source to row zero.
-/
namespace CollatzConjecture.OriginalRowZeroNativeFork

open Function TriplingOneFamilySparseRequests TriplingAffineRoute LeastLiveSourceRank
local notation "T" => shortcutStep

/-- The time-four observation on the whole native progression. -/
theorem entry (k : ℕ) : T^[4] (4*(10+144*k)-1)=67+972*k := by
  rw [show 4*(10+144*k)-1=39+2^4*(36*k) by omega, shortcutIterate_add_pow,
    show T^[4] 39=67 by decide, show shortcutSlope 4 39=27 by decide]
  omega

private theorem forms {k g w : ℕ} (row : 243*k+17=2^g*w) :
    T^[4] (4*(10+144*k)-1)=2^((g+1)+1)*w-1 ∧ 33+486*k=2^(g+1)*w-1 := by
  have one : 2^(g+1)*w=2*(243*k+17) := by rw [row,pow_succ]; ring
  have two : 2^((g+1)+1)*w=2*(2^(g+1)*w) := by rw [pow_succ]; ring
  rw [entry]
  omega

/-- The smaller time-four partner has the original source as an ordinary
merger at precisely the two clocks proposed by Fable on phase three. -/
theorem native_clock {k g w : ℕ} (row : 243*k+17=2^g*w) (wp : 0<w)
    (phase : 3^(g+1)*w%4=3) :
    T^[g+3] (33+486*k)=T^[g+8] (4*(10+144*k)-1) := by
  obtain ⟨at4,partner⟩:=forms row
  have hit:=HalfCompanion.halfCompanion_clocks _ 4 (g+1) w wp phase at4
  rw [partner,show g+3=2+(g+1) by omega,show g+8=4+3+(g+1) by omega]
  exact hit.symm

/-- On phase one the same two trajectories end at z and 9z+2. -/
theorem opposite_clocks {k g w : ℕ} (row : 243*k+17=2^g*w) (wp : 0<w)
    (phase : 3^(g+1)*w%4=1) :
    let z:=3^(g+1)*w/4
    T^[g+3] (33+486*k)=z ∧ T^[g+8] (4*(10+144*k)-1)=9*z+2 := by
  obtain ⟨at4,partner⟩:=forms row
  obtain ⟨large,small⟩:=allOddExitTwo_endpoints wp phase
  constructor
  · rw [partner,show g+3=2+(g+1) by omega]
    exact small
  · rw [show g+8=(3+(g+1))+4 by omega,iterate_add_apply,at4]
    exact large

/-- An odd cofactor makes the two proposed endpoints equal exactly on phase three. -/
theorem native_iff {k g w : ℕ} (row : 243*k+17=2^g*w) (odd : Odd w) :
    T^[g+3] (33+486*k)=T^[g+8] (4*(10+144*k)-1) ↔ 3^(g+1)*w%4=3 := by
  have wp : 0<w := by have := Nat.odd_iff.mp odd; omega
  refine ⟨fun hit=>?_,native_clock row wp⟩
  have odd_power : Odd (3^(g+1) : ℕ) := (show Odd (3:ℕ) by decide).pow
  have par:=Nat.odd_iff.mp (odd_power.mul odd)
  by_contra bad
  obtain ⟨small,large⟩:=opposite_clocks row wp (by omega)
  omega

/-- An owned native source turns the ordinary merger into Step at the
least-live-source rank. The generic rank theorem only needs a lower bound on tau. -/
theorem native_step {fuel : ℕ→ℕ} {rays : List RequestRay} {K k g w : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (T x))
    (row : 243*k+17=2^g*w) (wp : 0<w) (phase : 3^(g+1)*w%4=3)
    (s : sparse fuel rays (10+144*k)=true) (owned : 4*(10+144*k)-1 ≤ tau fuel rays (10+144*k))
    (below : TriplingAgreementBelowWith (TauRankReduction.Vtau fuel rays) P (10+144*k)) :
    Q P (10+144*k) :=
  TauRankReduction.step_tau_meeting raw bounds inv (by omega) s (by omega) (by omega) owned below
    (native_clock row wp phase).symm

private def bits (n : ℕ) : Prop :=
  n%256=170 ∨ n%256=26 ∨ n%256=58 ∨ n%256=42

private theorem read_first : ∀ i : Fin 16, bits (10+144*i.val) → (243*i.val+17)%16≠0 := by
  unfold bits
  decide +kernel

private theorem read_phase : ∀ i : Fin 16, ∀ j : Fin 4, ∀ u : Fin 16,
    bits (10+144*i.val) → u.val%2=1 → (243*i.val+17)%16=(2^j.val*u.val)%16 →
    (3^(j.val+1)*u.val)%4=1 := by
  unfold bits
  decide +kernel

/-- The four fixed binary profiles of the primitive labels and the wide
profile all lie on phase one at time four. -/
theorem opposite_profiles {k g w : ℕ}
    (profile : (10+144*k)%256=170 ∨ (10+144*k)%256=26 ∨
      (10+144*k)%256=58 ∨ (10+144*k)%256=42)
    (row : 243*k+17=2^g*w) (odd : Odd w) : 3^(g+1)*w%4=1 := by
  let i : Fin 16 := ⟨k%16,Nat.mod_lt _ (by decide)⟩
  let u : Fin 16 := ⟨w%16,Nat.mod_lt _ (by decide)⟩
  have kr : i.val ≡ k [MOD 16] := by simp [i,Nat.ModEq]
  have wr : w ≡ u.val [MOD 16] := by simp [u,Nat.ModEq]
  have bits_i : bits (10+144*i.val) := by
    have dst : 10+144*k=10+144*i.val+256*(9*(k/16)) := by
      have eqn:=Nat.mod_add_div k 16
      dsimp [i]
      omega
    rw [dst,Nat.add_mul_mod_self_left] at profile
    exact profile
  have path := (kr.mul_left 243).add_right 17
  rw [row] at path
  have eqn := path.trans (wr.mul_left (2^g))
  have bound : g<4 := by
    by_contra! far
    have div : 16∣2^g*u.val := (pow_dvd_pow (2:ℕ) far).mul_right _
    exact read_first i bits_i (eqn.trans (Nat.modEq_zero_iff_dvd.mpr div))
  have uodd : u.val%2=1 := Eq.trans ((wr.of_dvd (by decide : 2∣16)).symm : u.val%2=w%2) (Nat.odd_iff.mp odd)
  have out:=read_phase i ⟨g,bound⟩ u bits_i uodd eqn
  exact Eq.trans ((wr.of_dvd (by decide : 4∣16)).mul_left (3^(g+1)) :
    (3^(g+1)*w)%4=(3^(g+1)*u.val)%4) out

/-- The dyadic origins of B, C, D, E allow all higher bits to vary. -/
theorem primitive_profiles (v₁ v₂ v₃ v₄ : ℕ) :
    (632988715690+2^45*v₁)%256=170 ∧ (592757608474+2^56*v₂)%256=26 ∧
    (555083485210+2^67*v₃)%256=26 ∧ (17460910603394527128542522+2^86*v₄)%256=58 := by
  norm_num [Nat.add_mod,Nat.mul_mod]

theorem wide_profile {B : ℕ} (h : OriginalPrimitiveRankOwnership.Wide B) : B%256=42 :=
  h.of_dvd (by decide +kernel : 256∣26873856)

open WidePaidProgression
open TriplingMersenneSupport (S paperRequests)

private theorem offsets {m : ℕ} (hm : 1 ≤ m) :
    (1000*m-1)+1=1000*m ∧ 1000*m-1=20+(1000*m-21) ∧
    1000*m+1=2+(1000*m-1) ∧ 1000*m+9=7+3+(1000*m-1) := by omega

private theorem mass_positive {a w j : ℕ} (row : a*w=77+2187*j) : 0<w := by
  by_contra! bad
  have zero : w=0 := by omega
  rw [zero,Nat.mul_zero] at row
  omega

private theorem wide_sizes {v j : ℕ} (row : 2*v=77+2187*j) :
    10+288*j<v-1 ∧ v-1<4*(10+288*j)-1 := by omega

private theorem wide_source (j : ℕ) : 4*(10+288*j)-1=39+1152*j := by omega

private theorem wide_entry (j : ℕ) : T^[7] (4*(10+288*j)-1)=77+2187*j-1 := by
  rw [wide_source,HalfCompanion.seven_prefix]
  omega

/-- The observation at time seven gives a different, positive partner on every
wide phase. It lies above the parent and below its native source. -/
theorem wide_partner {m w : ℕ} (hm : 1 ≤ m) (ph : Phase m w) :
    let B:=parent m w
    let p:=2^(1000*m-1)*w-1
    B<p ∧ p<4*B-1 ∧ T^[1000*m+1] p=T^[1000*m+9] (4*B-1) := by
  let J:=1000*m-1
  obtain ⟨height,fix,left,right⟩:=offsets hm
  have row:=(WidePaidProgression.address hm ph).1
  have half : 2*(2^J*w)=2^(J+1)*w := by rw [pow_succ]; ring
  have double := (half.trans (congrArg (fun z:ℕ=>2^z*w) height)).trans row
  have low : 3^(1000*m-21)*w ≡ 8571 [MOD 4] := ph.1.of_dvd (by decide +kernel)
  have phase : 3^J*w%4=3 := by
    change 3^(1000*m-1)*w%4=3
    rw [fix,pow_add,Nat.mul_assoc]
    exact (low.mul_left (3^20)).trans (by decide +kernel : 3^20*8571 ≡ 3 [MOD 4])
  have at7 : T^[7] (4*parent m w-1)=2^(J+1)*w-1 := by
    rw [show 2^(J+1)*w=77+2187*index m w from (congrArg (fun z:ℕ=>2^z*w) height).trans row]
    exact wide_entry _
  have meet := HalfCompanion.halfCompanion_clocks _ 7 J w (mass_positive row) phase at7
  exact ⟨(wide_sizes double).1,(wide_sizes double).2,left ▸ right ▸ meet.symm⟩

/-- A positive witness above the parent and below its physical source,
with both ordinary clocks fixed by the scale. -/
def WideReceipt (m B : ℕ) : Prop :=
  ∃ w, Phase m w ∧ parent m w=B ∧ B<2^(1000*m-1)*w-1 ∧
    2^(1000*m-1)*w-1<4*B-1 ∧ T^[1000*m+1] (2^(1000*m-1)*w-1)=T^[1000*m+9] (4*B-1)

open WidePaidEnumeration (term count first_spec)

/-- Every member of the actual parent block carries the displayed receipt. -/
theorem of_population {m B : ℕ} (hm : 1 ≤ m)
    (mem : B∈(Finset.range (count m)).image (fun t=>parent m (term m t))) : WideReceipt m B := by
  obtain ⟨t,_,eqn⟩:=Finset.mem_image.mp mem
  have ph : Phase m (term m t) := phase_add (first_spec m).2.2 t
  exact ⟨term m t,ph,eqn,eqn ▸ wide_partner hm ph⟩

/-- The receipt survives every filter of the block. For the historical
residual, instantiate the filter with WidePaidInfinitude.Qualifies. -/
theorem of_miss {m B : ℕ} {qualifies : ℕ→Prop} [DecidablePred qualifies] (hm : 1 ≤ m)
    (mem : B∈((Finset.range (count m)).image (fun t=>parent m (term m t))).filter qualifies) :
    WideReceipt m B :=
  of_population hm (Finset.mem_filter.mp mem).1

/-- An actual sparse wide parent has an unconditional paper-table ownership
certificate. The witness at time seven pays its least-source rank. -/
theorem wide_step {m w K : ℕ} (hm : 1 ≤ m) (ph : Phase m w)
    (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (T x)) (s : S (parent m w))
    (below : TriplingAgreementBelowWith (TauRankReduction.Vtau Nat.size paperRequests) P (parent m w)) :
    Q P (parent m w) := by
  obtain ⟨above,small,meet⟩:=wide_partner hm ph
  have owned:=OriginalPrimitiveRankOwnership.wide_tau_eq (OriginalWideSourceRankHorizon.parent_class hm ph) s
  have pos : 0<parent m w := by unfold WidePaidProgression.parent; omega
  exact TauRankReduction.step_tau_meeting raw bounds inv pos s (pos.trans above) small owned.ge below meet.symm

#print axioms native_iff
#print axioms native_step
#print axioms opposite_profiles
#print axioms wide_partner
#print axioms wide_step
#print axioms of_miss
end CollatzConjecture.OriginalRowZeroNativeFork
