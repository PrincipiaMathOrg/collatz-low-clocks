import Collatz.Community.Ledger.TriplingSpectrumHostTests
import Collatz.Community.Ledger.TriplingSpectrumPhaseGaps
import Collatz.Community.Ledger.TriplingSpectrumPhysicalCRT
import Collatz.Community.Ledger.TriplingSpectrumTerminalSieve
import Collatz.Community.Ledger.TriplingSpectrumBinaryShell
import Collatz.Community.Ledger.TriplingSpectrumFundedStep

/-! Native proof of the complete physical finite-path result proposed by
@edwinhou (findings n-9fd023db9e), using the hosted Step and forward tests. -/
namespace CollatzConjecture.TriplingSpectrumAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Function TriplingSparseBranchingTower TriplingForwardEndpointResidual
open private path_mono from Collatz.Community.Ledger.TriplingSpectrumPhaseGaps

theorem original_sparse_physical_paths (r n : ℕ) (f : ℕ → ℕ) (hr : 3 ≤ r)
    (ok : ∀ i<n, Choice (path (2*3^r-14) f i) (f i)) :
    ∃ k>r, let B := 10+144*k; let b := 2*3^r-14
      TriplingMersenneSupport.S B ∧ ¬good k ∧ ¬forwardTest B (9*B-1) ∧ ¬wordTest (6*B-1) ∧
      (0 < shortcutStep^[81] B ∧ 196609*shortcutStep^[81] B < B) ∧
      (∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → OneFamilyBoundedRank.Step P k) ∧
      (∀ a, Affordable B a ↔ ∃ i≤n, a=path b f i) ∧
      (∀ i≤n, ∀ H, Funded B (path b f i) H ↔ minHeight (path b f i) ≤ H ∧ H ≤ 2*(path b f i)+34) := by
  let b := 2*3^r-14
  let d := path b f n
  let s := 2*d+43
  have base := Nat.pow_le_pow_right (by decide : 0<3) hr
  have seed : b+14=2*3^r := by dsimp [b]; omega
  have rising : b ≤ d := path_mono (b:=b) f 0 (Nat.zero_le n)
  have large : 40 ≤ d := by omega
  obtain ⟨gd,mod⟩ := terminal_data f hr seed ok
  obtain ⟨k,low,high,bin,ter⟩ := physical_crt s (phaseShift d) (compatible_terminal mod)
  have won : r<k := by
    have fromSeed := Nat.lt_pow_self (n:=r) (by decide : 1<3)
    have power := Nat.lt_pow_self (n:=4*s+128) (by decide : 1<2)
    have bottom := (Nat.le_mul_of_pos_right _ (by positivity : 0<3^s)).trans low
    have rs : r < s := by dsimp only [s]; omega
    exact lt_of_lt_of_le ((show r<4*s+128 by omega).trans power) bottom
  let B := 10+144*k
  have bp : 0<B := Nat.add_pos_left (by decide : 0<10) _
  obtain ⟨shell,bits,log⟩ := physical_size large (show s=2*d+43 from rfl) low high
  have phase := terminal_phase (Z:=6*B-1) (d:=d) (show s=2*d+43 from rfl) ter
  have nob := shell_blocks_legacy (B:=B) (show s=2*d+43 from rfl) gd ter bp log
  have spec := complete_paid_spectrum f hr seed ok phase shell bits
  obtain ⟨sparse,off⟩ := binary_shell_on_first_request s k (Nat.zero_lt_of_lt won) bin high
  have threshold : 2^81 ∣ 27*B+2 := by
    have sub := (Nat.pow_dvd_pow 2 (by omega : 81≤4*s+128)).trans bin
    rw [show 27*B+2=16*(17+243*k) by dsimp [B]; omega]
    exact dvd_mul_of_dvd_right sub 16
  obtain ⟨H,fuel⟩ := (spec d).mpr ⟨n,le_rfl,rfl⟩
  obtain ⟨lower,step⟩ := funded_original_step k d H threshold fuel
  have old : ¬good k := by
    change ¬ ((forwardTest B B ∨ wordTest B) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1)))
    exact fun hit => hit.2.elim off nob
  exact ⟨k,won,sparse,old,off,nob,lower,step,spec,fun i hi H => path_height_spectra f phase shell nob i hi H⟩

#print axioms original_sparse_physical_paths

/-- A finite admissible input gives precisely n+1 distinct path nodes. -/
theorem path_cardinality_of_prefix {b n : ℕ} (f : ℕ → ℕ)
    (ok : ∀ i<n, Choice (path b f i) (f i)) :
    ((Finset.range (n+1)).image (path b f)).card = n+1 := by
  obtain ⟨g,allowed,nodes,_⟩ := extend_finite_ticks f ok
  have strong : StrictMono (path b g) := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_add_of_pos_right (Nat.mul_pos (allowed i).1
      (by unfold TriplingSparseExponentTower.stride; positivity))
  have same : (Finset.range (n+1)).image (path b f) = (Finset.range (n+1)).image (path b g) :=
    Finset.image_congr fun i hi => (nodes i (by simpa using hi)).symm
  rw [same,Finset.card_image_of_injective _ strong.injective,Finset.card_range]

/-- Equal terminals determine both finite admissible prefixes. -/
theorem decode_finite_prefixes {b c n : ℕ} {f g : ℕ → ℕ}
    (left : ∀ i<n, Choice (path b f i) (f i)) (right : ∀ i<n, Choice (path c g i) (g i))
    (terminal : path b f n = path c g n) : b=c ∧ ∀ i<n, f i=g i := by
  obtain ⟨F,hF,nF,tF⟩ := extend_finite_ticks f left
  obtain ⟨G,hG,nG,tG⟩ := extend_finite_ticks g right
  obtain ⟨seeds,ticks⟩ := decode_full_path hF hG
    ((nF n le_rfl).trans (terminal.trans (nG n le_rfl).symm))
  exact ⟨seeds,fun i hi => (tF i hi).symm.trans ((ticks i hi).trans (tG i hi))⟩

#print axioms path_cardinality_of_prefix
#print axioms decode_finite_prefixes

end CollatzConjecture.TriplingSpectrumAudit
