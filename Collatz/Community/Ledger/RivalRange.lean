import Collatz.Community.Ledger.RivalBinaryRoots
import Collatz.Community.Ledger.RivalSuffix

/-! Complete interval of clocks. Feed the surviving binary classes
directly to RivalSuffix.short without a hypothesis on n after h. -/
namespace CollatzConjecture.RivalRange
open Function CommonContinuation ExactArrival EndpointNeighbor TwoNeighborWinners
open RivalResidues RivalSuffix LiftedRivalWitness ParityGainSum
open private sound from Collatz.Community.Ledger.RivalResidues
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000
noncomputable section

private theorem four : ∀ i : Fin 34, checked (fun _ => false) 4 i.val = true := by decide +kernel
private theorem eight : ∀ i : Fin 68, checked (fun _ => false) 8 i.val = true := by decide +kernel
private theorem twelve : ∀ i : Fin 86, checked (fun _ => false) 12 i.val = true := by decide +kernel

theorem window {n m j h : ℕ} (hn : 2^20≤n) (hm : n < m) (hh : 2≤h) (hu : h≤85)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    (m=n+4 ∧ 34≤h ∧ (n%9=3 ∨ n%9=6)) ∨
    (m=n+8 ∧ 68≤h ∧ (n%9=1 ∨ n%9=7)) := by
  by_contra hno
  rcases classify hn hh (by omega : h≤101) he hw with h0|h0|⟨hne,hj,_,ng,mg,_⟩
  · omega
  · omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  have hc : checked (fun _ => false) d h = true := by
    unfold Neighbor at hne
    rcases (show (d=4 ∧ h≤33) ∨ (d=8 ∧ h≤67) ∨ d=12 by omega) with
      ⟨rfl,ht⟩|⟨rfl,ht⟩|rfl
    · exact four ⟨h,by omega⟩
    · exact eight ⟨h,by omega⟩
    · exact twelve ⟨h,by omega⟩
  have l : BinaryRivalCertificate.Path n 0 0 0 n := by constructor <;> simp [shortcutSlope]
  have v : BinaryRivalCertificate.Path (n+d) 0 d 0 n := by constructor <;> simp [shortcutSlope,add_comm]
  exact Bool.false_ne_true (sound n (n+d) h j (fun _ => false) hn hh (by omega) hm he hw
    (safe hn (by omega : h≤101) hm.le he hw)
    (protected_path hw (by omega)) ng (fun i hi => mg i (by omega))
    (i:=0) (r:=h) (z:=0) (by omega) (by decide) (by simp) l v
    (p:=0) (q:=4*d*3^101) (by simp [weight]) (by simp [weight] <;> ring_nf <;> simp) hc)

def q35 (r : ℕ) : ℕ :=
  if r=1836153851 then 4 else if r=27605957627 then 5 else
  if r=1483832315 ∨ r=9757720571 ∨ r=14368734203 ∨ r=22642622459 then 2 else 10

def atRoot (h r q : ℕ) : Bool :=
  decide ((run h r).1*(run h (r+4)).2 = (run h r).2*((run h (r+4)).1+q))

theorem from_root {n h q : ℕ} (hc : atRoot h (n%2^h) q = true) :
    Allow q n (n+4) h := by
  unfold atRoot at hc
  have ht := of_decide_eq_true hc
  rw [run_eq,run_eq] at ht
  have hy := (lift_allow q (n%2^h) 4 h (n/2^h)).mpr (le_of_eq ht)
  rwa [Nat.mod_add_div] at hy

theorem at34 {n m j s : ℕ} (hn : 2^20≤n) (hm : n < m) (hs : 34+s≤256)
    (he : shortcutStep^[34] n = shortcutStep^[j] m) (hw : Wins m j) :
    m=n+4 ∧ n%2^34=1836153851 ∧ Fits 2 s (shortcutStep^[34] m % 2^s) := by
  have hv := window (h:=34) hn hm (by decide) (by decide) he hw
  have hd : m=n+4 := by omega
  have hr := only34 hn hm he hw
  refine ⟨hd,hr,RivalSuffix.short hn (by omega) (by omega) hm he hw ?_ hs⟩
  rw [hd]
  apply from_root
  rw [hr]
  decide +kernel

private theorem table35 : roots35.all (fun r => atRoot 35 r (q35 r)) = true := by decide +kernel

theorem at35 {n m j s : ℕ} (hn : 2^20≤n) (hm : n < m) (hs : 35+s≤256)
    (he : shortcutStep^[35] n = shortcutStep^[j] m) (hw : Wins m j) :
    m=n+4 ∧ n%2^35 ∈ roots35 ∧ Fits (q35 (n%2^35)) s (shortcutStep^[35] m % 2^s) := by
  have hv := window (h:=35) hn hm (by decide) (by decide) he hw
  have hd : m=n+4 := by omega
  have hr := only35 hn hm he hw
  refine ⟨hd,hr,RivalSuffix.short hn (by omega) (by omega) hm he hw ?_ hs⟩
  rw [hd]
  exact from_root (List.all_eq_true.mp table35 _ hr)

#print axioms window
#print axioms at34
#print axioms at35
end
end CollatzConjecture.RivalRange
