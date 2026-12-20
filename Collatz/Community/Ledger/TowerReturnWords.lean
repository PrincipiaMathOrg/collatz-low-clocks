import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

namespace CollatzConjecture.TowerReturnWords
open Function FullHorizonOccupancy

/-- Both arms remain distinct at every earlier synchronized clock. -/
structure Segment (x y j a b : ℕ) : Prop where
  left : shortcutStep^[j] x=a
  right : shortcutStep^[j] y=b
  distinct : ∀ i<j, shortcutStep^[i] x≠shortcutStep^[i] y

theorem Segment.append {x y j a b l c d : ℕ} (first : Segment x y j a b)
    (last : Segment a b l c d) : Segment x y (j+l) c d := by
  have left (s : ℕ) : shortcutStep^[j+s] x = shortcutStep^[s] a := by
    rw [add_comm,iterate_add_apply,first.left]
  have right (s : ℕ) : shortcutStep^[j+s] y = shortcutStep^[s] b := by
    rw [add_comm,iterate_add_apply,first.right]
  refine ⟨(left l).trans last.left,(right l).trans last.right,?_⟩
  intro i hi
  by_cases small : i<j
  · exact first.distinct i small
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
  rw [left,right]
  exact last.distinct s (by omega)

private theorem lifted (n d j t : ℕ) (h : 2^j ∣ d) :
    shortcutStep^[j] (n+d*t)=shortcutStep^[j] n+(shortcutSlope j n*(d/2^j))*t := by
  have eq : n+d*t=n+2^j*((d/2^j)*t) := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' h]
  rw [eq,shortcutIterate_add_pow,Nat.mul_assoc]

theorem entry (t : ℕ) : Segment (840+1024*t) (2522+3072*t) 10 (202+243*t) (200+243*t) := by
  have a0 : shortcutStep^[0] (840+1024*t)=840+1024*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a1 : shortcutStep^[1] (840+1024*t)=420+512*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a2 : shortcutStep^[2] (840+1024*t)=210+256*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a3 : shortcutStep^[3] (840+1024*t)=105+128*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a4 : shortcutStep^[4] (840+1024*t)=158+192*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a5 : shortcutStep^[5] (840+1024*t)=79+96*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a6 : shortcutStep^[6] (840+1024*t)=119+144*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a7 : shortcutStep^[7] (840+1024*t)=179+216*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a8 : shortcutStep^[8] (840+1024*t)=269+324*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a9 : shortcutStep^[9] (840+1024*t)=404+486*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a10 : shortcutStep^[10] (840+1024*t)=202+243*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b0 : shortcutStep^[0] (2522+3072*t)=2522+3072*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b1 : shortcutStep^[1] (2522+3072*t)=1261+1536*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b2 : shortcutStep^[2] (2522+3072*t)=1892+2304*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b3 : shortcutStep^[3] (2522+3072*t)=946+1152*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b4 : shortcutStep^[4] (2522+3072*t)=473+576*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b5 : shortcutStep^[5] (2522+3072*t)=710+864*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b6 : shortcutStep^[6] (2522+3072*t)=355+432*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b7 : shortcutStep^[7] (2522+3072*t)=533+648*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b8 : shortcutStep^[8] (2522+3072*t)=800+972*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b9 : shortcutStep^[9] (2522+3072*t)=400+486*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b10 : shortcutStep^[10] (2522+3072*t)=200+243*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  refine ⟨a10,b10,?_⟩
  intro i hi
  interval_cases i
  · rw [a0,b0];omega
  · rw [a1,b1];omega
  · rw [a2,b2];omega
  · rw [a3,b3];omega
  · rw [a4,b4];omega
  · rw [a5,b5];omega
  · rw [a6,b6];omega
  · rw [a7,b7];omega
  · rw [a8,b8];omega
  · rw [a9,b9];omega
theorem short (t : ℕ) : Segment (3+8*t) (1+8*t) 3 (4+9*t) (2+9*t) := by
  have a0 : shortcutStep^[0] (3+8*t)=3+8*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a1 : shortcutStep^[1] (3+8*t)=5+12*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a2 : shortcutStep^[2] (3+8*t)=8+18*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a3 : shortcutStep^[3] (3+8*t)=4+9*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b0 : shortcutStep^[0] (1+8*t)=1+8*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b1 : shortcutStep^[1] (1+8*t)=2+12*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b2 : shortcutStep^[2] (1+8*t)=1+6*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b3 : shortcutStep^[3] (1+8*t)=2+9*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  refine ⟨a3,b3,?_⟩
  intro i hi
  interval_cases i
  · rw [a0,b0];omega
  · rw [a1,b1];omega
  · rw [a2,b2];omega
theorem long (t : ℕ) : Segment (25+32*t) (23+32*t) 5 (22+27*t) (20+27*t) := by
  have a0 : shortcutStep^[0] (25+32*t)=25+32*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a1 : shortcutStep^[1] (25+32*t)=38+48*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a2 : shortcutStep^[2] (25+32*t)=19+24*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a3 : shortcutStep^[3] (25+32*t)=29+36*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a4 : shortcutStep^[4] (25+32*t)=44+54*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a5 : shortcutStep^[5] (25+32*t)=22+27*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b0 : shortcutStep^[0] (23+32*t)=23+32*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b1 : shortcutStep^[1] (23+32*t)=35+48*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b2 : shortcutStep^[2] (23+32*t)=53+72*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b3 : shortcutStep^[3] (23+32*t)=80+108*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b4 : shortcutStep^[4] (23+32*t)=40+54*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b5 : shortcutStep^[5] (23+32*t)=20+27*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  refine ⟨a5,b5,?_⟩
  intro i hi
  interval_cases i
  · rw [a0,b0];omega
  · rw [a1,b1];omega
  · rw [a2,b2];omega
  · rw [a3,b3];omega
  · rw [a4,b4];omega
theorem exitPair (t : ℕ) : Segment (10+16*t) (8+16*t) 4 (2+3*t) (2+3*t) := by
  have a0 : shortcutStep^[0] (10+16*t)=10+16*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a1 : shortcutStep^[1] (10+16*t)=5+8*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a2 : shortcutStep^[2] (10+16*t)=8+12*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a3 : shortcutStep^[3] (10+16*t)=4+6*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have a4 : shortcutStep^[4] (10+16*t)=2+3*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b0 : shortcutStep^[0] (8+16*t)=8+16*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b1 : shortcutStep^[1] (8+16*t)=4+8*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b2 : shortcutStep^[2] (8+16*t)=2+4*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b3 : shortcutStep^[3] (8+16*t)=1+2*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  have b4 : shortcutStep^[4] (8+16*t)=2+3*t := by
    rw [lifted _ _ _ _ (by decide)]
    exact congrArg₂ (·+·) (by decide) (congrArg (·*t) (by decide))
  refine ⟨a4,b4,?_⟩
  intro i hi
  interval_cases i
  · rw [a0,b0];omega
  · rw [a1,b1];omega
  · rw [a2,b2];omega
  · rw [a3,b3];omega

def clocks : List Bool → ℕ
  | [] => 4
  | false :: w => 3+clocks w
  | true :: w => 5+clocks w

/-- The parameter is the larger of the two current ordinary states. -/
inductive Replay : List Bool → ℕ → ℕ → Prop where
  | stop (t : ℕ) : Replay [] (10+16*t) (2+3*t)
  | short {w t z} : Replay w (4+9*t) z → Replay (false::w) (3+8*t) z
  | long {w t z} : Replay w (22+27*t) z → Replay (true::w) (25+32*t) z

theorem replay {w x z} (ok : Replay w x z) : Segment x (x-2) (clocks w) z z := by
  induction ok with
  | stop t =>
    simpa only [clocks,show 10+16*t-2=8+16*t by omega] using exitPair t
  | @short w t z _ ih =>
    rw [show 4+9*t-2=2+9*t by omega] at ih
    simpa only [clocks,show 3+8*t-2=1+8*t by omega] using (short t).append ih
  | @long w t z _ ih =>
    rw [show 22+27*t-2=20+27*t by omega] at ih
    simpa only [clocks,show 25+32*t-2=23+32*t by omega] using (long t).append ih

/-- All the words give direct meetings at the original tower endpoints. -/
theorem exact {w t z} (ok : Replay w (202+243*t) z) :
    Segment ((841+1024*t)-1) (3*(841+1024*t)-1) (10+clocks w) z z := by
  have h:=replay ok
  rw [show 202+243*t-2=200+243*t by omega] at h
  simpa only [show 841+1024*t-1=840+1024*t by omega,
    show 3*(841+1024*t)-1=2522+3072*t by omega] using (entry t).append h

#print axioms exact
#print axioms replay
end CollatzConjecture.TowerReturnWords
