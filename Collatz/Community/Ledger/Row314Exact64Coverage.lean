import Collatz.Community.Ledger.Row314Exact64Leaves0
import Collatz.Community.Ledger.Row314Exact64Leaves1
import Collatz.Community.Ledger.Row314Exact64Leaves2
import Collatz.Community.Ledger.Row314Exact64Leaves3
import Collatz.Community.Ledger.Row314Exact64Leaves4
import Collatz.Community.Ledger.Row314Exact64Leaves5
namespace CollatzConjecture.Row314Exact64Finite
private theorem cell97101x131072 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (97101+131072*u) i := by
  by_cases e : u%2=0
  · have eqn : (97101+131072*u)=(97101+262144*(u/2)) := by omega
    rw [eqn]; exact leaf31 (u/2)
  · have eqn : (97101+131072*u)=(228173+262144*(u/2)) := by omega
    rw [eqn]; exact leaf32 (u/2)
private theorem cell31565x65536 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (31565+65536*u) i := by
  by_cases e : u%2=0
  · have eqn : (31565+65536*u)=(31565+131072*(u/2)) := by omega
    rw [eqn]; exact leaf24 (u/2)
  · have eqn : (31565+65536*u)=(97101+131072*(u/2)) := by omega
    rw [eqn]; exact cell97101x131072 (u/2)
private theorem cell64333x131072 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (64333+131072*u) i := by
  by_cases e : u%2=0
  · have eqn : (64333+131072*u)=(64333+262144*(u/2)) := by omega
    rw [eqn]; exact leaf25 (u/2)
  · have eqn : (64333+131072*u)=(195405+262144*(u/2)) := by omega
    rw [eqn]; exact leaf33 (u/2)
private theorem cell129869x131072 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (129869+131072*u) i := by
  by_cases e : u%2=0
  · have eqn : (129869+131072*u)=(129869+262144*(u/2)) := by omega
    rw [eqn]; exact leaf34 (u/2)
  · have eqn : (129869+131072*u)=(260941+262144*(u/2)) := by omega
    rw [eqn]; exact leaf35 (u/2)
private theorem cell64333x65536 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (64333+65536*u) i := by
  by_cases e : u%2=0
  · have eqn : (64333+65536*u)=(64333+131072*(u/2)) := by omega
    rw [eqn]; exact cell64333x131072 (u/2)
  · have eqn : (64333+65536*u)=(129869+131072*(u/2)) := by omega
    rw [eqn]; exact cell129869x131072 (u/2)
private theorem cell31565x32768 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (31565+32768*u) i := by
  by_cases e : u%2=0
  · have eqn : (31565+32768*u)=(31565+65536*(u/2)) := by omega
    rw [eqn]; exact cell31565x65536 (u/2)
  · have eqn : (31565+32768*u)=(64333+65536*(u/2)) := by omega
    rw [eqn]; exact cell64333x65536 (u/2)
private theorem cell15181x16384 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (15181+16384*u) i := by
  by_cases e : u%2=0
  · have eqn : (15181+16384*u)=(15181+32768*(u/2)) := by omega
    rw [eqn]; exact leaf23 (u/2)
  · have eqn : (15181+16384*u)=(31565+32768*(u/2)) := by omega
    rw [eqn]; exact cell31565x32768 (u/2)
private theorem cell6989x8192 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (6989+8192*u) i := by
  by_cases e : u%2=0
  · have eqn : (6989+8192*u)=(6989+16384*(u/2)) := by omega
    rw [eqn]; exact leaf22 (u/2)
  · have eqn : (6989+8192*u)=(15181+16384*(u/2)) := by omega
    rw [eqn]; exact cell15181x16384 (u/2)
private theorem cell2893x4096 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2893+4096*u) i := by
  by_cases e : u%2=0
  · have eqn : (2893+4096*u)=(2893+8192*(u/2)) := by omega
    rw [eqn]; exact leaf21 (u/2)
  · have eqn : (2893+4096*u)=(6989+8192*(u/2)) := by omega
    rw [eqn]; exact cell6989x8192 (u/2)
private theorem cell845x2048 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (845+2048*u) i := by
  by_cases e : u%2=0
  · have eqn : (845+2048*u)=(845+4096*(u/2)) := by omega
    rw [eqn]; exact leaf20 (u/2)
  · have eqn : (845+2048*u)=(2893+4096*(u/2)) := by omega
    rw [eqn]; exact cell2893x4096 (u/2)
private theorem cell845x1024 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (845+1024*u) i := by
  by_cases e : u%2=0
  · have eqn : (845+1024*u)=(845+2048*(u/2)) := by omega
    rw [eqn]; exact cell845x2048 (u/2)
  · have eqn : (845+1024*u)=(1869+2048*(u/2)) := by omega
    rw [eqn]; exact leaf26 (u/2)
private theorem cell333x512 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (333+512*u) i := by
  by_cases e : u%2=0
  · have eqn : (333+512*u)=(333+1024*(u/2)) := by omega
    rw [eqn]; exact leaf19 (u/2)
  · have eqn : (333+512*u)=(845+1024*(u/2)) := by omega
    rw [eqn]; exact cell845x1024 (u/2)
private theorem cell77x256 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (77+256*u) i := by
  by_cases e : u%2=0
  · have eqn : (77+256*u)=(77+512*(u/2)) := by omega
    rw [eqn]; exact leaf18 (u/2)
  · have eqn : (77+256*u)=(333+512*(u/2)) := by omega
    rw [eqn]; exact cell333x512 (u/2)
private theorem cell77x128 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (77+128*u) i := by
  by_cases e : u%2=0
  · have eqn : (77+128*u)=(77+256*(u/2)) := by omega
    rw [eqn]; exact cell77x256 (u/2)
  · have eqn : (77+128*u)=(205+256*(u/2)) := by omega
    rw [eqn]; exact leaf27 (u/2)
private theorem cell13x64 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (13+64*u) i := by
  by_cases e : u%2=0
  · have eqn : (13+64*u)=(13+128*(u/2)) := by omega
    rw [eqn]; exact leaf17 (u/2)
  · have eqn : (13+64*u)=(77+128*(u/2)) := by omega
    rw [eqn]; exact cell77x128 (u/2)
private theorem cell13x32 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (13+32*u) i := by
  by_cases e : u%2=0
  · have eqn : (13+32*u)=(13+64*(u/2)) := by omega
    rw [eqn]; exact cell13x64 (u/2)
  · have eqn : (13+32*u)=(45+64*(u/2)) := by omega
    rw [eqn]; exact leaf28 (u/2)
private theorem cell29x32 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (29+32*u) i := by
  by_cases e : u%2=0
  · have eqn : (29+32*u)=(29+64*(u/2)) := by omega
    rw [eqn]; exact leaf29 (u/2)
  · have eqn : (29+32*u)=(61+64*(u/2)) := by omega
    rw [eqn]; exact leaf30 (u/2)
private theorem cell13x16 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (13+16*u) i := by
  by_cases e : u%2=0
  · have eqn : (13+16*u)=(13+32*(u/2)) := by omega
    rw [eqn]; exact cell13x32 (u/2)
  · have eqn : (13+16*u)=(29+32*(u/2)) := by omega
    rw [eqn]; exact cell29x32 (u/2)
private theorem cell5x8 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (5+8*u) i := by
  by_cases e : u%2=0
  · have eqn : (5+8*u)=(5+16*(u/2)) := by omega
    rw [eqn]; exact leaf16 (u/2)
  · have eqn : (5+8*u)=(13+16*(u/2)) := by omega
    rw [eqn]; exact cell13x16 (u/2)
private theorem cell1x4 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (1+4*u) i := by
  by_cases e : u%2=0
  · have eqn : (1+4*u)=(1+8*(u/2)) := by omega
    rw [eqn]; exact leaf15 (u/2)
  · have eqn : (1+4*u)=(5+8*(u/2)) := by omega
    rw [eqn]; exact cell5x8 (u/2)
private theorem cell514x1024 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (514+1024*u) i := by
  by_cases e : u%2=0
  · have eqn : (514+1024*u)=(514+2048*(u/2)) := by omega
    rw [eqn]; exact leaf1 (u/2)
  · have eqn : (514+1024*u)=(1538+2048*(u/2)) := by omega
    rw [eqn]; exact leaf2 (u/2)
private theorem cell2x512 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+512*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+512*u)=(2+1024*(u/2)) := by omega
    rw [eqn]; exact leaf0 (u/2)
  · have eqn : (2+512*u)=(514+1024*(u/2)) := by omega
    rw [eqn]; exact cell514x1024 (u/2)
private theorem cell2x256 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+256*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+256*u)=(2+512*(u/2)) := by omega
    rw [eqn]; exact cell2x512 (u/2)
  · have eqn : (2+256*u)=(258+512*(u/2)) := by omega
    rw [eqn]; exact leaf3 (u/2)
private theorem cell2x128 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+128*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+128*u)=(2+256*(u/2)) := by omega
    rw [eqn]; exact cell2x256 (u/2)
  · have eqn : (2+128*u)=(130+256*(u/2)) := by omega
    rw [eqn]; exact leaf4 (u/2)
private theorem cell2x64 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+64*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+64*u)=(2+128*(u/2)) := by omega
    rw [eqn]; exact cell2x128 (u/2)
  · have eqn : (2+64*u)=(66+128*(u/2)) := by omega
    rw [eqn]; exact leaf5 (u/2)
private theorem cell226x2048 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (226+2048*u) i := by
  by_cases e : u%2=0
  · have eqn : (226+2048*u)=(226+4096*(u/2)) := by omega
    rw [eqn]; exact leaf8 (u/2)
  · have eqn : (226+2048*u)=(2274+4096*(u/2)) := by omega
    rw [eqn]; exact leaf9 (u/2)
private theorem cell226x1024 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (226+1024*u) i := by
  by_cases e : u%2=0
  · have eqn : (226+1024*u)=(226+2048*(u/2)) := by omega
    rw [eqn]; exact cell226x2048 (u/2)
  · have eqn : (226+1024*u)=(1250+2048*(u/2)) := by omega
    rw [eqn]; exact leaf10 (u/2)
private theorem cell226x512 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (226+512*u) i := by
  by_cases e : u%2=0
  · have eqn : (226+512*u)=(226+1024*(u/2)) := by omega
    rw [eqn]; exact cell226x1024 (u/2)
  · have eqn : (226+512*u)=(738+1024*(u/2)) := by omega
    rw [eqn]; exact leaf11 (u/2)
private theorem cell226x256 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (226+256*u) i := by
  by_cases e : u%2=0
  · have eqn : (226+256*u)=(226+512*(u/2)) := by omega
    rw [eqn]; exact cell226x512 (u/2)
  · have eqn : (226+256*u)=(482+512*(u/2)) := by omega
    rw [eqn]; exact leaf12 (u/2)
private theorem cell98x128 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (98+128*u) i := by
  by_cases e : u%2=0
  · have eqn : (98+128*u)=(98+256*(u/2)) := by omega
    rw [eqn]; exact leaf7 (u/2)
  · have eqn : (98+128*u)=(226+256*(u/2)) := by omega
    rw [eqn]; exact cell226x256 (u/2)
private theorem cell34x64 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (34+64*u) i := by
  by_cases e : u%2=0
  · have eqn : (34+64*u)=(34+128*(u/2)) := by omega
    rw [eqn]; exact leaf6 (u/2)
  · have eqn : (34+64*u)=(98+128*(u/2)) := by omega
    rw [eqn]; exact cell98x128 (u/2)
private theorem cell2x32 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+32*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+32*u)=(2+64*(u/2)) := by omega
    rw [eqn]; exact cell2x64 (u/2)
  · have eqn : (2+32*u)=(34+64*(u/2)) := by omega
    rw [eqn]; exact cell34x64 (u/2)
private theorem cell2x16 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+16*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+16*u)=(2+32*(u/2)) := by omega
    rw [eqn]; exact cell2x32 (u/2)
  · have eqn : (2+16*u)=(18+32*(u/2)) := by omega
    rw [eqn]; exact leaf13 (u/2)
private theorem cell2x8 (u : ℕ) : ∃ i : ℕ, i<32 ∧ aligned (2+8*u) i := by
  by_cases e : u%2=0
  · have eqn : (2+8*u)=(2+16*(u/2)) := by omega
    rw [eqn]; exact cell2x16 (u/2)
  · have eqn : (2+8*u)=(10+16*(u/2)) := by omega
    rw [eqn]; exact leaf14 (u/2)

theorem covered (t : ℕ) (phase : t%4=1 ∨ t%8=2) : ∃ i : ℕ, i<32 ∧ aligned t i := by
  rcases phase with e | e
  · have eqn : t=1+4*(t/4) := by omega
    exact (congrArg (fun x => ∃ i : ℕ, i<32 ∧ aligned x i) eqn).mpr (cell1x4 (t/4))
  · have eqn : t=2+8*(t/8) := by omega
    exact (congrArg (fun x => ∃ i : ℕ, i<32 ∧ aligned x i) eqn).mpr (cell2x8 (t/8))
#print axioms covered
end CollatzConjecture.Row314Exact64Finite
