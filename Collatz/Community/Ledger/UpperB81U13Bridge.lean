import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.B8142V12967TwoPaths

/-! The b81_42 upper buyer on v=12967+16384(13+128z).
Signed one-based indices in n-a84e4e2c46: -767,240,1188,791,487.
The final helper from n-f8cbfee1a6 is in the original v coordinate. -/
namespace CollatzConjecture.UpperB81U13Bridge
open NativeUpperPathAPI (Form value upper verify)
open NativeProfileFlow (Ready Supported)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def buyer : Form := ⟨1101525802595171474770,10223359979859933659136,43⟩
def h0 : Form := ⟨2400894829532331853056444466,22282920707136844948184236032,91⟩
def h1 : Form := ⟨76828634545034619315961300018,713053462628379038341895553024,96⟩
def h2 : Form := ⟨691457710905311573841248293426,6417481163655411345077059977216,96⟩
def h3 : Form := ⟨115242951817551928973540329522,1069580193942568557512843329536,95⟩
def h4 : Form := ⟨92298462753290796630289453618,856630328669090857646699839488,82⟩
def h5 : Form := ⟨1166834887152713280856949428018,10829499463668506644817538711552,92⟩

theorem helper_coordinate (z : ℕ) :
    value h5 z = 3456092364725789731491634 + 2^71 * 3^7 *
      (12967 + 16384 * (13 + 128*z)) := by
  unfold value h5
  dsimp
  ring

def pool : List Form := [h0,h1,h2,h3,h4,h5]

theorem eligible {f : Form} (hf : f ∈ pool) : Ready buyer.a buyer.s f.a f.s := by
  simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact NativeProfileFlow.interior .b41472_22194Path 0 (by decide)
      h0.a h0.s (by decide) (by decide)
  · exact NativeProfileFlow.interior .b13824_11442Path 12 (by decide)
      h1.a h1.s (by decide) (by decide)
  · exact NativeProfileFlow.interior .b41472_33508Path 0 (by decide)
      h2.a h2.s (by decide) (by decide)
  · exact NativeProfileFlow.interior .b41472_22194Path 0 (by decide)
      h3.a h3.s (by decide) (by decide)
  · exact NativeProfileFlow.interior .b41472_12772Path 0 (by decide)
      h4.a h4.s (by decide) (by decide)
  · exact NativeProfileFlow.called .of729_114 .of243_107 0 0 (by decide) (by decide)
      10303522808928960171954 95627921278110315577344 h5.a h5.s (by decide) (by decide)

theorem contacts :
    verify pool.toArray buyer (upper buyer) 0 0 (.done [1,2,4,6,8,10]) = true := by
  decide +kernel

theorem supported (z : ℕ) : Supported (value buyer z) := by
  refine NativeProfileFlow.assemble (fs := pool) (b := buyer) (by decide) eligible ?_ z
  intro P H inv fund
  exact NativeUpperPathAPI.sound inv fund contacts

theorem cylinder (z : ℕ) :
    Supported (3262650918149458 + 4874877920083968 *
      (12967 + 16384 * (13 + 128*z))) := by
  rw [show 3262650918149458 + 4874877920083968 *
      (12967 + 16384 * (13 + 128*z)) = value buyer z by
        unfold value buyer
        dsimp
        ring]
  exact supported z

/-- Cross-check: the same cylinder is an instance (`u = 13 + 128*z`) of the
landed whole-chart theorem `B8142V12967TwoPaths.supported`. -/
theorem cylinder_of_chart (z : ℕ) :
    Supported (3262650918149458 + 4874877920083968 *
      (12967 + 16384 * (13 + 128*z))) :=
  B8142V12967TwoPaths.supported (13 + 128*z)

#print axioms cylinder
#print axioms cylinder_of_chart
end CollatzConjecture.UpperB81U13Bridge
