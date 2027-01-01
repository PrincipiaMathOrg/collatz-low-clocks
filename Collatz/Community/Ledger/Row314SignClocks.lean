import Collatz.Community.Ledger.Row314PhaseGraph
import Collatz.Community.Ledger.Row314Physical224

namespace CollatzConjecture.Row314SignClocks
open Row314PhaseGraph (Valid Fits live_at)
open Row314CriticalTransfer (Inv)
open Row314Physical224 (Supply)
open ThreeHeightSixGateCertificates (Form value Avoids)
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open AffineHelperChain (Hop chain_sound)
open ThreeLowPairRank (Q)
set_option maxRecDepth 90000
set_option maxHeartbeats 91000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H w d e : ℕ} {x y : Form} {hs : List Hop}

/-- Each helper is either in the supply itself or in the first two
heights of 244. The second case costs 106 extra bits. -/
def Shape (e : ℕ) (f : Form) : Prop :=
  f.slope%288=0 ∧ (f.constant%288=82 ∨
    (e=106 ∧ f.constant%288=244 ∧ Avoids f.constant f.slope 128 20))

instance (e : ℕ) (f : Form) : Decidable (Shape e f) := by unfold Shape; infer_instance

def Checks (d e : ℕ) (x y : Form) (hs : List Hop) : Prop :=
  Valid d x y hs ∧ (hs.all fun h => decide (Shape e h.form)) = true

instance (d e : ℕ) (x y : Form) (hs : List Hop) : Decidable (Checks d e x y hs) := by
  unfold Checks
  infer_instance

theorem enough (inv : Inv P) (s : Supply P H) (t : ℕ) (fit : Fits d x)
    (test : Shape e x) (room : 2^(e+d)*(t+1) ≤ H) : Q P (value x t) := by
  obtain ⟨ad,lt,le⟩ := fit
  have bound : 2^e*value x t < H := by
    apply lt_of_lt_of_le _ room
    rw [pow_add,Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2^d*t)]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right _ le)
  rcases test with ⟨flat,a|⟨rfl,row,skip⟩⟩
  · exact s _ (live_at ad t) (mod_val x t 288 82 a flat)
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt bound)
  have tag : value x t%288=244 := mod_val x t 288 244 row flat
  have no : value x t%128≠20 := avoids_at skip t
  exact Row314Physical224.four inv s (.inl tag) (.inl ⟨tag,by omega⟩) no bound

theorem walk (inv : Inv P) (s : Supply P H) (t : ℕ)
    (test : Checks d e x y hs) (room : 2^(e+d)*(t+1) ≤ H) :
    P (value x t) ↔ P (value y t) := by
  obtain ⟨⟨a,b,c⟩,q⟩ := test
  refine chain_sound inv t hs x y a c ?_
  intro h mem
  exact enough (x:=h.form) (d:=d) (e:=e) inv s t
    (of_decide_eq_true (List.all_eq_true.mp b h mem))
    (of_decide_eq_true (List.all_eq_true.mp q h mem)) room

def neg5 : List Hop := [
  ⟨⟨7048756,7077888⟩,false,18,18⟩,
  ⟨⟨4060083412,4076863488⟩,false,24,24⟩,
  ⟨⟨1202987476,1207959552⟩,true,27,27⟩,
  ⟨⟨676680562,679477248⟩,false,23,23⟩,
  ⟨⟨2706723316,2717908992⟩,true,25,25⟩,
  ⟨⟨2349586,2359296⟩,true,18,18⟩,
  ⟨⟨4811969458,4831838208⟩,false,29,29⟩,
  ⟨⟨5413464946,5435817984⟩,false,26,26⟩,
  ⟨⟨601496020,603979776⟩,false,26,26⟩,
  ⟨⟨507512242,509607936⟩,false,21,21⟩,
  ⟨⟨451122004,452984832⟩,true,24,24⟩,
  ⟨⟨220276,221184⟩,true,13,13⟩,
  ⟨⟨3965140,3981312⟩,false,14,14⟩,
  ⟨⟨1203052852,1207959552⟩,true,27,27⟩,
  ⟨⟨17843122,17915904⟩,false,13,13⟩,
  ⟨⟨4812206932,4831838208⟩,false,29,29⟩,
  ⟨⟨42294772,42467328⟩,false,19,19⟩,
  ⟨⟨9398836,9437184⟩,true,20,20⟩,
  ⟨⟨7930324,7962624⟩,false,15,15⟩,
  ⟨⟨37595602,37748736⟩,true,22,22⟩,
  ⟨⟨293716,294912⟩,true,15,15⟩,
  ⟨⟨1806132052,1811939328⟩,false,26,26⟩,
  ⟨⟨761961970,764411904⟩,true,20,20⟩,
  ⟨⟨5418396082,5435817984⟩,false,26,26⟩,
  ⟨⟨1142942932,1146617856⟩,true,19,19⟩,
  ⟨⟨602040628,603979776⟩,false,26,26⟩,
  ⟨⟨1175860,1179648⟩,true,17,17⟩,
  ⟨⟨13780,13824⟩,true,9,9⟩]

theorem neg5_checked : Checks 34 106 ⟨242,243⟩ ⟨728,729⟩ neg5 := by decide +kernel

def pos5 : List Hop := [
  ⟨⟨1183060,1179648⟩,false,17,17⟩,
  ⟨⟨1022163796,1019215872⟩,false,22,22⟩,
  ⟨⟨35935444,35831808⟩,true,14,14⟩,
  ⟨⟨887284,884736⟩,false,15,15⟩,
  ⟨⟨3992788,3981312⟩,true,14,14⟩,
  ⟨⟨332722,331776⟩,false,12,12⟩,
  ⟨⟨1211386708,1207959552⟩,false,27,27⟩,
  ⟨⟨7268320306,7247757312⟩,true,28,28⟩,
  ⟨⟨454270420,452984832⟩,true,24,24⟩,
  ⟨⟨7097428,7077888⟩,false,18,18⟩,
  ⟨⟨4088118484,4076863488⟩,false,24,24⟩,
  ⟨⟨8176237012,8153726976⟩,true,25,25⟩,
  ⟨⟨2044059058,2038431744⟩,false,23,23⟩,
  ⟨⟨255507346,254803968⟩,false,20,20⟩,
  ⟨⟨4845176020,4831838208⟩,false,29,29⟩,
  ⟨⟨3633846580,3623878656⟩,false,27,27⟩,
  ⟨⟨9690257620,9663676416⟩,true,30,30⟩,
  ⟨⟨56778868,56623104⟩,true,21,21⟩,
  ⟨⟨302818132,301989888⟩,false,25,25⟩,
  ⟨⟨143720308,143327232⟩,false,16,16⟩,
  ⟨⟨9690179122,9663676416⟩,true,30,30⟩,
  ⟨⟨18926002,18874368⟩,false,21,21⟩,
  ⟨⟨302815540,301989888⟩,false,25,25⟩,
  ⟨⟨1362667636,1358954496⟩,false,24,24⟩,
  ⟨⟨1816890130,1811939328⟩,false,26,26⟩,
  ⟨⟨2422520020,2415919104⟩,true,28,28⟩,
  ⟨⟨2362708,2359296⟩,false,18,18⟩,
  ⟨⟨2041379668,2038431744⟩,false,23,23⟩,
  ⟨⟨71767252,71663616⟩,true,15,15⟩,
  ⟨⟨1772020,1769472⟩,false,16,16⟩,
  ⟨⟨7974100,7962624⟩,true,15,15⟩,
  ⟨⟨1814608756,1811939328⟩,false,26,26⟩,
  ⟨⟨4838956660,4831838208⟩,true,29,29⟩,
  ⟨⟨604869076,603979776⟩,false,26,26⟩,
  ⟨⟨166132,165888⟩,true,11,11⟩,
  ⟨⟨9449812,9437184⟩,false,20,20⟩,
  ⟨⟨7257458098,7247757312⟩,true,28,28⟩,
  ⟨⟨9676611730,9663676416⟩,false,30,30⟩,
  ⟨⟨17939890,17915904⟩,true,13,13⟩,
  ⟨⟨14514921874,14495514624⟩,false,29,29⟩,
  ⟨⟨302394196,301989888⟩,true,25,25⟩,
  ⟨⟨3444552532,3439853568⟩,false,19,19⟩,
  ⟨⟨1814414482,1811939328⟩,true,26,26⟩,
  ⟨⟨28350226,28311552⟩,true,20,20⟩,
  ⟨⟨3628829458,3623878656⟩,false,27,27⟩,
  ⟨⟨4838439124,4831838208⟩,true,29,29⟩]

theorem pos5_checked : Checks 34 106 ⟨244,243⟩ ⟨730,729⟩ pos5 := by decide +kernel

def neg11 : List Hop := [
  ⟨⟨28990864306,28991029248⟩,true,30,30⟩,
  ⟨⟨19327243186,19327352832⟩,true,31,31⟩,
  ⟨⟨7247725426,7247757312⟩,false,28,28⟩,
  ⟨⟨38654536114,38654705664⟩,true,32,32⟩,
  ⟨⟨14495451058,14495514624⟩,true,29,29⟩]

theorem neg11_checked : Checks 36 0 ⟨177146,177147⟩ ⟨531440,531441⟩ neg11 := by decide +kernel

def pos11 : List Hop := [
  ⟨⟨3710863513522,3710851743744⟩,false,37,37⟩,
  ⟨⟨587070204274,587068342272⟩,false,28,28⟩,
  ⟨⟨2473909005106,2473901162496⟩,false,38,38⟩,
  ⟨⟨2473909001074,2473901162496⟩,false,38,38⟩,
  ⟨⟨301990834,301989888⟩,true,25,25⟩,
  ⟨⟨1236952535986,1236950581248⟩,false,37,37⟩,
  ⟨⟨7421715215506,7421703487488⟩,true,38,38⟩,
  ⟨⟨603980722,603979776⟩,true,26,26⟩]

theorem pos11_checked : Checks 43 0 ⟨177148,177147⟩ ⟨531442,531441⟩ pos11 := by decide +kernel

theorem five (inv : Inv P) (s : Supply P H) (p : 0 < w) (fit : 2^140*w ≤ H) :
    (P (243*w-1) ↔ P (729*w-1)) ∧ (P (1+243*w) ↔ P (1+729*w)) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=t+1 := ⟨w-1,by omega⟩
  have a := walk inv s t neg5_checked fit
  have b := walk inv s t pos5_checked fit
  dsimp [value] at a b
  rw [show 243*(t+1)-1=242+243*t by omega,show 729*(t+1)-1=728+729*t by omega,
    show 1+243*(t+1)=244+243*t by omega,show 1+729*(t+1)=730+729*t by omega]
  exact ⟨a,b⟩

theorem neg (inv : Inv P) (s : Supply P H) (p : 0 < w) (fit : 2^36*w ≤ H) :
    P (177147*w-1) ↔ P (531441*w-1) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=t+1 := ⟨w-1,by omega⟩
  have a := walk inv s t neg11_checked fit
  dsimp [value] at a
  rw [show 177147*(t+1)-1=177146+177147*t by omega,
    show 531441*(t+1)-1=531440+531441*t by omega]
  exact a

theorem pos (inv : Inv P) (s : Supply P H) (p : 0 < w) (fit : 2^43*w ≤ H) :
    P (1+177147*w) ↔ P (1+531441*w) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=t+1 := ⟨w-1,by omega⟩
  have a := walk inv s t pos11_checked fit
  dsimp [value] at a
  rw [show 1+177147*(t+1)=177148+177147*t by omega,
    show 1+531441*(t+1)=531442+531441*t by omega]
  exact a

#print axioms enough
#print axioms walk
#print axioms neg5_checked
#print axioms pos5_checked
#print axioms neg11_checked
#print axioms pos11_checked
#print axioms five
#print axioms neg
#print axioms pos
end CollatzConjecture.Row314SignClocks
