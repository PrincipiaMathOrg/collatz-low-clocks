import Collatz.Community.Ledger.Row314PhaseGraph
import Collatz.Community.Ledger.Row314Physical224

namespace CollatzConjecture.Row314FiveSix
open Row314PhaseGraph (Valid Fits live_at)
open Row314CriticalTransfer (Inv)
open Row314Physical224 (Supply)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Hop chain_sound)
open ThreeLowPairRank (Q)
set_option maxRecDepth 90000
set_option maxHeartbeats 88000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H w d i : ℕ} {x y : Form} {hs : List Hop}

theorem walk (inv : Inv P) (s : Supply P H) (t : ℕ)
    (test : Valid d x y hs) (fit : 2^(164+d)*(t+1) ≤ H) :
    P (value x t) ↔ P (value y t) := by
  obtain ⟨a,b,c⟩ := test
  refine chain_sound inv t hs x y a c ?_
  intro h mem
  have hit : Fits d h.form := of_decide_eq_true (List.all_eq_true.mp b h mem)
  obtain ⟨ad,lt,le⟩ := hit
  apply Row314Physical224.live inv s (live_at ad t)
  apply lt_of_lt_of_le _ fit
  rw [pow_add,Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2^d*t)]
  exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right _ le)

def negative : List Hop := [
  ⟨⟨7048756,7077888⟩,false,18,18⟩,
  ⟨⟨2030041684,2038431744⟩,false,23,23⟩,
  ⟨⟨4811950612,4831838208⟩,true,29,29⟩,
  ⟨⟨2706723316,2717908992⟩,true,25,25⟩,
  ⟨⟨2349586,2359296⟩,true,18,18⟩,
  ⟨⟨4811969458,4831838208⟩,false,29,29⟩,
  ⟨⟨5413464946,5435817984⟩,false,26,26⟩,
  ⟨⟨601496020,603979776⟩,false,26,26⟩,
  ⟨⟨507512242,509607936⟩,false,21,21⟩,
  ⟨⟨451122004,452984832⟩,true,24,24⟩,
  ⟨⟨220276,221184⟩,true,13,13⟩,
  ⟨⟨3609172180,3623878656⟩,false,27,27⟩,
  ⟨⟨4812229522,4831838208⟩,true,29,29⟩,
  ⟨⟨4812229396,4831838208⟩,false,29,29⟩,
  ⟨⟨3609169714,3623878656⟩,false,27,27⟩,
  ⟨⟨3045236500,3057647616⟩,false,22,22⟩,
  ⟨⟨225573076,226492416⟩,true,23,23⟩,
  ⟨⟨1203059476,1207959552⟩,false,27,27⟩,
  ⟨⟨293716,294912⟩,true,15,15⟩,
  ⟨⟨56441620,56623104⟩,false,21,21⟩,
  ⟨⟨602040628,603979776⟩,false,26,26⟩,
  ⟨⟨1175860,1179648⟩,true,17,17⟩,
  ⟨⟨13780,13824⟩,true,9,9⟩]

def positive : List Hop := [
  ⟨⟨1183060,1179648⟩,false,17,17⟩,
  ⟨⟨1022163796,1019215872⟩,false,22,22⟩,
  ⟨⟨35935444,35831808⟩,true,14,14⟩,
  ⟨⟨887284,884736⟩,false,15,15⟩,
  ⟨⟨3992788,3981312⟩,true,14,14⟩,
  ⟨⟨75712276,75497472⟩,false,23,23⟩,
  ⟨⟨1817093908,1811939328⟩,false,26,26⟩,
  ⟨⟨605697940,603979776⟩,false,26,26⟩,
  ⟨⟨143734996,143327232⟩,true,16,16⟩,
  ⟨⟨37852948,37748736⟩,false,22,22⟩,
  ⟨⟨1022029012,1019215872⟩,false,22,22⟩,
  ⟨⟨9198262036,9172942848⟩,true,22,22⟩,
  ⟨⟨605646964,603979776⟩,true,26,26⟩,
  ⟨⟨3633862420,3623878656⟩,false,27,27⟩,
  ⟨⟨302821588,301989888⟩,false,25,25⟩,
  ⟨⟨302818132,301989888⟩,false,25,25⟩,
  ⟨⟨287440660,286654464⟩,true,17,17⟩,
  ⟨⟨4845085012,4831838208⟩,false,29,29⟩,
  ⟨⟨3449284084,3439853568⟩,false,19,19⟩,
  ⟨⟨22736980,22674816⟩,true,7,7⟩,
  ⟨⟨151408756,150994944⟩,true,24,24⟩,
  ⟨⟨3066027796,3057647616⟩,false,22,22⟩,
  ⟨⟨302817556,301989888⟩,true,25,25⟩,
  ⟨⟨18896212,18874368⟩,false,21,21⟩,
  ⟨⟨1209357460,1207959552⟩,false,27,27⟩,
  ⟨⟨19349719858,19327352832⟩,true,31,31⟩,
  ⟨⟨9448084,9437184⟩,false,20,20⟩,
  ⟨⟨73810,73728⟩,false,13,13⟩,
  ⟨⟨10883739412,10871635968⟩,false,27,27⟩,
  ⟨⟨996436,995328⟩,true,12,12⟩,
  ⟨⟨1209427732,1207959552⟩,false,27,27⟩,
  ⟨⟨3628283284,3623878656⟩,true,27,27⟩,
  ⟨⟨9448660,9437184⟩,true,20,20⟩,
  ⟨⟨9675817300,9663676416⟩,false,30,30⟩,
  ⟨⟨16327941652,16307453952⟩,false,26,26⟩,
  ⟨⟨382686130,382205952⟩,true,19,19⟩,
  ⟨⟨21770508052,21743271936⟩,false,28,28⟩,
  ⟨⟨885844,884736⟩,true,15,15⟩]

theorem neg : Valid 35 ⟨242,243⟩ ⟨728,729⟩ negative := by decide +kernel
theorem pos : Valid 35 ⟨244,243⟩ ⟨730,729⟩ positive := by decide +kernel

def Both (P : ℕ → Prop) (a b : ℕ) :=
  (P (a-1) ↔ P (b-1)) ∧ (P (1+a) ↔ P (1+b))

theorem Both.trans {a b c : ℕ} (l : Both P a b) (r : Both P b c) : Both P a c :=
  ⟨l.1.trans r.1,l.2.trans r.2⟩

theorem shift (inv : Inv P) (s : Supply P H) (p : 0<w)
    (fit : 2^199*w ≤ H) : Both P (243*w) (729*w) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=t+1 := ⟨w-1,by omega⟩
  have a := walk inv s t neg fit
  have b := walk inv s t pos fit
  dsimp [value] at a b
  unfold Both
  rw [show 243*(t+1)-1=242+243*t by omega,show 729*(t+1)-1=728+729*t by omega,
    show 1+243*(t+1)=244+243*t by omega,show 1+729*(t+1)=730+729*t by omega]
  exact ⟨a,b⟩

theorem repeat_shift (inv : Inv P) (s : Supply P H) (p : 0<w)
    (room : 2^199*(3^i*w) ≤ H) : Both P (243*w) (729*(3^i*w)) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul] at room ⊢
    exact shift inv s p room
  | succ i ih =>
    have a : 2^199*(3^i*w) ≤ H := by
      apply le_trans _ room
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    have q := shift (w:=3^(i+1)*w) inv s (by positivity) room
    rw [show 243*(3^(i+1)*w)=729*(3^i*w) by rw [pow_succ];ring] at q
    exact (ih a).trans q

theorem seventeen (inv : Inv P) (s : Supply P H) (p : 0<w)
    (room : 2^217*w ≤ H) : Both P (243*w) (3^17*w) := by
  have fit : 2^199*(3^11*w) ≤ H := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : 2^199*3^11 ≤ (2:ℕ)^217)).trans room
  have a := repeat_shift inv s p fit
  rw [show 729*(3^11*w)=3^17*w by rw [←Nat.mul_assoc,show 729*3^11=(3:ℕ)^17 by decide +kernel]] at a
  exact a

#print axioms walk
#print axioms neg
#print axioms pos
#print axioms shift
#print axioms repeat_shift
#print axioms seventeen
end CollatzConjecture.Row314FiveSix
