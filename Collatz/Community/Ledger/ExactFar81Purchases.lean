import Collatz.Community.Ledger.Original54HeightOneBook
namespace CollatzConjecture.ExactFar81Purchases
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
structure Cell where
  res : ℕ
  per : ℕ
  j : ℕ
  shift : ℕ
  km : ℕ
  u0 : ℕ
  m : ℕ
  d : ℕ
  ds : ℕ
  row : ℕ
  fee : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ

def cell : Fin 13 → Cell := ![⟨4791,6561,4,71,23698162860765431943225,5841499,43046721,1585354039866991457462575325945170,11682667931703362164193616740745216,82,3,19,42,24,47⟩,
⟨1593,6561,4,71,23698162860765431943225,35346316,43046721,38371263858824783176217437095965563,46730671726813448656774466962980864,379,1,19,44,24,49⟩,
⟨4380,6561,3,70,23698162860765431943225,1041023,43046721,2260228093706023125943614888632347,93461343453626897313548933925961728,667,1,19,45,24,50⟩,
⟨11355,19683,5,78,1445587934506691348536725,14716952,129140163,1331369414353439055277122240274258,11682667931703362164193616740745216,82,3,19,42,24,47⟩,
⟨12567,19683,4,71,23698162860765431943225,99906556,129140163,18076097951775484865158343740851538,23365335863406724328387233481490432,82,3,19,43,24,48⟩,
⟨47076,59049,5,78,1445587934506691348536725,52980704,387420489,12781068409004419931459875003789300,93461343453626897313548933925961728,244,1,19,45,24,50⟩,
⟨34602,59049,5,78,1445587934506691348536725,8871101,387420489,4280129941051274768202160114972795,186922686907253794627097867851923456,379,1,19,46,24,51⟩,
⟨15483,59049,4,71,23698162860765431943225,248178595,387420489,119741240144547806966842421622636532,186922686907253794627097867851923456,244,1,19,46,24,51⟩,
⟨36014,177147,5,78,1445587934506691348536725,936045377,1162261467,75270548798101616073968319096545362,93461343453626897313548933925961728,82,3,19,45,24,50⟩,
⟨123864,177147,5,78,1445587934506691348536725,1089290654,1162261467,87593515594301175990605701889980690,93461343453626897313548933925961728,658,3,19,45,24,50⟩,
⟨164793,177147,4,71,23698162860765431943225,429045682,1162261467,69002005110262487143842600086194171,186922686907253794627097867851923456,379,1,19,46,24,51⟩,
⟨87897,177147,4,71,23698162860765431943225,766333570,1162261467,123246906172815638335733217429596434,186922686907253794627097867851923456,658,3,19,46,24,51⟩,
⟨229177,531441,5,78,1445587934506691348536725,3422428181,3486784401,91736310274325034192294203908456219,93461343453626897313548933925961728,667,1,19,45,24,50⟩]

def u (r : Cell) (t : ℕ) := r.res+r.per*t
def exponent (r : Cell) (t : ℕ) := 786+4374*u r t+r.shift
def owner (r : Cell) (t : ℕ) := r.km*2^(786+4374*u r t)-101
def gate (r : Cell) (t : ℕ) := 243*2^(exponent r t)-1430
def x0 (r : Cell) := 2^87*r.u0
def xs (r : Cell) := 2^87*r.m
def w0 (r : Cell) := 243*x0 r-1430
def ws (r : Cell) := 243*xs r
def first (r : Cell) := 786+4374*r.res+r.shift

private theorem mods : ∀ v : Fin 13, let r:=cell v
    Nat.powMod 2 (first r-87) r.m=r.u0 ∧ Nat.powMod 2 (4374*r.per) r.m=1 ∧
    1<r.m ∧ 0<r.u0 ∧ r.shift≤87 := by decide +kernel

private theorem checks : ∀ v : Fin 13, let r:=cell v
    pair r.c0 r.c1 (w0 r) r.d (ws r) r.ds ∧
    pair r.c2 r.c3 (9*w0 r-1) (9*r.d-1) (9*ws r) (9*r.ds) ∧
    r.d%1152=r.row ∧ r.ds%1152=0 ∧ 0<r.d ∧
    r.fee*r.d+101<r.km*2^(87-r.shift)*r.u0 ∧ r.fee*r.ds≤r.km*2^(87-r.shift)*r.m := by decide +kernel

theorem residue (v : Fin 13) (t : ℕ) : let r:=cell v
    2^(exponent r t-87)%r.m=r.u0 := by
  dsimp only
  obtain ⟨lo,per,big,_,_⟩:=mods v
  rw [Nat.powMod_def] at lo per
  have exp : exponent (cell v) t-87=(first (cell v)-87)+4374*(cell v).per*t := by
    unfold exponent first u;rw [Nat.mul_add,←Nat.mul_assoc];omega
  rw [exp,pow_add,pow_mul,Nat.mul_mod,lo,Nat.pow_mod,per,one_pow,Nat.mod_eq_of_lt big,
    Nat.mul_one,Nat.mod_eq_of_lt (lo ▸ Nat.mod_lt _ (by omega))]

theorem actual (v : Fin 13) (t : ℕ) : let r:=cell v
    ∃ d, 0<d ∧ d%1152=r.row ∧ r.fee*d<owner r t ∧
      shortcutStep^[r.c0] (gate r t)=shortcutStep^[r.c1] d ∧
      shortcutStep^[r.c2] (9*gate r t-1)=shortcutStep^[r.c3] (9*d-1) := by
  let r:=cell v
  obtain ⟨_,_,big,pos,sh⟩:=mods v
  obtain ⟨lc,uc,dr,sr,dp,cheap,grow⟩:=checks v
  let z:=2^(exponent r t-87)/r.m
  have addr : 2^(exponent r t-87)=r.u0+r.m*z := by
    have h:=Nat.mod_add_div (2^(exponent r t-87)) r.m
    rw [residue v t] at h;exact h.symm
  have lo : 87≤exponent r t := by unfold exponent;omega
  have gr : 2^(exponent r t)=x0 r+xs r*z := by
    rw [show exponent r t=87+(exponent r t-87) by omega,pow_add,addr]
    unfold x0 xs;ring
  have wp : 1430≤243*x0 r := by
    have h:=Nat.mul_le_mul_left (243*2^87) (show 1≤r.u0 from pos)
    unfold x0;rw [←Nat.mul_assoc];omega
  have wk : gate r t=w0 r+ws r*z := by
    unfold gate w0 ws;rw [gr,Nat.mul_add,←Nat.mul_assoc];omega
  change r.shift≤87 at sh
  have ow : owner r t=r.km*2^(87-r.shift)*(r.u0+r.m*z)-101 := by
    have h : 786+4374*u r t=(87-r.shift)+(exponent r t-87) := by unfold exponent;omega
    unfold owner;rw [h,pow_add,addr,Nat.mul_assoc]
  have gt := Nat.mul_le_mul_right z grow
  have cash : r.fee*(r.d+r.ds*z)<owner r t := by
    rw [ow,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    change r.fee*r.ds*z≤r.km*2^(87-r.shift)*r.m*z at gt
    change r.fee*r.d+101<r.km*2^(87-r.shift)*r.u0 at cheap
    omega
  refine ⟨r.d+r.ds*z,by change 0<r.d at dp;omega,?_,cash,?_,?_⟩
  · change r.ds%1152=0 at sr
    change r.d%1152=r.row at dr
    simpa [Nat.add_mod,Nat.mul_mod,sr] using dr
  · rw [wk];exact lift lc z
  · have du : 0<w0 r := by
      unfold w0 x0;have q:=Nat.mul_le_mul_left (243*2^87) (show 1≤r.u0 from pos)
      rw [←Nat.mul_assoc];omega
    have e (a b : ℕ) (pa : 0<a) : 9*(a+b*z)-1=(9*a-1)+(9*b)*z := by
      rw [Nat.mul_add,←Nat.mul_assoc];omega
    rw [wk,e _ _ du,e _ _ dp];exact lift uc z

#print axioms actual
#print axioms residue
end CollatzConjecture.ExactFar81Purchases
