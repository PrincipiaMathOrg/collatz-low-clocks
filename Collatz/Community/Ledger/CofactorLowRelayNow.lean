import Collatz.Community.Ledger.CofactorIntegerRelayNow

namespace CollatzConjecture.CofactorLowRelayNow
open Function TriplingNineStackedThree
open UniversalIntegerRelay (K D A F f W)
open CofactorIntegerRelayNow (M C tower)
open private affine price314 power_split mod6 sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

/-- Phase-specific sufficient floor determined by the already published
two contact clocks and the donor's dyadic leading coefficient. -/
def floor (j : ℕ) : ℕ := match j%6 with
  | 0 => 27
  | 1 => 33
  | 2 => 31
  | 3 => 33
  | 4 => 31
  | _ => 24

private theorem phases (n : ℕ) : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega

theorem floor_le (n : ℕ) : floor n≤33 := by
  rcases phases n with p|p|p|p|p|p <;> simp [floor,p]

private def gate0 (v : ℕ) := 8796093021883+9895604649984*v
private theorem atom0 (v : ℕ) :
    0<gate0 v ∧ gate0 v%9=1 ∧ W (gate0 v)=81000*gate0 v ∧
    shortcutStep^[21] (gate0 v)=shortcutStep^[8] (2^27*(8+9*v)-1) ∧
    shortcutStep^[40] (9*gate0 v-1)=shortcutStep^[20] (2^20*(8+9*v)-1) := by
  have a0 := affine 21 8796093021883 4718592 27518828543 30958682112 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 8 1073741823 4718592 27518828543 30958682112 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 40 79164837196946 81 27894275207 31381059609 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 20 8388607 9 27894275207 31381059609 (by decide +kernel) (by decide +kernel) v
  have e0 : gate0 v=8796093021883+2^21*(4718592*v) := by unfold gate0;omega
  have e1 : 2^27*(8+9*v)-1=1073741823+2^8*(4718592*v) := by omega
  have e2 : 9*gate0 v-1=79164837196946+2^40*(81*v) := by unfold gate0;omega
  have e3 : 2^20*(8+9*v)-1=8388607+2^20*(9*v) := by omega
  refine ⟨by unfold gate0;omega,by unfold gate0;omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal gate0
  right;refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def gate1 (v : ℕ) := 47287796087387467+60798594969501696*v
private theorem atom1 (v : ℕ) :
    0<gate1 v ∧ gate1 v%9=1 ∧ W (gate1 v)=81000*gate1 v ∧
    shortcutStep^[32] (gate1 v)=shortcutStep^[14] (2^33*(7+9*v)-1) ∧
    shortcutStep^[51] (9*gate1 v-1)=shortcutStep^[26] (2^26*(7+9*v)-1) := by
  have a0 := affine 32 47287796087387467 14155776 17553572757503 22568879259648 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 14 60129542143 4718592 17553572757503 22568879259648 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 51 425590164786487202 243 17793060798302 22876792454961 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 26 469762047 9 17793060798302 22876792454961 (by decide +kernel) (by decide +kernel) v
  have e0 : gate1 v=47287796087387467+2^32*(14155776*v) := by unfold gate1;omega
  have e1 : 2^33*(7+9*v)-1=60129542143+2^14*(4718592*v) := by omega
  have e2 : 9*gate1 v-1=425590164786487202+2^51*(243*v) := by unfold gate1;omega
  have e3 : 2^26*(7+9*v)-1=469762047+2^26*(9*v) := by omega
  refine ⟨by unfold gate1;omega,by unfold gate1;omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal gate1
  right;refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def gate2 (v : ℕ) := 844424930130427+3799912185593856*v
private theorem atom2 (v : ℕ) :
    0<gate2 v ∧ gate2 v%9=1 ∧ W (gate2 v)=81000*gate2 v ∧
    shortcutStep^[28] (gate2 v)=shortcutStep^[12] (2^31*(2+9*v)-1) ∧
    shortcutStep^[47] (9*gate2 v-1)=shortcutStep^[24] (2^24*(2+9*v)-1) := by
  have a0 := affine 28 844424930130427 14155776 557256278015 2507653251072 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 12 4294967295 4718592 557256278015 2507653251072 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 47 7599824371173842 243 564859072961 2541865828329 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 24 33554431 9 564859072961 2541865828329 (by decide +kernel) (by decide +kernel) v
  have e0 : gate2 v=844424930130427+2^28*(14155776*v) := by unfold gate2;omega
  have e1 : 2^31*(2+9*v)-1=4294967295+2^12*(4718592*v) := by omega
  have e2 : 9*gate2 v-1=7599824371173842+2^47*(243*v) := by unfold gate2;omega
  have e3 : 2^24*(2+9*v)-1=33554431+2^24*(9*v) := by omega
  refine ⟨by unfold gate2;omega,by unfold gate2;omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal gate2
  right;refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def gate3 (v : ℕ) := 6755399441053003+60798594969501696*v
private theorem atom3 (v : ℕ) :
    0<gate3 v ∧ gate3 v%9=1 ∧ W (gate3 v)=81000*gate3 v ∧
    shortcutStep^[32] (gate3 v)=shortcutStep^[14] (2^33*(1+9*v)-1) ∧
    shortcutStep^[51] (9*gate3 v-1)=shortcutStep^[26] (2^26*(1+9*v)-1) := by
  have a0 := affine 32 6755399441053003 14155776 2507653251071 22568879259648 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 14 8589934591 4718592 2507653251071 22568879259648 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 51 60798594969477026 243 2541865828328 22876792454961 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 26 67108863 9 2541865828328 22876792454961 (by decide +kernel) (by decide +kernel) v
  have e0 : gate3 v=6755399441053003+2^32*(14155776*v) := by unfold gate3;omega
  have e1 : 2^33*(1+9*v)-1=8589934591+2^14*(4718592*v) := by omega
  have e2 : 9*gate3 v-1=60798594969477026+2^51*(243*v) := by unfold gate3;omega
  have e3 : 2^26*(1+9*v)-1=67108863+2^26*(9*v) := by omega
  refine ⟨by unfold gate3;omega,by unfold gate3;omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal gate3
  right;refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def gate4 (v : ℕ) := 3377699720526331+3799912185593856*v
private theorem atom4 (v : ℕ) :
    0<gate4 v ∧ gate4 v%9=1 ∧ W (gate4 v)=81000*gate4 v ∧
    shortcutStep^[28] (gate4 v)=shortcutStep^[12] (2^31*(8+9*v)-1) ∧
    shortcutStep^[47] (9*gate4 v-1)=shortcutStep^[24] (2^24*(8+9*v)-1) := by
  have a0 := affine 28 3377699720526331 14155776 2229025112063 2507653251072 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 12 17179869183 4718592 2229025112063 2507653251072 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 47 30399297484736978 243 2259436291847 2541865828329 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 24 134217727 9 2259436291847 2541865828329 (by decide +kernel) (by decide +kernel) v
  have e0 : gate4 v=3377699720526331+2^28*(14155776*v) := by unfold gate4;omega
  have e1 : 2^31*(8+9*v)-1=17179869183+2^12*(4718592*v) := by omega
  have e2 : 9*gate4 v-1=30399297484736978+2^47*(243*v) := by unfold gate4;omega
  have e3 : 2^24*(8+9*v)-1=134217727+2^24*(9*v) := by omega
  refine ⟨by unfold gate4;omega,by unfold gate4;omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal gate4
  right;refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def gate5 (v : ℕ) := 85899345778+154618822656*v
private theorem atom5 (v : ℕ) :
    0<gate5 v ∧ gate5 v%9=1 ∧ W (gate5 v)=243000*gate5 v ∧
    shortcutStep^[15] (gate5 v)=shortcutStep^[5] (2^24*(5+9*v)-1) ∧
    shortcutStep^[34] (9*gate5 v-1)=shortcutStep^[17] (2^17*(5+9*v)-1) := by
  have a0 := affine 15 85899345778 4718592 637009919 1146617856 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 5 83886079 4718592 637009919 1146617856 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 34 773094112001 81 645700814 1162261467 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 17 655359 9 645700814 1162261467 (by decide +kernel) (by decide +kernel) v
  have e0 : gate5 v=85899345778+2^15*(4718592*v) := by unfold gate5;omega
  have e1 : 2^24*(5+9*v)-1=83886079+2^5*(4718592*v) := by omega
  have e2 : 9*gate5 v-1=773094112001+2^34*(81*v) := by unfold gate5;omega
  have e3 : 2^17*(5+9*v)-1=655359+2^17*(9*v) := by omega
  refine ⟨by unfold gate5;omega,by unfold gate5;omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply price314
  · unfold gate5;omega
  · unfold gate5;omega
  · unfold gate5
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  · unfold gate5
    refine ⟨(46+162*((85899345778+154618822656*v)/288))/8,?_⟩
    omega

/-- The exact same physical donor and clocks are valid at a lower
baseline: only six fixed affine seeds were used. -/
theorem donor (c s h : ℕ) (hh : floor (h+s)≤h) (phase : c%9=(2:ℕ)^s%9) :
    0<C c s h ∧ C c s h%9=1 ∧ W (C c s h)=f (h+s)*C c s h ∧
    ∃ cl pl cu pu : ℕ,
      shortcutStep^[cl] (C c s h)=shortcutStep^[pl] (M c h) ∧
      shortcutStep^[cu] (9*C c s h-1)=shortcutStep^[pu] (M c (h-7)) := by
  rcases phases (h+s) with ph|ph|ph|ph|ph|ph
  · have hmin : 27≤h := by simpa only [floor,ph] using hh
    let w := c*(2:ℕ)^(h-27)
    have hp : c*2^h=2^27*w := by rw [power_split hmin];dsimp [w];ring
    have hj : c*2^(h-7)=2^20*w := by
      have he : (2:ℕ)^(h-7)=2^20*2^(h-27) := by rw [←pow_add];congr 1;omega
      rw [he];dsimp [w];ring
    have hmod : w%9=(2:ℕ)^(s+(h-27))%9 := calc
      _=(c%9*((2:ℕ)^(h-27)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
      _=((2:ℕ)^s%9*((2:ℕ)^(h-27)%9))%9 := by rw [phase]
      _=_ := by simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-27)) 9).symm
    have hr : w%9=8 := by
      rw [hmod,mod6,show (s+(h-27))%6=3 by omega]
      decide
    let v := w/9
    have hw : w=8+9*v := by dsimp [v];omega
    have eq : C c s h=gate0 v := by
      unfold C
      rw [show K (h+s)=8192 by simp [K,ph],show D (h+s)=325 by simp [D,ph],hp,hw]
      unfold gate0
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom0 v
    rw [eq]
    refine ⟨pos,unit,?_,21,8,40,20,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hmin : 33≤h := by simpa only [floor,ph] using hh
    let w := c*(2:ℕ)^(h-33)
    have hp : c*2^h=2^33*w := by rw [power_split hmin];dsimp [w];ring
    have hj : c*2^(h-7)=2^26*w := by
      have he : (2:ℕ)^(h-7)=2^26*2^(h-33) := by rw [←pow_add];congr 1;omega
      rw [he];dsimp [w];ring
    have hmod : w%9=(2:ℕ)^(s+(h-33))%9 := calc
      _=(c%9*((2:ℕ)^(h-33)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
      _=((2:ℕ)^s%9*((2:ℕ)^(h-33)%9))%9 := by rw [phase]
      _=_ := by simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-33)) 9).symm
    have hr : w%9=7 := by
      rw [hmod,mod6,show (s+(h-33))%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by dsimp [v];omega
    have eq : C c s h=gate1 v := by
      unfold C
      rw [show K (h+s)=786432 by simp [K,ph],show D (h+s)=2741 by simp [D,ph],hp,hw]
      unfold gate1
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom1 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hmin : 31≤h := by simpa only [floor,ph] using hh
    let w := c*(2:ℕ)^(h-31)
    have hp : c*2^h=2^31*w := by rw [power_split hmin];dsimp [w];ring
    have hj : c*2^(h-7)=2^24*w := by
      have he : (2:ℕ)^(h-7)=2^24*2^(h-31) := by rw [←pow_add];congr 1;omega
      rw [he];dsimp [w];ring
    have hmod : w%9=(2:ℕ)^(s+(h-31))%9 := calc
      _=(c%9*((2:ℕ)^(h-31)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
      _=((2:ℕ)^s%9*((2:ℕ)^(h-31)%9))%9 := by rw [phase]
      _=_ := by simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-31)) 9).symm
    have hr : w%9=2 := by
      rw [hmod,mod6,show (s+(h-31))%6=1 by omega]
      decide
    let v := w/9
    have hw : w=2+9*v := by dsimp [v];omega
    have eq : C c s h=gate2 v := by
      unfold C
      rw [show K (h+s)=196608 by simp [K,ph],show D (h+s)=1541 by simp [D,ph],hp,hw]
      unfold gate2
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom2 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hmin : 33≤h := by simpa only [floor,ph] using hh
    let w := c*(2:ℕ)^(h-33)
    have hp : c*2^h=2^33*w := by rw [power_split hmin];dsimp [w];ring
    have hj : c*2^(h-7)=2^26*w := by
      have he : (2:ℕ)^(h-7)=2^26*2^(h-33) := by rw [←pow_add];congr 1;omega
      rw [he];dsimp [w];ring
    have hmod : w%9=(2:ℕ)^(s+(h-33))%9 := calc
      _=(c%9*((2:ℕ)^(h-33)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
      _=((2:ℕ)^s%9*((2:ℕ)^(h-33)%9))%9 := by rw [phase]
      _=_ := by simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-33)) 9).symm
    have hr : w%9=1 := by
      rw [hmod,mod6,show (s+(h-33))%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by dsimp [v];omega
    have eq : C c s h=gate3 v := by
      unfold C
      rw [show K (h+s)=786432 by simp [K,ph],show D (h+s)=2741 by simp [D,ph],hp,hw]
      unfold gate3
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom3 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hmin : 31≤h := by simpa only [floor,ph] using hh
    let w := c*(2:ℕ)^(h-31)
    have hp : c*2^h=2^31*w := by rw [power_split hmin];dsimp [w];ring
    have hj : c*2^(h-7)=2^24*w := by
      have he : (2:ℕ)^(h-7)=2^24*2^(h-31) := by rw [←pow_add];congr 1;omega
      rw [he];dsimp [w];ring
    have hmod : w%9=(2:ℕ)^(s+(h-31))%9 := calc
      _=(c%9*((2:ℕ)^(h-31)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
      _=((2:ℕ)^s%9*((2:ℕ)^(h-31)%9))%9 := by rw [phase]
      _=_ := by simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-31)) 9).symm
    have hr : w%9=8 := by
      rw [hmod,mod6,show (s+(h-31))%6=3 by omega]
      decide
    let v := w/9
    have hw : w=8+9*v := by dsimp [v];omega
    have eq : C c s h=gate4 v := by
      unfold C
      rw [show K (h+s)=196608 by simp [K,ph],show D (h+s)=1541 by simp [D,ph],hp,hw]
      unfold gate4
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom4 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hmin : 24≤h := by simpa only [floor,ph] using hh
    let w := c*(2:ℕ)^(h-24)
    have hp : c*2^h=2^24*w := by rw [power_split hmin];dsimp [w];ring
    have hj : c*2^(h-7)=2^17*w := by
      have he : (2:ℕ)^(h-7)=2^17*2^(h-24) := by rw [←pow_add];congr 1;omega
      rw [he];dsimp [w];ring
    have hmod : w%9=(2:ℕ)^(s+(h-24))%9 := calc
      _=(c%9*((2:ℕ)^(h-24)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
      _=((2:ℕ)^s%9*((2:ℕ)^(h-24)%9))%9 := by rw [phase]
      _=_ := by simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-24)) 9).symm
    have hr : w%9=5 := by
      rw [hmod,mod6,show (s+(h-24))%6=5 by omega]
      decide
    let v := w/9
    have hw : w=5+9*v := by dsimp [v];omega
    have eq : C c s h=gate5 v := by
      unfold C
      rw [show K (h+s)=1024 by simp [K,ph],show D (h+s)=142 by simp [D,ph],hp,hw]
      unfold gate5
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom5 v
    rw [eq]
    refine ⟨pos,unit,?_,15,5,34,17,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi

theorem exact_price (c s h : ℕ) (hh : floor (h+s)≤h) (phase : c%9=(2:ℕ)^s%9) :
    W (C c s h)=81000*(A (h+s)*(c*2^h)-F (h+s)) := by
  rw [(donor c s h hh phase).2.2.1]
  rcases phases (h+s) with ph|ph|ph|ph|ph|ph <;>
    simp only [C,K,D,f,A,F,ph] <;> omega

theorem cheaper (c s h : ℕ) (hc : 0<c) (hh : 40≤h) (phase : c%9=(2:ℕ)^s%9) :
    W (C c s (h-7))<W (C c s h) := by
  rw [exact_price c s (h-7) (by have := floor_le (h-7+s);omega) phase,
      exact_price c s h (by have := floor_le (h+s);omega) phase]
  have hp : c*2^h=128*(c*2^(h-7)) := by rw [power_split (by omega : 7≤h)];ring
  have pos : 0<c*2^(h-7) := Nat.mul_pos hc (Nat.two_pow_pos _)
  rw [hp]
  rcases phases (h+s) with ph|ph|ph|ph|ph|ph
  · have ph' : (h-7+s)%6=5 := by omega
    simp only [A,F,ph,ph'];omega
  · have ph' : (h-7+s)%6=0 := by omega
    simp only [A,F,ph,ph'];omega
  · have ph' : (h-7+s)%6=1 := by omega
    simp only [A,F,ph,ph'];omega
  · have ph' : (h-7+s)%6=2 := by omega
    simp only [A,F,ph,ph'];omega
  · have ph' : (h-7+s)%6=3 := by omega
    simp only [A,F,ph,ph'];omega
  · have ph' : (h-7+s)%6=4 := by omega
    simp only [A,F,ph,ph'];omega

theorem label_edge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s h : ℕ) (hh : floor (h+s)≤h) (phase : c%9=(2:ℕ)^s%9)
    (paid : W (C c s h)<W X) : P (M c h) ↔ P (M c (h-7)) := by
  obtain ⟨pos,unit,fee,cl,pl,cu,pu,lo,hi⟩ := donor c s h hh phase
  exact (sameLabel inv lo).symm.trans ((below _ pos unit paid).trans (sameLabel inv hi))

theorem tail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s h : ℕ) (hc : 0<c) (hh : 26≤h) (phase : c%9=(2:ℕ)^s%9)
    (paid : 33≤h → W (C c s h)<W X) :
    ∃ j, 26≤j ∧ j≤32 ∧ j%7=h%7 ∧ (P (M c h) ↔ P (M c j)) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases stop : h<33
    · exact ⟨h,hh,by omega,rfl,Iff.rfl⟩
    · have h33 : 33≤h := by omega
      have edge := label_edge inv below c s h (by have := floor_le (h+s);omega) phase (paid h33)
      obtain ⟨j,jl,ju,jm,he⟩ := ih (h-7) (by omega) (by omega) (fun ht =>
        (cheaper c s h hc (by omega) phase).trans (paid h33))
      exact ⟨j,jl,ju,by omega,edge.trans he⟩

/-- Seven new low-baseline c=7 terminal labels; exact shortcut clocks. -/
theorem seven_terminal (h : ℕ) (hl : 26≤h) (hu : h≤32) :
    shortcutStep^[(if h≤27 then h+282 else if h≤29 then h+431 else if h≤31 then h+217 else 463)] (M 7 h)=1 := by
  interval_cases h <;> decide +kernel

theorem seven_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (h : ℕ) (hh : 26≤h) (paid : 33≤h → W (C 7 4 h)<W X) :
    P (7*3^h-1) ↔ P 1 := by
  obtain ⟨j,jl,ju,_,edge⟩ := tail inv below 7 4 h (by decide) hh (by decide) paid
  have endLabel := sameLabel inv (j:=0) (b:=1) (seven_terminal j jl ju)
  exact (sameLabel inv (j:=0) (b:=7*3^h-1) (tower 7 h (by decide))).symm.trans (edge.trans endLabel)

#print axioms donor
#print axioms exact_price
#print axioms cheaper
#print axioms label_edge
#print axioms tail
#print axioms seven_terminal
#print axioms seven_paid
end CollatzConjecture.CofactorLowRelayNow
