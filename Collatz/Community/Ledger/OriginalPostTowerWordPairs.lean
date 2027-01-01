import Collatz.Community.Ledger.OriginalRowZeroNativeFork
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords
import Collatz.Community.Ledger.OriginalTerminatingPairSlope
import Collatz.Community.Ledger.TowerDescentPlacement

/-! # Uniform parity words after two ordinary tower tops

Fable identified the formal evaluation at minus one and the two
length-eight words on the unfavorable half-companion branch. The
ordinary realization below uses the ledger's physical parity words
and the time-four specialization of the half-companion switch.
-/
namespace CollatzConjecture.OriginalPostTowerWordPairs
open Function
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff itinerary)
open private vtwo from Collatz.Community.Ledger.OriginalTerminatingPairSlope
open private forms from Collatz.Community.Ledger.OriginalRowZeroNativeFork
open private shortcutIterate_oddPrefixAffine from Collatz.Ledger.AllOddExitSwitch
open private linear_class division_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 8000

/-- The formal affine map applies every prescribed bit, even when its
argument is rational and the ordinary parity test does not apply. -/
def formal (w : List Bool) (x : ℚ) : ℚ := (3^(odds w)*x+offset w)/2^w.length
private def slope (w : List Bool) : ℚ := 3^(odds w)/2^w.length

def top (h x : ℕ) := 3^h*(x+1)-1
@[simp] theorem top_one (x : ℕ) : top 1 x=3*x+2 := by unfold top;omega
def Rule (h : ℕ) (u v : List Bool) : Prop :=
  u.length=v.length ∧ odds v=odds u+h ∧ formal u (-1)=formal v (-1)
def Contact (h : ℕ) (u v : List Bool) (x : ℕ) : Prop :=
  ∃ y, Route u (top h x) y ∧ Route v x y

private theorem centered (w : List Bool) (x : ℚ) :
    formal w x=slope w*(x+1)+formal w (-1) := by unfold formal slope;ring
private theorem stretch (h : ℕ) (w : List Bool) (x : ℚ) :
    formal w (3^h*(x+1)-1)=(slope w*3^h)*(x+1)+formal w (-1) := by
  rw [centered w (3^h*(x+1)-1)];ring

private theorem slopes {h : ℕ} {u v : List Bool} :
    slope u*3^h=slope v ↔ u.length=v.length ∧ odds v=odds u+h := by
  constructor
  · intro eq
    unfold slope at eq
    field_simp at eq
    have rational : (2:ℚ)^v.length*3^(odds u+h)=2^u.length*3^(odds v) := by
      rw [pow_add];linear_combination eq
    have natural : (2:ℕ)^v.length*3^(odds u+h)=2^u.length*3^(odds v) := by exact_mod_cast rational
    have clocks:=congrArg (fun x:ℕ=>x.factorization 2) natural
    change ((2:ℕ)^v.length*3^(odds u+h)).factorization 2=
      (2^u.length*3^(odds v)).factorization 2 at clocks
    rw [vtwo,vtwo] at clocks
    rw [clocks] at natural
    exact ⟨clocks.symm,(Nat.pow_right_injective (by decide : 2≤3)
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^u.length) natural)).symm⟩
  · rintro ⟨len,gain⟩
    unfold slope
    rw [len,gain,pow_add];ring

private theorem formal_two {h : ℕ} {u v : List Bool} {a b : ℚ} (distinct : a≠b)
    (one : formal u (3^h*(a+1)-1)=formal v a)
    (two : formal u (3^h*(b+1)-1)=formal v b) : Rule h u v := by
  rw [stretch,centered v a] at one
  rw [stretch,centered v b] at two
  have product : (slope u*3^h-slope v)*(a-b)=0 := by linear_combination one-two
  have rate:=sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr distinct))
  obtain ⟨clock,gain⟩:=slopes.mp rate
  rw [rate] at one
  exact ⟨clock,gain,add_left_cancel one⟩

theorem formal_iff (h : ℕ) (u v : List Bool) :
    (∀ x : ℚ, formal u (3^h*(x+1)-1)=formal v x) ↔ Rule h u v := by
  refine ⟨fun all=>formal_two (by decide : (0:ℚ)≠1) (all 0) (all 1),?_⟩
  rintro ⟨clock,gain,minus⟩ x
  rw [stretch,centered v x,(slopes.mpr ⟨clock,gain⟩),minus]

private theorem actual {w : List Bool} {x y : ℕ} (run : Route w x y) : formal w x=(y:ℚ) := by
  unfold formal
  apply (div_eq_iff (by positivity)).mpr
  have e:=(route_iff ..).mp run
  rw [mul_comm (y:ℚ)]
  exact_mod_cast e.symm

private theorem top_cast (h x : ℕ) : (top h x:ℚ)=3^h*((x:ℚ)+1)-1 := by
  unfold top
  have bound : 0<3^h*(x+1) := by positivity
  rw [Nat.cast_sub bound]
  push_cast
  rfl

private theorem at_point {h x : ℕ} {u v : List Bool} (hit : Contact h u v x) :
    formal u (3^h*((x:ℚ)+1)-1)=formal v x := by
  obtain ⟨y,l,r⟩:=hit
  rw [←top_cast,actual l,actual r]

/-- The two sample points only need to carry the stated words. -/
theorem two_contacts {h a b : ℕ} {u v : List Bool} (distinct : a≠b)
    (one : Contact h u v a) (two : Contact h u v b) : Rule h u v :=
  formal_two (by exact_mod_cast distinct) (at_point one) (at_point two)

/-- The affine test gives an actual meeting wherever both words are valid. -/
theorem realize {h x y z : ℕ} {u v : List Bool} (rule : Rule h u v)
    (left : Route u (top h x) y) (right : Route v x z) : y=z := by
  have eq:=((formal_iff h u v).mpr rule) x
  rw [←top_cast,actual left,actual right] at eq
  exact_mod_cast eq

private theorem lift_word {w : List Bool} {x y d : ℕ} (run : Route w x y) (scope : w.length≤d) (t : ℕ) :
    ∃ z, Route w (x+2^d*t) z := by
  let v:=2^(d-w.length)*t
  have step : 2^d*t=2^w.length*v := by
    dsimp only [v];rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le scope]
  refine ⟨y+3^(odds w)*v,(route_iff ..).mpr ?_⟩
  rw [step,Nat.mul_add,(route_iff ..).mp run];ring

/-- The base words persist on the full binary cylinder. Its uniform
meeting test involves no unverified parity assumption at any translate. -/
theorem cylinder_iff {h x y z : ℕ} {u v : List Bool}
    (left : Route u (top h x) y) (right : Route v x z) :
    (∀ t, Contact h u v (x+2^(max u.length v.length)*t)) ↔ Rule h u v := by
  let d:=max u.length v.length
  constructor
  · intro all
    apply two_contacts (a:=x) (b:=x+2^d)
    · have : 0<(2:ℕ)^d := by positivity
      omega
    · simpa only [Nat.mul_zero,Nat.add_zero] using all 0
    · simpa only [Nat.mul_one,d] using all 1
  · intro rule t
    have shape : top h (x+2^d*t)=top h x+2^d*(3^h*t) := by
      unfold top
      have p : 0<3^h*(x+1) := by positivity
      rw [show 3^h*(x+2^d*t+1)=3^h*(x+1)+2^d*(3^h*t) by ring]
      omega
    obtain ⟨a,one⟩:=lift_word left (le_max_left u.length v.length) (3^h*t)
    obtain ⟨b,two⟩:=lift_word right (le_max_right u.length v.length) t
    change Route u (top h x+2^d*(3^h*t)) a at one
    rw [←shape] at one
    exact ⟨a,one,realize rule one two ▸ two⟩

def sourceWord := [false,true,false,false,false,false,false,true]
def companionWord := [false,false,false,true,true,true,false,false]

theorem eight_words (t : ℕ) :
    Route sourceWord (3*(184+256*t)+2) (20+27*t) ∧
    Route companionWord (184+256*t) (20+27*t) := by
  constructor <;> apply (route_iff ..).mpr <;>
    norm_num [sourceWord,companionWord,odds,offset] <;> ring

theorem eight_formal : odds sourceWord=2 ∧ odds companionWord=3 ∧
    formal sourceWord (-1)=125/256 ∧ formal companionWord (-1)=125/256 := by decide +kernel

/-- The shorter word itself requires the stated binary residue. -/
theorem word_address {x y : ℕ} (run : Route companionWord x y) : x ≡ 184 [MOD 256] := by
  have eq : 256*y=27*x+152 := (route_iff ..).mp run
  have z : 27*x+152 ≡ 0 [MOD 256] := Nat.modEq_zero_iff_dvd.mpr ⟨y,eq.symm⟩
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 256 27)
    (Nat.ModEq.add_right_cancel' 152 (z.trans (by decide : 0 ≡ 27*184+152 [MOD 256])))

private def apart (s r : ℕ) : Prop :=
  (T^[s] (3*r+2)<T^[s] r ∧ 3*shortcutSlope s (3*r+2)≤ shortcutSlope s r) ∨
  (T^[s] r<T^[s] (3*r+2) ∧ shortcutSlope s r≤3*shortcutSlope s (3*r+2))

private theorem apart_lift {s r : ℕ} (sep : apart s r) (t : ℕ) :
    T^[s] (3*(r+2^s*t)+2)≠T^[s] (r+2^s*t) := by
  rw [show 3*(r+2^s*t)+2=3*r+2+2^s*(3*t) by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutSlope s (3*r+2)*(3*t)=(3*shortcutSlope s (3*r+2))*t by ring]
  rcases sep with ⟨base,rate⟩|⟨base,rate⟩
  · exact (Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t rate)).ne
  · exact (Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t rate)).ne'

private theorem seven_table : ∀ r : Fin 128, r.val%4=0 → apart 7 r.val := by
  unfold apart;decide +kernel
private theorem eight_table : ∀ r : Fin 256, r.val%4=0 → r.val≠184 → apart 8 r.val := by
  unfold apart;decide +kernel

/-- The entire unfavorable branch misses at each synchronized time
through seven, including isolated representatives. -/
theorem before_eight {x i : ℕ} (bad : x%4=0) (early : i≤7) : T^[i] (3*x+2)≠T^[i] x := by
  have full:=Nat.mod_add_div x 128
  have sep:=apart_lift (seven_table ⟨x%128,Nat.mod_lt _ (by decide)⟩ (show (x%128)%4=0 by omega)) (x/128)
  change T^[7] (3*(x%128+128*(x/128))+2)≠T^[7] (x%128+128*(x/128)) at sep
  rw [full] at sep
  intro hit
  apply sep
  rw [show 7=(7-i)+i by omega,iterate_add_apply,iterate_add_apply,hit]

theorem eight_iff {x : ℕ} (bad : x%4=0) : T^[8] (3*x+2)=T^[8] x ↔ x%256=184 := by
  have full:=Nat.mod_add_div x 256
  constructor
  · intro hit
    by_contra ne
    have sep:=apart_lift (eight_table ⟨x%256,Nat.mod_lt _ (by decide)⟩ (show (x%256)%4=0 by omega) ne) (x/256)
    change T^[8] (3*(x%256+256*(x/256))+2)≠T^[8] (x%256+256*(x/256)) at sep
    rw [full] at sep
    exact sep hit
  · intro rem
    rw [rem] at full
    obtain ⟨one,two⟩:=eight_words (x/256)
    have hit:(T^[8] (3*(184+256*(x/256))+2))=T^[8] (184+256*(x/256)) :=
      (itinerary one).1.trans (itinerary two).1.symm
    rwa [full] at hit

theorem tops {k g w : ℕ} (row : 243*k+17=2^g*w) (positive : 0<w) :
    T^[g+6] (4*(10+144*k)-1)=3*(3^(g+1)*w-1)+2 ∧
    T^[g+1] (33+486*k)=3^(g+1)*w-1 := by
  obtain ⟨source,partner⟩:=forms row
  refine ⟨?_,by rw [partner,shortcutIterate_oddPrefixAffine _ _ positive]⟩
  rw [show g+6=((g+1)+1)+4 by omega,iterate_add_apply,source,shortcutIterate_oddPrefixAffine _ _ positive,
    pow_succ]
  have p : 0<3^(g+1)*w := by positivity
  rw [show 3^(g+1)*3*w=3*(3^(g+1)*w) by ring]
  omega

theorem native_eight_iff {k g w : ℕ} (row : 243*k+17=2^g*w) (bad : (3^(g+1)*w)%4=1) :
    T^[g+14] (4*(10+144*k)-1)=T^[g+9] (33+486*k) ↔ (3^(g+1)*w)%256=185 := by
  have positive : 0<w := by
    by_contra! no
    have z : w=0 := by omega
    simp [z] at bad
  obtain ⟨a,b⟩:=tops row positive
  rw [show g+14=8+(g+6) by omega,show g+9=8+(g+1) by omega,iterate_add_apply T 8 (g+6),iterate_add_apply T 8 (g+1),a,b,
    eight_iff (by omega : (3^(g+1)*w-1)%4=0)]
  omega

/-- At tower height zero the 8-step comparison already gives an
unbounded native progression. -/
theorem native_ray {k : ℕ} (phase : k%256=246) :
    T^[14] (4*(10+144*k)-1)=T^[9] (33+486*k) := by
  apply (native_eight_iff (g:=0) (w:=243*k+17) (by simp) (by change (3*(243*k+17))%4=1;omega)).mpr
  change (3*(243*k+17))%256=185
  omega

/-- At every exact height there is one full native binary residue
modulo `2^(g+8)` admitting the first unfavorable contact. -/
theorem native_class (g : ℕ) : ∃ r<2^(g+8), ∀ k,
    (∃ w, 243*k+17=2^g*w ∧ (3^(g+1)*w)%4=1 ∧
      T^[g+14] (4*(10+144*k)-1)=T^[g+9] (33+486*k)) ↔ k ≡ r [MOD 2^(g+8)] := by
  obtain ⟨s,_,select⟩:=linear_class (b:=0) (t:=185) (p:=256) (a:=3^(g+1)) (by decide)
    ((by decide : Nat.Coprime 256 3).pow_right _)
  have co : (2^g*256).Coprime 243 :=
    ((by decide : Nat.Coprime 2 243).pow_left g).mul_left (by decide : Nat.Coprime 256 243)
  obtain ⟨r,small,chart⟩:=division_class (b:=17) (s:=s) (by positivity : 0<(2:ℕ)^g) (by decide : 0<256) co
  have size : 2^g*256=2^(g+8) := by rw [pow_add];rfl
  rw [size] at small chart
  refine ⟨r,small,fun k=>?_⟩
  rw [←chart k]
  have pick (w : ℕ) : (3^(g+1)*w)%256=185 ↔ w ≡ s [MOD 256] := by
    simpa only [Nat.zero_add,Nat.ModEq,show 185%256=185 by decide] using select w
  constructor
  · rintro ⟨w,row,bad,hit⟩
    exact ⟨w,row,(pick w).mp ((native_eight_iff row bad).mp hit)⟩
  · rintro ⟨w,row,near⟩
    have bits:=(pick w).mpr near
    have bad : (3^(g+1)*w)%4=1 := by omega
    exact ⟨w,row,bad,(native_eight_iff row bad).mpr bits⟩

/-- All points of the prescribed parent progression carry these binary
digits at their actual shorter tower top. -/
def Profile (A M r : ℕ) : Prop := ∀ t, ∃ k g w,
  A+M*t=10+144*k ∧ 243*k+17=2^g*w ∧ Odd w ∧ (3^(g+1)*w-1)%256=r

private theorem profile {A M r k d g w e : ℕ}
    (anchor : A=10+144*k) (step : M=144*d) (row : 243*k+17=2^g*w)
    (slope_eq : 243*d=2^g*(256*e)) (odd : Odd w) (phase : (3^(g+1)*w-1)%256=r) : Profile A M r := by
  intro t
  refine ⟨k+d*t,g,w+256*(e*t),?_,?_,?_,?_⟩
  · rw [anchor,step];ring
  · calc
      _ = (243*k+17)+(243*d)*t := by ring
      _ = _ := by rw [row,slope_eq];ring
  · have parity:=Nat.odd_iff.mp odd
    exact Nat.odd_iff.mpr (by omega)
  · have wp : 0<w := by have h:=Nat.odd_iff.mp odd;omega
    have pos : 0<3^(g+1)*w := by positivity
    have shift : 3^(g+1)*(w+256*(e*t))-1=3^(g+1)*w-1+256*(3^(g+1)*e*t) := by
      rw [show 3^(g+1)*(w+256*(e*t))=3^(g+1)*w+256*(3^(g+1)*e*t) by ring]
      omega
    rwa [shift,Nat.add_mul_mod_self_left]

theorem four_addresses : Profile 55659178 573308928 252 ∧ Profile 529485850 573308928 104 ∧
    Profile 63819802 573308928 104 ∧ Profile 4753450 26873856 84 := by
  refine ⟨profile (k:=386522) (d:=3981312) (g:=0) (w:=93924863) (e:=3779136) ?_ ?_ ?_ ?_ ?_ ?_,
    profile (k:=3676985) (d:=3981312) (g:=2) (w:=223376843) (e:=944784) ?_ ?_ ?_ ?_ ?_ ?_,
    profile (k:=443193) (d:=3981312) (g:=2) (w:=26923979) (e:=944784) ?_ ?_ ?_ ?_ ?_ ?_,
    profile (k:=33010) (d:=186624) (g:=0) (w:=8021447) (e:=177147) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

private theorem opposite (s : ℕ) : T^[s] 1≠T^[s] 2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [iterate_succ_apply,iterate_succ_apply,show T 1=2 by decide,show T 2=1 by decide]
    exact Ne.symm ih

private def Split (s a b : ℕ) : Prop :=
  (T^[s] a=1 ∧ T^[s] b=2) ∨ (T^[s] a=2 ∧ T^[s] b=1)

private theorem never {s a b : ℕ} (split : Split s a b) (i : ℕ) : T^[i] a≠T^[i] b := by
  intro hit
  let m:=max s i
  have late : T^[m] a=T^[m] b := by
    rw [show m=(m-i)+i by dsimp only [m];omega,iterate_add_apply,iterate_add_apply,hit]
  rw [show m=(m-s)+s by dsimp only [m];omega,iterate_add_apply,iterate_add_apply] at late
  rcases split with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at late
  · exact opposite _ late
  · exact opposite _ late.symm

/-- At least one member of this full progression never meets after
any equal number of steps past its two respective tower tops. -/
def PermanentMiss (A M : ℕ) : Prop := ∃ t k g w,
  A+M*t=10+144*k ∧ 243*k+17=2^g*w ∧ Odd w ∧
  ∀ s, T^[s+(g+6)] (4*(10+144*k)-1)≠T^[s+(g+1)] (33+486*k)

private theorem witness {A M t k g w s : ℕ} (addr : A+M*t=10+144*k)
    (row : 243*k+17=2^g*w) (odd : Odd w)
    (ends : Split s (3*(3^(g+1)*w-1)+2) (3^(g+1)*w-1)) : PermanentMiss A M := by
  have wp : 0<w := by have h:=Nat.odd_iff.mp odd;omega
  obtain ⟨left,right⟩:=tops row wp
  refine ⟨t,k,g,w,addr,row,odd,fun i=>?_⟩
  rw [iterate_add_apply T i (g+6),iterate_add_apply T i (g+1),left,right]
  exact never ends i

/-- The witnesses enter opposite phases of the ordinary 1,2 cycle
at post-top clocks 298, 224, 204, and 177 respectively. -/
theorem four_permanent : PermanentMiss 55659178 573308928 ∧ PermanentMiss 529485850 573308928 ∧
    PermanentMiss 63819802 573308928 ∧ PermanentMiss 4753450 26873856 := by
  refine ⟨witness (t:=3) (k:=12330458) (g:=0) (w:=2996301311) (s:=298) ?_ ?_ ?_ ?_,
    witness (t:=1) (k:=7658297) (g:=2) (w:=465241547) (s:=224) ?_ ?_ ?_ ?_,
    witness (t:=0) (k:=443193) (g:=2) (w:=26923979) (s:=204) ?_ ?_ ?_ ?_,
    witness (t:=0) (k:=33010) (g:=0) (w:=8021447) (s:=177) ?_ ?_ ?_ ?_⟩ <;>
    first | decide +kernel | unfold Split;decide +kernel

/-- A fixed post-top clock succeeds for every member of this subclass
of the original parent progression. The height is exact. -/
def NativeHits (A M r d g s : ℕ) : Prop := ∀ t, ∃ k w,
  A+M*(r+d*t)=10+144*k ∧ 243*k+17=2^g*w ∧ Odd w ∧
    T^[s+(g+6)] (4*(10+144*k)-1)=T^[s+(g+1)] (33+486*k)

private theorem two_values {i j n p u v : ℕ} (left : 2^i∣u) (right : 2^j∣v)
    (first : T^[i] n=T^[j] p) (second : T^[i] (n+u)=T^[j] (p+v)) (t : ℕ) :
    T^[i] (n+u*t)=T^[j] (p+v*t) := by
  obtain ⟨a,rfl⟩:=left
  obtain ⟨b,rfl⟩:=right
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,first] at second
  have rate:=Nat.add_left_cancel second
  rw [Nat.mul_assoc,Nat.mul_assoc (2^j),shortcutIterate_add_pow,shortcutIterate_add_pow,first,
    ←Nat.mul_assoc,←Nat.mul_assoc (shortcutSlope j p),rate]

private theorem subray {A M r D g s k d w e : ℕ}
    (chart : A+M*r=10+144*k ∧ M*D=144*d)
    (height : 243*k+17=2^g*w ∧ 243*d=2^g*(2*e) ∧ Odd w)
    (bits : 2^(s+(g+6))∣576*d ∧ 2^(s+(g+1))∣486*d)
    (first : T^[s+(g+6)] (39+576*k)=T^[s+(g+1)] (33+486*k))
    (second : T^[s+(g+6)] ((39+576*k)+576*d)=T^[s+(g+1)] ((33+486*k)+486*d)) :
    NativeHits A M r D g s := by
  intro t
  obtain ⟨h,j⟩:=chart
  obtain ⟨at_zero,step,odd⟩:=height
  refine ⟨k+d*t,w+2*(e*t),?_,?_,?_,?_⟩
  · calc
      _ = A+M*r+(M*D)*t := by ring
      _ = _ := by rw [h,j];ring
  · calc
      _ = (243*k+17)+(243*d)*t := by ring
      _ = _ := by rw [at_zero,step];ring
  · exact Nat.odd_iff.mpr (by have old:=Nat.odd_iff.mp odd;omega)
  · have hit:=two_values bits.1 bits.2 first second t
    rw [show 4*(10+144*(k+d*t))-1=39+576*(k+d*t) by omega]
    convert hit using 1 <;> congr 1 <;> ring

/-- Each of the four quoted profiles nevertheless has a full later
contact subclass, with its own explicitly fixed native clock. -/
theorem four_subclasses :
    NativeHits 55659178 573308928 13 16 0 18 ∧
    NativeHits 529485850 573308928 43606 65536 2 28 ∧
    NativeHits 63819802 573308928 993 8192 2 25 ∧
    NativeHits 4753450 26873856 116713 131072 0 25 := by
  refine ⟨subray (k:=52143578) (d:=63700992) (w:=12670889471) (e:=7739670528) ?_ ?_ ?_ ?_ ?_,
    subray (k:=173612768057) (d:=260919263232) (w:=10546975659467) (e:=7925422620672) ?_ ?_ ?_ ?_ ?_,
    subray (k:=3953886009) (d:=32614907904) (w:=240198575051) (e:=990677827584) ?_ ?_ ?_ ?_ ?_,
    subray (k:=21781479922) (d:=24461180928) (w:=5292899621063) (e:=2972033482752) ?_ ?_ ?_ ?_ ?_⟩ <;>
    decide +kernel

#print axioms two_contacts
#print axioms cylinder_iff
#print axioms before_eight
#print axioms native_eight_iff
#print axioms native_class
#print axioms four_addresses
#print axioms four_permanent
#print axioms four_subclasses
end CollatzConjecture.OriginalPostTowerWordPairs
