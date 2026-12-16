import Collatz.Community.Ledger.K24Round
/-! The two armcomp20 signed-offset cuts, depth 34 only. Each free port
match has the same terminal intercept. The packed check verifies preservation
of intercept-set membership on every permitted paid edge. -/


/-! Evaluate many independent shortcut trajectories in one natural number.
Each base-2^256 digit holds one starting value. Bit 240 records the final
nonmembership test. All computations reduce with ordinary kernel arithmetic. -/
namespace CollatzConjecture.K24Lanes
open Function
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option Elab.async false

def D : ℕ := 2^256
def H : ℕ := 2^240
def push (a b : ℕ) := a+D*b

theorem Dpos : 0<D := by decide
theorem push_eq (x : ℕ) : push (x%D) (x/D) = x := Nat.mod_add_div x D

theorem split {a b : ℕ} (ha : a<D) : push a b % D = a ∧ push a b / D = b := by
  unfold push
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ Dpos,
      Nat.div_eq_of_lt ha,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem push_inj {a b x y : ℕ} (ha : a<D) (hb : b<D) (h : push a x=push b y) :
    a=b ∧ x=y := by
  have f := split (b:=x) ha
  rw [h] at f
  exact ⟨f.1.symm.trans (split hb).1,f.2.symm.trans (split hb).2⟩

theorem and_push {a b : ℕ} (ha : a<D) (hb : b<D) (x y : ℕ) :
    push a x &&& push b y = push (a &&& b) (x &&& y) := by
  conv => lhs; rw [←push_eq (push a x &&& push b y)]
  have hm : ∀ i j : ℕ, (i &&& j)%D=(i%D &&& j%D) := fun _ _ => Nat.and_mod_two_pow
  have hd : ∀ i j : ℕ, (i &&& j)/D=(i/D &&& j/D) := fun _ _ => Nat.and_div_two_pow
  rw [hm,hd,(split ha).1,(split ha).2,(split hb).1,(split hb).2]

theorem xor_push {a b : ℕ} (ha : a<D) (hb : b<D) (x y : ℕ) :
    push a x ^^^ push b y = push (a ^^^ b) (x ^^^ y) := by
  conv => lhs; rw [←push_eq (push a x ^^^ push b y)]
  have hm : ∀ i j : ℕ, (i ^^^ j)%D=(i%D ^^^ j%D) := fun _ _ => Nat.xor_mod_two_pow
  have hd : ∀ i j : ℕ, (i ^^^ j)/D=(i/D ^^^ j/D) := fun _ _ => Nat.xor_div_two_pow
  rw [hm,hd,(split ha).1,(split ha).2,(split hb).1,(split hb).2]

theorem push_add (a b x y : ℕ) : push a x + push b y = push (a+b) (x+y) := by
  unfold push
  ring
theorem push_mul (a x c : ℕ) : push a x * c = push (a*c) (x*c) := by
  unfold push
  ring
theorem mul_push (c a x : ℕ) : c * push a x = push (c*a) (c*x) := by
  unfold push
  ring

def step (o x : ℕ) :=
  let p := x &&& o
  (x-p)/2 + ((x+o) &&& (p*(H-1)))

theorem half_push (a x o : ℕ) :
    (push a x - push (a &&& 1) (x &&& o))/2 =
      push (a/2) ((x-(x &&& o))/2) + D*((x-(x &&& o))%2)/2 := by
  have low : a &&& 1=a%2 := Nat.and_two_pow_sub_one_eq_mod a 1
  have le : x &&& o ≤ x := Nat.and_le_left
  have he := Nat.mod_add_div (x-(x &&& o)) 2
  unfold push D
  rw [low]
  omega

/-- One extra high digit makes the tail mask odd also at the empty list. -/
def ones : ℕ → ℕ
  | 0 => 1
  | n+1 => push 1 (ones n)

theorem odd_mask (n x : ℕ) : (x-(x &&& ones n))%2=0 := by
  have h : ones n%2=1 := by
    cases n with
    | zero => rfl
    | succ n => rw [ones,push,D]; omega
  have e : (x &&& ones n)%2=x%2 := by
    change (x &&& ones n)%2^1=x%2
    rw [Nat.and_mod_two_pow, pow_one,h,Nat.and_one_is_mod,Nat.mod_mod]
  have le : x &&& ones n ≤ x := Nat.and_le_left
  omega

theorem step_push {a : ℕ} (ha : a<2^239) (n x : ℕ) :
    step (ones (n+1)) (push a x) = push (shortcutStep a) (step (ones n) x) := by
  have ax : a<D := by unfold D; omega
  have ap : a+1<H := by unfold H; omega
  have ah : (a &&& 1)*(H-1)<D := by rw [Nat.and_one_is_mod]; unfold H D; omega
  simp only [step,show ones (n+1)=push 1 (ones n) by rfl,and_push ax (by decide : 1<D),half_push,odd_mask,
    Nat.mul_zero,Nat.zero_div,Nat.add_zero,push_add,push_mul,
    and_push (by unfold D;omega : a+1<D) ah]
  unfold shortcutStep
  simp only [Nat.even_iff,Nat.and_one_is_mod]
  split
  next e => rw [e,zero_mul,Nat.and_zero,Nat.add_zero]
  next e =>
    rw [show a%2=1 by omega,one_mul,show (a+1) &&& (H-1)=a+1 from
      Nat.and_two_pow_sub_one_of_lt_two_pow ap,show a/2+(a+1)=(3*a+1)/2 by omega]

def many (o : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => many o n (step o x)

theorem grow (a : ℕ) : shortcutStep a+1 ≤ 2*(a+1) := by
  unfold shortcutStep
  split <;> omega

theorem many_push {a k : ℕ} (ha : (a+1)*2^k≤2^239) (n x : ℕ) :
    many (ones (n+1)) k (push a x) =
    push (shortcutStep^[k] a) (many (ones n) k x) ∧ shortcutStep^[k] a < H := by
  induction k generalizing a x with
  | zero =>
    rw [pow_zero,mul_one] at ha
    exact ⟨rfl,by rw [iterate_zero_apply];unfold H;omega⟩
  | succ k ih =>
    have ax : a<2^239 := Nat.lt_of_succ_le
      ((Nat.le_mul_of_pos_right (a+1) (Nat.two_pow_pos _)).trans ha)
    have small : (shortcutStep a+1)*2^k≤2^239 := by
      rw [pow_succ,←Nat.mul_assoc] at ha
      exact le_trans (Nat.mul_le_mul_right _ (grow a)) (by rw [mul_assoc,mul_comm 2];exact ha)
    rw [many,step_push ax,many,iterate_succ_apply]
    exact ih small _

def mask (o x : ℕ) : List ℕ → ℕ
  | [] => H*o
  | c::cs => ((x ^^^ (c*o))+(H-1)*o) &&& mask o x cs

def outside (a : ℕ) (cs : List ℕ) := if a ∈ cs then 0 else H

theorem flag {a c : ℕ} (ha : a<H) (hc : c<H) :
    ((a ^^^ c)+(H-1)) &&& H = if a=c then 0 else H := by
  have hy : a ^^^ c < H := Nat.xor_lt_two_pow ha hc
  rw [H,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  unfold H at hy
  split
  next e => subst c;rw [Nat.xor_self];decide
  next e =>
    have hn : a ^^^ c ≠ 0 := mt Nat.xor_eq_zero_iff.mp e
    rw [show ((a ^^^ c)+(2^240-1))/2^240%2=1 by omega]
    rfl

theorem mask_push {a : ℕ} (ha : a<H) (o x : ℕ) {cs : List ℕ} (hc : ∀ c∈cs, c<H) :
    mask (push 1 o) (push a x) cs=push (outside a cs) (mask o x cs) := by
  induction cs with
  | nil => rw [mask,mask,mul_push,mul_one];simp [outside]
  | cons c cs ih =>
    have cc := hc c (List.mem_cons_self ..)
    have ax : a<D := by unfold H at ha;unfold D;omega
    have cx : c<D := by unfold H at cc;unfold D;omega
    have hy : a ^^^ c < H := Nat.xor_lt_two_pow ha cc
    have short : outside a cs < D := by unfold outside H D;split <;> decide
    have small : (a ^^^ c)+(H-1)<D := by unfold H at *;unfold D;omega
    rw [mask,ih (fun v h=>hc v (List.mem_cons_of_mem _ h)),mul_push,mul_push,
      mul_one,mul_one,xor_push ax cx,push_add,and_push small short,mask]
    by_cases h : a∈cs
    · simp [outside,h]
    · simp only [outside,h,ite_false,flag ha cc,List.mem_cons,or_false]

variable {α : Type}
def pack (f : α → ℕ) : List α → ℕ
  | [] => 0
  | i::is => push (f i) (pack f is)

def flags (k : ℕ) (cs : List ℕ) (f : α → ℕ) (xs : List α) :=
  let o := ones xs.length
  mask o (many o k (pack f xs)) cs

theorem flags_cons {k : ℕ} {cs : List ℕ} {f : α → ℕ} {a : α} (xs : List α)
    (hc : ∀ c∈cs, c<H) (ha : (f a+1)*2^k≤2^239) :
    flags k cs f (a::xs) =
      push (outside (shortcutStep^[k] (f a)) cs) (flags k cs f xs) := by
  have p := many_push ha xs.length (pack f xs)
  simp only [flags,List.length_cons,pack,p.1]
  rw [ones,mask_push p.2 _ _ hc]

theorem outside_small (x : ℕ) (cs : List ℕ) : outside x cs < D := by
  unfold outside H D
  split <;> decide

/-- Equality of two packed flags certifies preservation of membership for
every transition, including transitions which are used in reverse. -/
theorem sound {k : ℕ} {cs : List ℕ} {f g : α → ℕ} {xs : List α}
    (hc : ∀ c∈cs, c<H)
    (size : ∀ i∈xs, (f i+1)*2^k≤2^239 ∧ (g i+1)*2^k≤2^239)
    (eq : flags k cs f xs = flags k cs g xs) :
    ∀ i∈xs, shortcutStep^[k] (f i) ∈ cs ↔ shortcutStep^[k] (g i) ∈ cs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨left,right⟩ := size a (List.mem_cons_self ..)
    rw [flags_cons xs hc left,flags_cons xs hc right] at eq
    obtain ⟨one,rest⟩ := push_inj (outside_small _ _) (outside_small _ _) eq
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · unfold outside at one
      split at one <;> split at one <;> simp_all only [iff_self,show H ≠ 0 by decide,show 0 ≠ H by decide]
    · exact ih (fun j hj=>size j (List.mem_cons_of_mem _ hj)) rest i h

#print axioms sound
end CollatzConjecture.K24Lanes

namespace CollatzConjecture.K24Barrier
open K24Tickets K24Arm K24Roundtrip K24Lanes
open NativeUpperPathAPI (Form value upper)
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
set_option Elab.async false

def c0 : List ℕ := [65855424876542567041150, 197566274629627701123365, 592698823888883103370088, 592698823888883103370091, 1778096471666649310109990, 1778096471666649310109996, 1778096471666649310110271, 1778096471666649310110293, 1778096471666649310110578, 1778096471666649310110956, 5334289414999947930329111, 5334289414999947930329984, 5334289414999947930330695, 5334289414999947930332069, 5334289414999947930332917, 16002868244999843790992555, 16002868244999843790992767, 16002868244999843790998753, 48008604734999531372969848, 48008604734999531372976895, 48008604734999531372977085, 48008604734999531372977087, 48008604734999531372977658, 144025814204998594118883307, 144025814204998594118934806, 144025814204998594118988742, 432077442614995782356798867, 432077442614995782356859046, 432077442614995782356870309, 1296232327844987347070177288, 1296232327844987347070183650, 1296232327844987347070386447, 1296232327844987347070719750, 1296232327844987347070886919, 3888696983534962041210527555, 11666090950604886123629762750, 11666090950604886123633457412, 11666090950604886123633480413, 11666090950604886123633578600, 11666090950604886123638070221, 34998272851814658370902887684, 34998272851814658370914210670, 104994818555443975112684474456, 104994818555443975112700870524, 104994818555443975112701190939, 104994818555443975112702128645, 314984455666331925337997790833, 314984455666331925338055285398, 314984455666331925338097060818, 314984455666331925338103557942, 314984455666331925338184898871, 944953366998995776014160983893, 944953366998995776014310468099, 944953366998995776014320212733, 2834860100996987328042497568566, 25513740908972885952386246639672, 25513740908972885952386311537016]
def c1 : List ℕ := [35943008722715375842361, 107829026168146127527051, 107829026168146127527085, 107829026168146127527169, 323487078504438382581244, 323487078504438382581248, 970461235513315147744048, 2911383706539945443229521, 2911383706539945443230397, 2911383706539945443231105, 2911383706539945443231197, 2911383706539945443231254, 2911383706539945443231261, 2911383706539945443231332, 2911383706539945443232478, 8734151119619836329693749, 8734151119619836329693985, 8734151119619836329699980, 26202453358859508989080772, 26202453358859508989081006, 26202453358859508989081098, 26202453358859508989081344, 26202453358859508989088025, 26202453358859508989099501, 78607360076578526967220604, 78607360076578526967241745, 235822080229735580901728662, 235822080229735580901731434, 235822080229735580901732046, 235822080229735580901803488, 235822080229735580901895486, 235822080229735580901899513, 707466240689206742704749302, 707466240689206742704975391, 707466240689206742705183696, 707466240689206742705193628, 707466240689206742705193632, 707466240689206742705193896, 707466240689206742705196139, 707466240689206742705698217, 2122398722067620228114319533, 2122398722067620228115551081, 2122398722067620228117088691, 6367196166202860684346625908, 6367196166202860684346661510, 6367196166202860684346676263, 6367196166202860684346774450, 6367196166202860684349673600, 6367196166202860684351266071, 19101588498608582053034374328, 19101588498608582053034412368, 19101588498608582053040227873, 57304765495825746159103857782, 57304765495825746159120683620, 57304765495825746159121008508, 57304765495825746159127425700, 171914296487477238477254078779, 171914296487477238477353348765, 171914296487477238477359845888, 171914296487477238477361884410, 171914296487477238477441186817, 515742889462431715432088021645, 1547228668387295146295789543198, 4641686005161885438887412480256, 4641686005161885438888713987450, 41775174046456968949998212582077]
def r0 : ℕ := 14183753728
def r1 : ℕ := 7741302784
def slots : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, x, i =>
    cond (Nat.beq x 0) [] <|
    let tail := slots n (x / 32) (i+1)
    cond (Nat.beq (x%32) 0) tail (i::tail)

def onRow (e : Entry) (k : ℕ) : Raw := ⟨e.1,e.2.1,e.2.2.1,k⟩
def make (e : Entry) (k : ℕ) : List Form :=
  let r := onRow e k
  let y := r.a
  cond (Nat.blt y (cap*A)) [⟨y,r.s,r.g.p+r.i⟩] []
def expandRow (e : Entry) (t : ℕ) : List Form :=
  let k := 5*t
  make e k ++ make e (k+1) ++ make e (k+2) ++ make e (k+3) ++ make e (k+4)
def packet (e : Entry) := (slots 169 e.2.2.2 0).flatMap (expandRow e)
def input (r : ℕ) (f : Form) := 2^(60-f.e)*(f.a+f.s*r)
def out (r : ℕ) (f : Form) := 2^(60-f.e)*(9*(f.a+f.s*r)-1)
def check (xs : List Form) (r : ℕ) (cs : List ℕ) :=
  Nat.beq (flags 94 cs (input r) xs) (flags 94 cs (out r) xs)
def sizeOk (f : Form) :=
  decide (f.e≤60 ∧ f.a<cap*A ∧ f.s≤cap*M ∧ 0<f.a ∧ 48≤f.e)
def test (e : Entry) :=
  let xs := packet e
  xs.all sizeOk && check xs r0 c0 && check xs r1 c1

def sub (i n : ℕ) := ((table.drop i).take n).all test

def asForm (r : Raw) : Form := ⟨r.a,r.s,r.g.p+r.i⟩

/-- Same gate and exponents as a frozen receipt, any of the five signed
offsets, with the strict intercept price. This includes the original row. -/
def Allowed (f : Form) : Prop :=
  ∃ r∈raw, ∃ k : ℕ, r.k/5=k/5 ∧ ({r with k:=k} : Raw).a<cap*A ∧
    f = asForm {r with k:=k}

theorem bits_present {n x z k : ℕ} (h : k∈bits n x z) :
    ∃ i<n, k=z+i ∧ x/2^i%2=1 := by
  induction n generalizing x z with
  | zero => simp [bits] at h
  | succ n ih =>
    rw [bits] at h
    by_cases hx : x=0
    · subst x; simp at h
    have next (mem : k∈bits n (x/2) (z+1)) : ∃ i<n+1, k=z+i ∧ x/2^i%2=1 := by
      obtain ⟨i,hi,e,b⟩:=ih mem
      exact ⟨i+1,by omega,by omega,by rw [pow_succ',←Nat.div_div_eq_div_mul];exact b⟩
    by_cases b : x%2=1
    · simp [hx,b] at h
      rcases h with e|mem
      · exact ⟨0,by omega,by omega,by simpa using b⟩
      · exact next mem
    · exact next (by simpa [hx,b] using h)

theorem slots_complete {n x j : ℕ} (h : j<n) (hx : x/32^j%32≠0) (z : ℕ) :
    z+j∈slots n x z := by
  induction n generalizing x j z with
  | zero => omega
  | succ n ih =>
    have pos : x≠0 := by intro e; simp [e] at hx
    rw [slots]
    cases j with
    | zero =>
      simp only [pow_zero,Nat.div_one] at hx
      simp [pos,hx]
    | succ j =>
      rw [pow_succ',←Nat.div_div_eq_div_mul] at hx
      have mem := ih (by omega : j<n) hx (z+1)
      rw [show z+(j+1)=z+1+j by omega]
      by_cases he : x%32=0 <;> simp [pos,he,mem]

theorem cover {x k : ℕ} (hk : k∈bits 845 x 0) : k/5∈slots 169 x 0 := by
  obtain ⟨i,lim,e,b⟩:=bits_present hk
  rw [Nat.zero_add] at e
  subst i
  have h : x/32^(k/5)%32≠0 := by
    intro dz
    have eq : 2^k = 32^(k/5)*2^(k%5) := by
      conv => lhs; rw [←Nat.div_add_mod k 5]
      rw [pow_add,pow_mul]
      rfl
    rw [eq,←Nat.div_div_eq_div_mul] at b
    let d := x/32^(k/5)
    have he : d%32=0 := dz
    change d/2^(k%5)%2=1 at b
    have sm : k%5<5 := Nat.mod_lt _ (by decide)
    interval_cases hm : k%5 <;> norm_num at b <;> omega
  simpa only [Nat.zero_add] using slots_complete (n:=169) (by omega : k/5<169) h 0

theorem make_mem {e : Entry} {k : ℕ} (ha : (onRow e k).a<cap*A) :
    asForm (onRow e k) ∈ make e k := by
  simp [make,asForm,ha]

theorem allowed_packet {f : Form} (hf : Allowed f) : ∃ e∈table, f∈packet e := by
  obtain ⟨r,hr,k,hk,ha,rfl⟩:=hf
  rw [rows] at hr
  obtain ⟨e,he,mem⟩:=List.mem_flatMap.mp hr
  obtain ⟨i,bit,rfl⟩:=List.mem_map.mp mem
  change i/5=k/5 at hk
  change (onRow e k).a<cap*A at ha
  refine ⟨e,he,List.mem_flatMap.mpr ⟨i/5,cover bit,?_⟩⟩
  change asForm (onRow e k) ∈ expandRow e (i/5)
  have h := make_mem ha
  have ds : k=5*(i/5) ∨ k=5*(i/5)+1 ∨ k=5*(i/5)+2 ∨ k=5*(i/5)+3 ∨ k=5*(i/5)+4 := by omega
  rcases ds with rfl|rfl|rfl|rfl|rfl <;> simp [expandRow,h]


open Function
open NativeUpperPathAPI (side Match)
def label (r : ℕ) (f : Form) := shortcutStep^[f.e+34] (value f r)

theorem padding (k a : ℕ) : shortcutStep^[k] (2^k*a)=a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply,pow_succ',mul_assoc]
    have h (x : ℕ) : shortcutStep (2*x)=x := by
      simp [shortcutStep]
    rw [h,ih]

theorem pad {e : ℕ} (he : e≤60) (a : ℕ) :
    shortcutStep^[94] (2^(60-e)*a)=shortcutStep^[e+34] a := by
  rw [show 94=e+34+(60-e) by omega,iterate_add_apply,padding]

theorem small {f : Form} (h : sizeOk f=true) {r : ℕ} (hr : r≤r0) :
    (input r f+1)*2^94≤2^239 ∧ (out r f+1)*2^94≤2^239 := by
  unfold sizeOk at h
  obtain ⟨_,ha,hs,_,h48⟩:=of_decide_eq_true h
  have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 60-f.e≤12)
  have u := Nat.add_le_add ha.le (Nat.mul_le_mul hs hr)
  have w := Nat.mul_le_mul p u
  have v := Nat.mul_le_mul p ((Nat.sub_le (9*(f.a+f.s*r)) 1).trans (Nat.mul_le_mul_left 9 u))
  unfold input out
  exact ⟨le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right w 1)) (by decide),
    le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right v 1)) (by decide)⟩

theorem preserves {xs : List Form} {r : ℕ} {cs : List ℕ} (hr : r≤r0)
    (hc : ∀ c∈cs, c<H) (size : xs.all sizeOk=true) (ok : check xs r cs=true)
    {f : Form} (hf : f∈xs) :
    label r f ∈ cs ↔ label r (upper f) ∈ cs := by
  unfold check at ok
  have eq : flags 94 cs (input r) xs = flags 94 cs (out r) xs := by simpa using ok
  have h := K24Lanes.sound hc (fun _ h => small (List.all_eq_true.mp size _ h) hr) eq f hf
  have fs := List.all_eq_true.mp size _ hf
  unfold sizeOk at fs
  obtain ⟨he,_,_,ha,_⟩:=of_decide_eq_true fs
  unfold input out at h
  rw [pad he,pad he] at h
  unfold label
  rw [NativeUpperPathAPI.upper_value ha]
  exact h

theorem free {r : ℕ} {f g : Form} (h : Match r 34 f g) : label r f=label r g :=
  h.2.2.1

theorem invariant {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {r : ℕ} {cs : List ℕ}
    (keep : ∀ f : Form, Allowed f → (label r f∈cs ↔ label r (upper f)∈cs))
    {p : List ℕ} {f g : Form}
    (h : NativeUpperPathAPI.check pool r 34 g f p=true) :
    label r f ∈ cs ↔ label r g ∈ cs := by
  induction p generalizing f with
  | nil =>
    have hm : Match r 34 f g := of_decide_eq_true h
    rw [free hm]
  | cons i w ih =>
    by_cases hi : i/2<pool.size
    · simp only [NativeUpperPathAPI.check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at h
      have e (b : Bool) : label r (side b pool[i/2])∈cs ↔
          label r (side (!b) pool[i/2])∈cs := by
        have y := keep _ (used ⟨i/2,hi⟩)
        cases b
        · exact y
        · exact y.symm
      rw [free h.1]
      exact (e _).trans (ih h.2)
    · simp [NativeUpperPathAPI.check,hi] at h

theorem no_word {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {r : ℕ} {cs : List ℕ}
    (keep : ∀ f : Form, Allowed f → (label r f∈cs ↔ label r (upper f)∈cs))
    (cut : label r buyer ∉ cs ∧ label r (upper buyer)∈cs) (p : List ℕ) :
    NativeUpperPathAPI.check pool r 34 (upper buyer) buyer p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact cut.1 ((invariant used keep h).mpr cut.2)

theorem cut0 : label r0 buyer ∉ c0 ∧ label r0 (upper buyer)∈c0 := by decide +kernel
theorem cut1 : label r1 buyer ∉ c1 ∧ label r1 (upper buyer)∈c1 := by decide +kernel
theorem height0 : ∀ c∈c0, c<H := by decide +kernel
theorem height1 : ∀ c∈c1, c<H := by decide +kernel
theorem census : c0.length=57 ∧ c0.Nodup ∧ c1.length=66 ∧ c1.Nodup := by decide +kernel

theorem internal (done : table.all test=true) (f : Form) (hf : Allowed f) :
    (label r0 f ∈ c0 ↔ label r0 (upper f) ∈ c0) ∧
    (label r1 f ∈ c1 ↔ label r1 (upper f) ∈ c1) := by
  obtain ⟨e,he,mem⟩:=allowed_packet hf
  have checked := List.all_eq_true.mp done e he
  simp only [test,Bool.and_eq_true] at checked
  exact ⟨preserves le_rfl height0 checked.1.1 checked.1.2 mem,
    preserves (by decide : r1≤r0) height1 checked.1.1 checked.2 mem⟩

theorem disconnection (done : table.all test=true)
    {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i]) (p : List ℕ) :
    NativeUpperPathAPI.check pool r0 34 (upper buyer) buyer p=false ∧
    NativeUpperPathAPI.check pool r1 34 (upper buyer) buyer p=false :=
  ⟨no_word used (fun f h => (internal done f h).1) cut0 p,
    no_word used (fun f h => (internal done f h).2) cut1 p⟩

#print axioms disconnection


/-- Here b is stored as bNew + 2. Writing the translation with additions
keeps the equation exact across the two negative offset values. -/
theorem translated (r : Raw) (hr : r∈raw) (a b : ℕ) (hb : b<5)
    (move : a+r.g.m*(r.k%5)=r.a+r.g.m*b) (price : a<cap*A) :
    Allowed ⟨a,r.s,r.g.p+r.i⟩ := by
  let k := 5*(r.k/5)+b
  have hk : k/5=r.k/5 := by unfold k;omega
  have hk' : k%5=b := by unfold k;omega
  let t : Raw := {r with k:=k}
  have tg : t.g=r.g := rfl
  have ti : t.i=r.i := by unfold Raw.i;rw [tg];change 48+k/5/(15-r.g.q)-r.g.p=r.i;rw [hk];rfl
  have tj : t.j=r.j := by unfold Raw.j;rw [tg];change k/5%(15-r.g.q)=r.j;rw [hk];rfl
  have ts : t.s=r.s := by unfold Raw.s;rw [tg,ti,tj]
  have bound := List.all_eq_true.mp ranges r hr
  unfold bounds at bound
  have big := (of_decide_eq_true bound).2.2.2.1
  have n : t.n+r.k%5=r.n+b := by
    unfold Raw.n at big ⊢
    rw [ts,tg,show t.k=k by rfl,hk']
    omega
  have same : t.a=a := by
    apply Nat.add_right_cancel (m:=r.g.m*(r.k%5))
    rw [move,Raw.a,Raw.a,tg,add_assoc,add_assoc,←mul_add,←mul_add,n]
  refine ⟨r,hr,k,hk.symm,?_,?_⟩
  · exact same ▸ price
  · change _=asForm t
    rw [asForm,same,ts,tg,ti]

theorem original (r : Raw) (hr : r∈raw) : Allowed (asForm r) := by
  have ok := List.all_eq_true.mp raw_verified r hr
  unfold Raw.valid at ok
  exact ⟨r,hr,r.k,rfl,(of_decide_eq_true ok).1,rfl⟩

theorem batch0 : sub 0 5 = true := by decide +kernel
theorem batch5 : sub 5 8 = true := by decide +kernel
theorem batch13 : sub 13 6 = true := by decide +kernel
theorem batch19 : sub 19 5 = true := by decide +kernel
theorem batch24 : sub 24 6 = true := by decide +kernel
theorem batch30 : sub 30 6 = true := by decide +kernel
theorem batch36 : sub 36 9 = true := by decide +kernel
theorem batch45 : sub 45 5 = true := by decide +kernel
theorem batch50 : sub 50 5 = true := by decide +kernel
theorem batch55 : sub 55 5 = true := by decide +kernel
theorem batch60 : sub 60 5 = true := by decide +kernel
theorem batch65 : sub 65 5 = true := by decide +kernel
theorem batch70 : sub 70 6 = true := by decide +kernel
theorem batch76 : sub 76 9 = true := by decide +kernel
theorem batch85 : sub 85 6 = true := by decide +kernel
theorem batch91 : sub 91 9 = true := by decide +kernel
theorem batch100 : sub 100 7 = true := by decide +kernel
theorem batch107 : sub 107 10 = true := by decide +kernel
theorem batch117 : sub 117 6 = true := by decide +kernel
theorem batch123 : sub 123 8 = true := by decide +kernel
theorem batch131 : sub 131 10 = true := by decide +kernel
theorem batch141 : sub 141 9 = true := by decide +kernel
theorem batch150 : sub 150 4 = true := by decide +kernel
theorem batch154 : sub 154 5 = true := by decide +kernel
theorem batch159 : sub 159 9 = true := by decide +kernel
theorem batch168 : sub 168 8 = true := by decide +kernel
theorem batch176 : sub 176 6 = true := by decide +kernel
theorem batch182 : sub 182 10 = true := by decide +kernel
theorem batch192 : sub 192 10 = true := by decide +kernel
theorem batch202 : sub 202 8 = true := by decide +kernel
theorem batch210 : sub 210 5 = true := by decide +kernel
theorem batch215 : sub 215 8 = true := by decide +kernel
theorem batch223 : sub 223 10 = true := by decide +kernel
theorem batch233 : sub 233 6 = true := by decide +kernel
theorem batch239 : sub 239 7 = true := by decide +kernel
theorem batch246 : sub 246 14 = true := by decide +kernel
theorem batch260 : sub 260 10 = true := by decide +kernel
theorem batch270 : sub 270 9 = true := by decide +kernel
theorem batch279 : sub 279 9 = true := by decide +kernel
theorem batch288 : sub 288 8 = true := by decide +kernel
theorem batch296 : sub 296 5 = true := by decide +kernel
theorem batch301 : sub 301 9 = true := by decide +kernel
theorem batch310 : sub 310 9 = true := by decide +kernel
theorem batch319 : sub 319 8 = true := by decide +kernel
theorem batch327 : sub 327 12 = true := by decide +kernel
theorem batch339 : sub 339 6 = true := by decide +kernel
theorem batch345 : sub 345 6 = true := by decide +kernel
theorem batch351 : sub 351 13 = true := by decide +kernel
theorem batch364 : sub 364 12 = true := by decide +kernel
theorem batch376 : sub 376 11 = true := by decide +kernel
theorem batch387 : sub 387 7 = true := by decide +kernel
theorem batch394 : sub 394 8 = true := by decide +kernel
theorem batch402 : sub 402 11 = true := by decide +kernel
theorem batch413 : sub 413 17 = true := by decide +kernel
theorem batch430 : sub 430 5 = true := by decide +kernel
theorem batch435 : sub 435 5 = true := by decide +kernel
theorem batch440 : sub 440 6 = true := by decide +kernel
theorem batch446 : sub 446 4 = true := by decide +kernel
theorem batch450 : sub 450 7 = true := by decide +kernel
theorem batch457 : sub 457 12 = true := by decide +kernel
theorem batch469 : sub 469 6 = true := by decide +kernel
theorem batch475 : sub 475 6 = true := by decide +kernel
theorem batch481 : sub 481 5 = true := by decide +kernel
theorem batch486 : sub 486 9 = true := by decide +kernel
theorem batch495 : sub 495 6 = true := by decide +kernel
theorem batch501 : sub 501 6 = true := by decide +kernel
theorem batch507 : sub 507 6 = true := by decide +kernel
theorem batch513 : sub 513 5 = true := by decide +kernel
theorem batch518 : sub 518 6 = true := by decide +kernel
theorem batch524 : sub 524 6 = true := by decide +kernel
theorem batch530 : sub 530 7 = true := by decide +kernel
theorem batch537 : sub 537 8 = true := by decide +kernel

theorem last_range : (table.drop 545).all test = true := by
  rw [List.drop_eq_nil_of_le (le_of_eq table_length)]
  rfl

theorem append_range (i n : ℕ) (h : sub i n = true)
    (tail : (table.drop (i+n)).all test=true) : (table.drop i).all test=true := by
  have ht : ((table.drop i).drop n).all test=true := by rw [List.drop_drop];exact tail
  have u := Bool.and_eq_true_iff.mpr ⟨h,ht⟩
  unfold sub at u
  rw [←List.all_append,List.take_append_drop] at u
  exact u

theorem swept : table.all test=true := by
  have h0 : (table.drop 0).all test=true :=
    append_range 0 5 batch0 <|
    append_range 5 8 batch5 <|
    append_range 13 6 batch13 <|
    append_range 19 5 batch19 <|
    append_range 24 6 batch24 <|
    append_range 30 6 batch30 <|
    append_range 36 9 batch36 <|
    append_range 45 5 batch45 <|
    append_range 50 5 batch50 <|
    append_range 55 5 batch55 <|
    append_range 60 5 batch60 <|
    append_range 65 5 batch65 <|
    append_range 70 6 batch70 <|
    append_range 76 9 batch76 <|
    append_range 85 6 batch85 <|
    append_range 91 9 batch91 <|
    append_range 100 7 batch100 <|
    append_range 107 10 batch107 <|
    append_range 117 6 batch117 <|
    append_range 123 8 batch123 <|
    append_range 131 10 batch131 <|
    append_range 141 9 batch141 <|
    append_range 150 4 batch150 <|
    append_range 154 5 batch154 <|
    append_range 159 9 batch159 <|
    append_range 168 8 batch168 <|
    append_range 176 6 batch176 <|
    append_range 182 10 batch182 <|
    append_range 192 10 batch192 <|
    append_range 202 8 batch202 <|
    append_range 210 5 batch210 <|
    append_range 215 8 batch215 <|
    append_range 223 10 batch223 <|
    append_range 233 6 batch233 <|
    append_range 239 7 batch239 <|
    append_range 246 14 batch246 <|
    append_range 260 10 batch260 <|
    append_range 270 9 batch270 <|
    append_range 279 9 batch279 <|
    append_range 288 8 batch288 <|
    append_range 296 5 batch296 <|
    append_range 301 9 batch301 <|
    append_range 310 9 batch310 <|
    append_range 319 8 batch319 <|
    append_range 327 12 batch327 <|
    append_range 339 6 batch339 <|
    append_range 345 6 batch345 <|
    append_range 351 13 batch351 <|
    append_range 364 12 batch364 <|
    append_range 376 11 batch376 <|
    append_range 387 7 batch387 <|
    append_range 394 8 batch394 <|
    append_range 402 11 batch402 <|
    append_range 413 17 batch413 <|
    append_range 430 5 batch430 <|
    append_range 435 5 batch435 <|
    append_range 440 6 batch440 <|
    append_range 446 4 batch446 <|
    append_range 450 7 batch450 <|
    append_range 457 12 batch457 <|
    append_range 469 6 batch469 <|
    append_range 475 6 batch475 <|
    append_range 481 5 batch481 <|
    append_range 486 9 batch486 <|
    append_range 495 6 batch495 <|
    append_range 501 6 batch501 <|
    append_range 507 6 batch507 <|
    append_range 513 5 batch513 <|
    append_range 518 6 batch518 <|
    append_range 524 6 batch524 <|
    append_range 530 7 batch530 <|
    append_range 537 8 batch537 <|
    last_range
  simpa only [List.drop_zero] using h0

#print axioms swept

theorem barriers (f : Form) (hf : Allowed f) :
    (label r0 f ∈ c0 ↔ label r0 (upper f) ∈ c0) ∧
    (label r1 f ∈ c1 ↔ label r1 (upper f) ∈ c1) :=
  internal swept f hf

theorem impossible {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    (p : List ℕ) :
    NativeUpperPathAPI.check pool r0 34 (upper buyer) buyer p=false ∧
    NativeUpperPathAPI.check pool r1 34 (upper buyer) buyer p=false :=
  disconnection swept used p

#print axioms translated
#print axioms barriers
#print axioms impossible

end
end CollatzConjecture.K24Barrier
