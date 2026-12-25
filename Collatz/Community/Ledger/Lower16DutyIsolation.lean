import Collatz.Community.Ledger.Lower16DutyContraction
namespace CollatzConjecture.Lower16DutyIsolation
open NativeUpperPathAPI (Form value upper Match check side)
open Lower16SiblingPaths (B D F pool accepts)
open Lower16DutyEndpoints (X z)
open Lower16DutyContraction (period steps1 steps2)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 2048
def eval (f : Form) (n h : ℕ) := shortcutStep^[f.e+h] (value f n)
def Status (f : Form) (c m : ℕ) := ∀ t u, X t=1+2^20*u → eval f (z t) 40=c+m*u
private theorem address {t u : ℕ} (hit : X t=1+2^20*u) :
    ∃ v,t=864918+1048576*v ∧ u=3342750537340617223+3^39*v :=by
  refine ⟨t/1048576,?_⟩
  unfold X at hit
  constructor <;> omega
theorem bl : Status B 2 (3^12) :=by
  intro t u hit
  obtain ⟨v,rfl,rfl⟩:=address hit
  change shortcutStep^[70] (value B (z (864918+1048576*v)))=2+3^12*(3342750537340617223+3^39*v)
  have shape : value B (z (864918+1048576*v))=4657708401305312458576941202+5646733123551136024526585856*v :=by dsimp [value,upper,B,z];omega
  rw [shape,show 2+3^12*(3342750537340617223+3^39*v)=1776474688314834957608345+2153693963075557766310747*v by ring]
  exact lift (i:=70) (j:=0) (b:=4657708401305312458576941202) (n:=1776474688314834957608345) (bs:=5646733123551136024526585856) (ns:=2153693963075557766310747) (by decide +kernel) v
theorem bu : Status (upper B) 1 (3^14) :=by
  intro t u hit
  obtain ⟨v,rfl,rfl⟩:=address hit
  change shortcutStep^[70] (value (upper B) (z (864918+1048576*v)))=1+3^14*(3342750537340617223+3^39*v)
  have shape : value (upper B) (z (864918+1048576*v))=41919375611747812127192470817+50820598111960224220739272704*v :=by dsimp [value,upper,B,z];omega
  rw [shape,show 1+3^14*(3342750537340617223+3^39*v)=15988272194833514618475088+19383245667680019896796723*v by ring]
  exact lift (i:=70) (j:=0) (b:=41919375611747812127192470817) (n:=15988272194833514618475088) (bs:=50820598111960224220739272704) (ns:=19383245667680019896796723) (by decide +kernel) v
theorem dl : Status D 1 (3^14) :=by
  intro t u hit
  obtain ⟨v,rfl,rfl⟩:=address hit
  change shortcutStep^[89] (value D (z (864918+1048576*v)))=1+3^14*(3342750537340617223+3^39*v)
  have shape : value D (z (864918+1048576*v))=4595017362799557539373867154+5570730176784211237046059008*v :=by dsimp [value,upper,D,z];omega
  rw [shape,show 1+3^14*(3342750537340617223+3^39*v)=15988272194833514618475088+19383245667680019896796723*v by ring]
  exact lift (i:=89) (j:=0) (b:=4595017362799557539373867154) (n:=15988272194833514618475088) (bs:=5570730176784211237046059008) (ns:=19383245667680019896796723) (by decide +kernel) v
theorem du : Status (upper D) 1 (3^6) :=by
  intro t u hit
  obtain ⟨v,rfl,rfl⟩:=address hit
  change shortcutStep^[89] (value (upper D) (z (864918+1048576*v)))=1+3^6*(3342750537340617223+3^39*v)
  have shape : value (upper D) (z (864918+1048576*v))=41355156265196017854364804385+50136571591057901133414531072*v :=by dsimp [value,upper,D,z];omega
  rw [shape,show 1+3^6*(3342750537340617223+3^39*v)=2436865141721309955568+2954312706550833698643*v by ring]
  exact lift (i:=89) (j:=0) (b:=41355156265196017854364804385) (n:=2436865141721309955568) (bs:=50136571591057901133414531072) (ns:=2954312706550833698643) (by decide +kernel) v
theorem fl : Status F 1 (3^6) :=by
  intro t u hit
  obtain ⟨v,rfl,rfl⟩:=address hit
  change shortcutStep^[86] (value F (z (864918+1048576*v)))=1+3^6*(3342750537340617223+3^39*v)
  have shape : value F (z (864918+1048576*v))=574377170349944692421733394+696341272098026404630757376*v :=by dsimp [value,upper,F,z];omega
  rw [shape,show 1+3^6*(3342750537340617223+3^39*v)=2436865141721309955568+2954312706550833698643*v by ring]
  exact lift (i:=86) (j:=0) (b:=574377170349944692421733394) (n:=2436865141721309955568) (bs:=696341272098026404630757376) (ns:=2954312706550833698643) (by decide +kernel) v
theorem fu : Status (upper F) 1 (3^10) :=by
  intro t u hit
  obtain ⟨v,rfl,rfl⟩:=address hit
  change shortcutStep^[86] (value (upper F) (z (864918+1048576*v)))=1+3^10*(3342750537340617223+3^39*v)
  have shape : value (upper F) (z (864918+1048576*v))=5169394533149502231795600545+6267071448882237641676816384*v :=by dsimp [value,upper,F,z];omega
  rw [shape,show 1+3^10*(3342750537340617223+3^39*v)=197386076479426106400928+239299329230617529590083*v by ring]
  exact lift (i:=86) (j:=0) (b:=5169394533149502231795600545) (n:=197386076479426106400928) (bs:=6267071448882237641676816384) (ns:=239299329230617529590083) (by decide +kernel) v
theorem later {f : Form} {c m : ℕ} (st : Status f c m)
    (cycle : ∀ n,shortcutStep^[2] (c+4*n)=c+3*n) {t k w : ℕ}
    (hit : X t=1+2^20*(4^k*(2*w))) : eval f (z t) (40+2*k)=c+2*(3^k*(m*w)) :=by
  have first:=st t (4^k*(2*w)) hit
  change shortcutStep^[f.e+40] (value f (z t))=_ at first
  unfold eval
  rw [show f.e+(40+2*k)=2*k+(f.e+40) by omega,Function.iterate_add_apply,first,
    show m*(4^k*(2*w))=4^k*(2*(m*w)) by ring,period c cycle]
  ring
def peers : List Form := [upper B,D,upper D,F,upper F]
theorem parity {t k w : ℕ} (hit : X t=1+2^20*(4^k*(2*w))) :
    eval B (z t) (40+2*k)%2=0 ∧ ∀ f∈peers, eval f (z t) (40+2*k)%2=1 :=by
  constructor
  · rw [later bl steps2 hit];omega
  intro f h
  simp only [peers,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rw [later bu steps1 hit];omega
  · rw [later dl steps1 hit];omega
  · rw [later du steps1 hit];omega
  · rw [later fl steps1 hit];omega
  · rw [later fu steps1 hit];omega
theorem forward {f g : Form} {n h H : ℕ} (m : Match (n%2^h) h f g) (le : h≤H) :
    eval f n H=eval g n H :=by
  have eq:=lift m (n/2^h)
  have v (F : Form) : value F (n%2^h)+F.s*2^h*(n/2^h)=value F n :=by
    unfold value
    rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div]
  rw [v,v] at eq
  unfold eval
  rw [show f.e+H=(H-h)+(f.e+h) by omega,show g.e+H=(H-h)+(g.e+h) by omega,
    Function.iterate_add_apply (m:=H-h) (n:=f.e+h),Function.iterate_add_apply (m:=H-h) (n:=g.e+h),eq]
theorem first {r h : ℕ} (used : accepts r h=true) : ∃ f∈peers,Match r h B f :=by
  obtain ⟨l,_,ok⟩:=List.any_eq_true.mp used
  cases l with
  | nil => exact ⟨upper B,by simp [peers],of_decide_eq_true ok⟩
  | cons i tail =>
    by_cases small : i/2<pool.size
    · simp only [check,dif_pos small,Bool.and_eq_true] at ok
      let f:=side (i%2==1) pool[i/2]
      refine ⟨f,?_,of_decide_eq_true ok.1⟩
      have bound : i/2<2 :=small
      have pair : i/2=0 ∨ i/2=1 :=by omega
      rcases pair with a|a
      · dsimp [f];rw [show pool[i/2]=D by simp [pool,a]];cases i%2==1 <;> simp [peers,side]
      · dsimp [f];rw [show pool[i/2]=F by simp [pool,a]];cases i%2==1 <;> simp [peers,side]
    · simp [check,small] at ok
theorem no_menu {t k w H : ℕ} (hit : X t=1+2^20*(4^k*(2*w))) (horiz : H≤40+2*k) :
    accepts (z t%2^H) H=false :=by
  cases e : accepts (z t%2^H) H
  · rfl
  · obtain ⟨f,mem,good⟩:=first e
    have eq:=forward good horiz
    obtain ⟨even,odd⟩:=parity hit
    exact False.elim (by rw [eq,odd _ mem] at even;omega)
#print axioms parity
#print axioms no_menu
end CollatzConjecture.Lower16DutyIsolation
