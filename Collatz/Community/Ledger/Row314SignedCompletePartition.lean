import Collatz.Community.Ledger.Row314ExactRunCatalogue

namespace CollatzConjecture.Row314SignedCompletePartition
open Row314ExactRunAddresses (SignedRow)
open Row314ExactRunCatalogue (rows)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
abbrev Cell := ℕ × ℕ

/-- The high first valuation, then the 26 high second valuations in first-valuation order. -/
def tails : List Cell :=
  [(62321949, 67108864),
   (114333620, 134217728),
   (3540893356282468626382385994594029964769867, 5575186299632655785383929568162090376495104),
   (884601, 1048576),
   (2517, 65536),
   (45073062937304717, 576460752303423488),
   (974210763837884413, 2305843009213693952),
   (2071261, 2097152),
   (16541, 524288),
   (101405, 131072),
   (8135453, 8388608),
   (86301, 4194304),
   (13348125, 67108864),
   (2123037, 4194304),
   (644381, 33554432),
   (832797, 1048576),
   (161053, 8388608),
   (390429, 524288),
   (324893, 2097152),
   (193821, 1048576),
   (7271709, 8388608),
   (2553117, 8388608),
   (9893149, 16777216),
   (7795997, 16777216),
   (3601693, 16777216),
   (11990301, 33554432),
   (230094109, 268435456)]

def cells : List Cell := rows.map (fun r => (r.start,r.step)) ++ tails

private inductive Cover where
  | leaf (i : ℕ)
  | fork (lo hi : Cover)

private def Cover.check : Cover → ℕ → ℕ → Bool
  | .leaf i, a, m => cells[i]? == some (a,m)
  | .fork lo hi, a, m => lo.check a (2*m) && hi.check (a+m) (2*m)

private theorem Cover.sound (t : Cover) {a m : ℕ} (cert : t.check a m=true)
    {F : ℕ → Prop} (on : ∀ (i : ℕ) (c : Cell), cells[i]?=some c → ∀ n, F (c.1+c.2*n)) :
    ∀ n, F (a+m*n) := by
  induction t generalizing a m with
  | leaf i =>
    have hit : cells[i]? = some (a,m) := by simpa [Cover.check] using cert
    exact on i (a,m) hit
  | fork l r ihl ihr =>
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp cert
    intro n
    have e := Nat.mod_add_div n 2
    by_cases even : n%2=0
    · have h : a+m*n=a+(2*m)*(n/2) := by
        have z : n=2*(n/2) := by omega
        calc a+m*n = a+m*(2*(n/2)) := congrArg (fun q => a+m*q) z
             _ = _ := by ring
      rw [h]
      exact ihl lo (n/2)
    · have h : a+m*n=(a+m)+(2*m)*(n/2) := by
        have z : n=1+2*(n/2) := by omega
        calc a+m*n = a+m*(1+2*(n/2)) := congrArg (fun q => a+m*q) z
             _ = _ := by ring
      rw [h]
      exact ihr hi (n/2)

private def cover : Cover := (.fork (.fork (.fork (.leaf 1) (.fork (.fork (.leaf 3) (.fork (.leaf 4) (.fork (.fork (.leaf 6) (.fork (.leaf 7) (.fork (.leaf 8) (.fork (.leaf 9) (.fork (.fork (.leaf 11) (.fork (.fork (.fork (.leaf 14) (.fork (.fork (.fork (.fork (.fork (.leaf 19) (.fork (.fork (.leaf 21) (.fork (.leaf 22) (.fork (.fork (.leaf 24) (.fork (.leaf 25) (.leaf 424))) (.leaf 23)))) (.leaf 20))) (.leaf 18)) (.leaf 17)) (.leaf 16)) (.leaf 15))) (.leaf 13)) (.leaf 12))) (.leaf 10)))))) (.leaf 5)))) (.leaf 2))) (.leaf 0)) (.fork (.fork (.fork (.leaf 166) (.fork (.leaf 167) (.fork (.leaf 168) (.fork (.leaf 169) (.fork (.fork (.leaf 171) (.fork (.leaf 172) (.fork (.leaf 173) (.fork (.leaf 174) (.fork (.leaf 175) (.fork (.leaf 176) (.fork (.leaf 177) (.fork (.fork (.leaf 179) (.fork (.fork (.leaf 181) (.fork (.leaf 182) (.leaf 426))) (.leaf 180))) (.leaf 178))))))))) (.leaf 170)))))) (.fork (.fork (.leaf 183) (.fork (.fork (.leaf 185) (.fork (.leaf 186) (.fork (.leaf 187) (.fork (.fork (.fork (.leaf 190) (.fork (.fork (.fork (.fork (.leaf 427) (.leaf 194)) (.leaf 193)) (.leaf 192)) (.leaf 191))) (.leaf 189)) (.leaf 188))))) (.leaf 184))) (.fork (.fork (.fork (.fork (.leaf 197) (.fork (.fork (.leaf 199) (.fork (.leaf 200) (.fork (.leaf 201) (.fork (.leaf 202) (.fork (.fork (.fork (.fork (.leaf 206) (.fork (.fork (.fork (.fork (.leaf 210) (.fork (.fork (.leaf 212) (.fork (.fork (.leaf 214) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 220) (.fork (.fork (.fork (.leaf 223) (.fork (.leaf 224) (.fork (.fork (.leaf 226) (.fork (.leaf 227) (.fork (.fork (.leaf 229) (.fork (.leaf 230) (.fork (.fork (.fork (.fork (.fork (.leaf 235) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 243) (.fork (.fork (.leaf 245) (.fork (.fork (.fork (.leaf 428) (.leaf 248)) (.leaf 247)) (.leaf 246))) (.leaf 244))) (.leaf 242)) (.leaf 241)) (.leaf 240)) (.leaf 239)) (.leaf 238)) (.leaf 237)) (.leaf 236))) (.leaf 234)) (.leaf 233)) (.leaf 232)) (.leaf 231)))) (.leaf 228)))) (.leaf 225)))) (.leaf 222)) (.leaf 221))) (.leaf 219)) (.leaf 218)) (.leaf 217)) (.leaf 216)) (.leaf 215))) (.leaf 213))) (.leaf 211))) (.leaf 209)) (.leaf 208)) (.leaf 207))) (.leaf 205)) (.leaf 204)) (.leaf 203)))))) (.leaf 198))) (.leaf 196)) (.leaf 195)) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 330) (.fork (.leaf 331) (.fork (.fork (.fork (.fork (.leaf 335) (.fork (.leaf 336) (.leaf 432))) (.leaf 334)) (.leaf 333)) (.leaf 332)))) (.leaf 329)) (.fork (.fork (.fork (.fork (.leaf 351) (.fork (.fork (.leaf 353) (.fork (.fork (.leaf 355) (.fork (.fork (.fork (.fork (.fork (.leaf 434) (.leaf 360)) (.leaf 359)) (.leaf 358)) (.leaf 357)) (.leaf 356))) (.leaf 354))) (.leaf 352))) (.leaf 350)) (.fork (.fork (.fork (.leaf 375) (.fork (.leaf 376) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 383) (.leaf 436)) (.leaf 382)) (.leaf 381)) (.leaf 380)) (.leaf 379)) (.leaf 378)) (.leaf 377)))) (.fork (.fork (.leaf 384) (.fork (.leaf 385) (.fork (.leaf 386) (.fork (.fork (.fork (.leaf 389) (.fork (.fork (.fork (.fork (.fork (.leaf 437) (.leaf 394)) (.leaf 393)) (.leaf 392)) (.leaf 391)) (.leaf 390))) (.leaf 388)) (.leaf 387))))) (.fork (.fork (.leaf 395) (.fork (.fork (.fork (.leaf 398) (.fork (.leaf 399) (.leaf 438))) (.leaf 397)) (.leaf 396))) (.fork (.fork (.fork (.leaf 401) (.fork (.fork (.fork (.fork (.fork (.leaf 439) (.leaf 406)) (.leaf 405)) (.leaf 404)) (.leaf 403)) (.leaf 402))) (.leaf 400)) (.fork (.fork (.fork (.leaf 409) (.fork (.fork (.leaf 441) (.leaf 411)) (.leaf 410))) (.fork (.fork (.leaf 442) (.leaf 412)) (.fork (.fork (.fork (.leaf 416) (.fork (.leaf 444) (.leaf 417))) (.fork (.fork (.fork (.leaf 419) (.leaf 445)) (.leaf 418)) (.fork (.fork (.leaf 447) (.fork (.leaf 448) (.fork (.fork (.leaf 421) (.fork (.leaf 422) (.leaf 449))) (.leaf 423)))) (.fork (.leaf 446) (.leaf 420))))) (.fork (.fork (.leaf 414) (.fork (.leaf 415) (.leaf 443))) (.leaf 413))))) (.fork (.fork (.leaf 408) (.leaf 440)) (.leaf 407))))))) (.fork (.fork (.leaf 362) (.fork (.fork (.leaf 364) (.fork (.leaf 365) (.fork (.leaf 366) (.fork (.fork (.leaf 368) (.fork (.fork (.fork (.leaf 371) (.fork (.leaf 372) (.fork (.fork (.leaf 435) (.leaf 374)) (.leaf 373)))) (.leaf 370)) (.leaf 369))) (.leaf 367))))) (.leaf 363))) (.leaf 361)))) (.fork (.fork (.fork (.fork (.leaf 340) (.fork (.fork (.fork (.fork (.fork (.leaf 345) (.fork (.leaf 346) (.fork (.leaf 347) (.fork (.leaf 348) (.fork (.leaf 349) (.leaf 433)))))) (.leaf 344)) (.leaf 343)) (.leaf 342)) (.leaf 341))) (.leaf 339)) (.leaf 338)) (.leaf 337)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 324) (.fork (.fork (.fork (.fork (.leaf 431) (.leaf 328)) (.leaf 327)) (.leaf 326)) (.leaf 325))) (.leaf 323)) (.leaf 322)) (.leaf 321)) (.leaf 320)) (.leaf 319)) (.leaf 318))) (.fork (.leaf 304) (.fork (.fork (.leaf 306) (.fork (.fork (.leaf 308) (.fork (.leaf 309) (.fork (.fork (.fork (.leaf 312) (.fork (.leaf 313) (.fork (.leaf 314) (.fork (.leaf 315) (.fork (.leaf 316) (.fork (.leaf 317) (.leaf 430))))))) (.leaf 311)) (.leaf 310)))) (.leaf 307))) (.leaf 305)))) (.fork (.leaf 249) (.fork (.leaf 250) (.fork (.leaf 251) (.fork (.leaf 252) (.fork (.leaf 253) (.fork (.fork (.fork (.fork (.leaf 257) (.fork (.fork (.leaf 259) (.fork (.leaf 260) (.fork (.fork (.leaf 262) (.fork (.fork (.leaf 264) (.fork (.leaf 265) (.fork (.leaf 266) (.fork (.fork (.leaf 268) (.fork (.fork (.fork (.leaf 271) (.fork (.leaf 272) (.fork (.fork (.fork (.leaf 275) (.fork (.leaf 276) (.fork (.leaf 277) (.fork (.fork (.fork (.fork (.fork (.leaf 282) (.fork (.leaf 283) (.fork (.leaf 284) (.fork (.leaf 285) (.fork (.fork (.leaf 287) (.fork (.fork (.fork (.fork (.leaf 291) (.fork (.fork (.leaf 293) (.fork (.fork (.fork (.fork (.fork (.leaf 298) (.fork (.leaf 299) (.fork (.fork (.leaf 301) (.fork (.leaf 302) (.fork (.leaf 429) (.leaf 303)))) (.leaf 300)))) (.leaf 297)) (.leaf 296)) (.leaf 295)) (.leaf 294))) (.leaf 292))) (.leaf 290)) (.leaf 289)) (.leaf 288))) (.leaf 286)))))) (.leaf 281)) (.leaf 280)) (.leaf 279)) (.leaf 278))))) (.leaf 274)) (.leaf 273)))) (.leaf 270)) (.leaf 269))) (.leaf 267))))) (.leaf 263))) (.leaf 261)))) (.leaf 258))) (.leaf 256)) (.leaf 255)) (.leaf 254))))))))))) (.fork (.fork (.leaf 27) (.fork (.fork (.fork (.leaf 30) (.fork (.fork (.fork (.leaf 33) (.fork (.fork (.leaf 35) (.fork (.leaf 36) (.fork (.leaf 37) (.fork (.fork (.fork (.fork (.leaf 41) (.fork (.fork (.leaf 43) (.fork (.fork (.leaf 45) (.fork (.leaf 46) (.fork (.leaf 47) (.fork (.leaf 48) (.fork (.fork (.leaf 50) (.fork (.leaf 51) (.fork (.fork (.leaf 53) (.fork (.leaf 54) (.fork (.fork (.leaf 56) (.fork (.leaf 57) (.fork (.leaf 58) (.fork (.leaf 59) (.fork (.leaf 60) (.fork (.fork (.fork (.leaf 63) (.fork (.fork (.leaf 65) (.fork (.fork (.leaf 67) (.fork (.fork (.fork (.leaf 70) (.fork (.leaf 71) (.fork (.leaf 72) (.fork (.leaf 73) (.fork (.leaf 74) (.fork (.fork (.leaf 76) (.fork (.fork (.leaf 78) (.fork (.fork (.fork (.leaf 81) (.fork (.leaf 82) (.fork (.fork (.leaf 84) (.fork (.leaf 85) (.fork (.leaf 86) (.fork (.fork (.leaf 88) (.fork (.leaf 89) (.fork (.leaf 90) (.fork (.fork (.fork (.fork (.leaf 94) (.fork (.leaf 95) (.fork (.fork (.fork (.fork (.leaf 99) (.fork (.fork (.fork (.fork (.fork (.leaf 104) (.fork (.leaf 105) (.fork (.leaf 106) (.fork (.leaf 107) (.fork (.leaf 108) (.fork (.leaf 109) (.fork (.fork (.leaf 111) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 117) (.fork (.leaf 118) (.fork (.leaf 119) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 128) (.fork (.fork (.fork (.leaf 131) (.fork (.leaf 132) (.fork (.leaf 133) (.fork (.leaf 134) (.fork (.fork (.fork (.leaf 137) (.fork (.leaf 138) (.fork (.fork (.leaf 140) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 150) (.fork (.leaf 151) (.fork (.leaf 152) (.fork (.fork (.leaf 154) (.fork (.fork (.fork (.leaf 157) (.fork (.fork (.leaf 159) (.fork (.fork (.fork (.fork (.leaf 163) (.fork (.fork (.leaf 165) (.leaf 425)) (.leaf 164))) (.leaf 162)) (.leaf 161)) (.leaf 160))) (.leaf 158))) (.leaf 156)) (.leaf 155))) (.leaf 153))))) (.leaf 149)) (.leaf 148)) (.leaf 147)) (.leaf 146)) (.leaf 145)) (.leaf 144)) (.leaf 143)) (.leaf 142)) (.leaf 141))) (.leaf 139)))) (.leaf 136)) (.leaf 135)))))) (.leaf 130)) (.leaf 129)))) (.leaf 126)) (.leaf 125)) (.leaf 124)) (.leaf 123)) (.leaf 122)) (.leaf 121)) (.leaf 120))))) (.leaf 116)) (.leaf 115)) (.leaf 114)) (.leaf 113)) (.leaf 112))) (.leaf 110)))))))) (.leaf 103)) (.leaf 102)) (.leaf 101)) (.leaf 100))) (.leaf 98)) (.leaf 97)) (.leaf 96)))) (.leaf 93)) (.leaf 92)) (.leaf 91))))) (.leaf 87))))) (.leaf 83)))) (.leaf 80)) (.leaf 79))) (.leaf 77))) (.leaf 75))))))) (.leaf 69)) (.leaf 68))) (.leaf 66))) (.leaf 64))) (.leaf 62)) (.leaf 61))))))) (.leaf 55)))) (.leaf 52)))) (.leaf 49)))))) (.leaf 44))) (.leaf 42))) (.leaf 40)) (.leaf 39)) (.leaf 38))))) (.leaf 34))) (.leaf 32)) (.leaf 31))) (.leaf 29)) (.leaf 28))) (.leaf 26))))
private theorem checked : cover.check 0 1 = true := by decide +kernel

theorem count : rows.length = 423 ∧ tails.length = 27 := ⟨Row314ExactRunCatalogue.count, by decide⟩

/-- Every original buyer follows from the exact signed comparisons and the 27 whole tail comparisons. -/
theorem reduce {C : ℕ → Prop}
    (exactRows : ∀ r ∈ rows, ∀ n, C (82+576*(r.start+r.step*n)))
    (tailRows : ∀ c ∈ tails, ∀ n, C (82+576*(c.1+c.2*n))) (u : ℕ) : C (82+576*u) := by
  have on (i : ℕ) (c : Cell) (found : cells[i]?=some c) (n : ℕ) :
      C (82+576*(c.1+c.2*n)) := by
    have mem : c∈cells := List.mem_of_getElem? found
    rcases List.mem_append.mp mem with e | t
    · obtain ⟨r,hr,eqn⟩ := List.mem_map.mp e
      subst c
      exact exactRows r hr n
    · exact tailRows c t n
  simpa using cover.sound (F:=fun n => C (82+576*n)) checked on u

#print axioms count
#print axioms reduce
end CollatzConjecture.Row314SignedCompletePartition
