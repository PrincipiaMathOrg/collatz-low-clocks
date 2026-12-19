import Collatz.Community.Ledger.NativeUpperForms
namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path27d5 : Tree := (.fork (.done [727,814,724,264,883])
(.fork (.fork (.fork (.done [743,416,595,258,365,570,568,677])
(.fork (.done [291,830,734])
(.done [544,183,288,346,725])))
(.fork (.done [727,692,346,725])
(.done [466,460,128,734])))
(.done [466,648,656,163,734,587,677])))
private theorem test27d5 : verify pool buyer (upper buyer) 27 5 path27d5=true := by decide +kernel
theorem proof27d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27 (2^5) :=
  NativeUpperPathAPI.sound inv fund test27d5
private def path7d5 : Tree := (.fork (.fork (.fork (.fork (.done [457,582,640,409,404,549,644,786])
(.fork (.done [457,582,407,463,341,586,268])
(.done [457,582,803,147,268])))
(.done [457,582,389,553,361,532,690,366,677]))
(.done [457,582,615,57,259,880,268]))
(.fork (.fork (.done [412,798,547,238,161,549,874,268])
(.done [727,291,549,874,586,268]))
(.done [412,798,547,238,161,697,709,325,529,268])))
private theorem test7d5 : verify pool buyer (upper buyer) 7 5 path7d5=true := by decide +kernel
theorem proof7d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^5) :=
  NativeUpperPathAPI.sound inv fund test7d5
private def path23d9 : Tree := (.done [744,697,709,786,658,573,143,529,268])
private theorem test23d9 : verify pool buyer (upper buyer) 23 9 path23d9=true := by decide +kernel
theorem proof23d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 23 (2^9) :=
  NativeUpperPathAPI.sound inv fund test23d9
private def path279d10 : Tree := (.fork (.fork (.done [697,606,570,268])
(.fork (.done [743,341,700,570,268])
(.done [743,549,854,658,573,570,268])))
(.done [466,648,549,529,268]))
private theorem test279d10 : verify pool buyer (upper buyer) 279 10 path279d10=true := by decide +kernel
theorem proof279d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 279 (2^10) :=
  NativeUpperPathAPI.sound inv fund test279d10
private def path791d12 : Tree := (.done [466,648,549,529,268])
private theorem test791d12 : verify pool buyer (upper buyer) 791 12 path791d12=true := by decide +kernel
theorem proof791d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 791 (2^12) :=
  NativeUpperPathAPI.sound inv fund test791d12
private def path2839d13 : Tree := (.fork (.fork (.fork (.done [466,697,750,234,152,677])
(.done [727,341,677]))
(.fork (.fork (.done [466,697,750,234,152,677])
(.done [727,341,677]))
(.fork (.done [466,697,750,234,422,677])
(.fork (.done [727,341,677])
(.done [466,502,644,325,424,268])))))
(.fork (.fork (.done [466,697,606,570,268])
(.done [466,697,258,570,268]))
(.done [727,341,677])))
private theorem test2839d13 : verify pool buyer (upper buyer) 2839 13 path2839d13=true := by decide +kernel
theorem proof2839d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2839 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2839d13
private def path6935d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [727,728,841,268])
(.done [727,728,740]))
(.done [466,794,624,369]))
(.fork (.done [794,750,677])
(.done [727,728,325,677])))
(.fork (.done [776,624,369])
(.done [743,750,677])))
(.done [466,697,606,268]))
(.done [727,341,677]))
private theorem test6935d13 : verify pool buyer (upper buyer) 6935 13 path6935d13=true := by decide +kernel
theorem proof6935d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6935 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6935d13
private def path1815d11 : Tree := (.fork (.done [743,341,677])
(.done [743,390,677]))
private theorem test1815d11 : verify pool buyer (upper buyer) 1815 11 path1815d11=true := by decide +kernel
theorem proof1815d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1815 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1815d11
private def path151d8 : Tree := (.done [727,886,697,606,89,529,268])
private theorem test151d8 : verify pool buyer (upper buyer) 151 8 path151d8=true := by decide +kernel
theorem proof151d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 151 (2^8) :=
  NativeUpperPathAPI.sound inv fund test151d8
private def path87d7 : Tree := (.done [727,217,697,709,786])
private theorem test87d7 : verify pool buyer (upper buyer) 87 7 path87d7=true := by decide +kernel
theorem proof87d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 87 (2^7) :=
  NativeUpperPathAPI.sound inv fund test87d7
private def path55d8 : Tree := (.fork (.done [466,788,697,880,268])
(.fork (.done [466,788,549,644,786])
(.fork (.done [291,697,341,677])
(.done [244,697,390,677]))))
private theorem test55d8 : verify pool buyer (upper buyer) 55 8 path55d8=true := by decide +kernel
theorem proof55d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 55 (2^8) :=
  NativeUpperPathAPI.sound inv fund test55d8
private def path183d9 : Tree := (.done [403,579,549,644,786])
private theorem test183d9 : verify pool buyer (upper buyer) 183 9 path183d9=true := by decide +kernel
theorem proof183d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 183 (2^9) :=
  NativeUpperPathAPI.sound inv fund test183d9
private def path439d11 : Tree := (.fork (.fork (.done [727,294,754,268])
(.done [466,648,880,268]))
(.fork (.done [727,294,341,142,736,677])
(.fork (.done [351,880,268])
(.done [727,294,754,268]))))
private theorem test439d11 : verify pool buyer (upper buyer) 439 11 path439d11=true := by decide +kernel
theorem proof439d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 439 (2^11) :=
  NativeUpperPathAPI.sound inv fund test439d11
private def path1463d12 : Tree := (.done [466,648,880,268])
private theorem test1463d12 : verify pool buyer (upper buyer) 1463 12 path1463d12=true := by decide +kernel
theorem proof1463d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1463 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1463d12
private def path3511d13 : Tree := (.done [466,460,846,720,894,234,677])
private theorem test3511d13 : verify pool buyer (upper buyer) 3511 13 path3511d13=true := by decide +kernel
theorem proof3511d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3511 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3511d13
private def path7607d14 : Tree := (.fork (.done [727,294,390,622,268])
(.fork (.fork (.done [466,857,233,268])
(.fork (.fork (.done [466,857,658,268])
(.done [768,594,268]))
(.fork (.done [466,857,658,568,51,677])
(.fork (.fork (.done [727,258,268])
(.done [466,857,658,268]))
(.done [466,857,658,568,677])))))
(.fork (.fork (.done [727,439,606,268])
(.done [466,857,233,268]))
(.fork (.done [768,439,346,811,185])
(.done [773,439,346,811])))))
private theorem test7607d14 : verify pool buyer (upper buyer) 7607 14 path7607d14=true := by decide +kernel
theorem proof7607d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7607 (2^14) :=
  NativeUpperPathAPI.sound inv fund test7607d14
private def path15799d14 : Tree := (.fork (.fork (.fork (.done [466,383,390,658,568,677])
(.fork (.done [744,853,897,590,268])
(.fork (.done [471,258,677])
(.done [466,496,750,234,677]))))
(.done [727,394,346,811]))
(.fork (.fork (.fork (.fork (.done [727,814,529,568,677])
(.done [727,637,875,677]))
(.done [727,853,481,424,526,677]))
(.done [727,394,346,811]))
(.fork (.fork (.fork (.fork (.done [544,346,811])
(.done [727,394,529,185]))
(.done [846,529,571,622,268]))
(.fork (.done [727,258,569,185])
(.done [727,394,346,811])))
(.fork (.done [727,390,529,185])
(.done [846,346,811])))))
private theorem test15799d14 : verify pool buyer (upper buyer) 15799 14 path15799d14=true := by decide +kernel
theorem proof15799d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15799 (2^14) :=
  NativeUpperPathAPI.sound inv fund test15799d14
private def path951d11 : Tree := (.done [727,294,880,268])
private theorem test951d11 : verify pool buyer (upper buyer) 951 11 path951d11=true := by decide +kernel
theorem proof951d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 951 (2^11) :=
  NativeUpperPathAPI.sound inv fund test951d11
private def path1975d13 : Tree := (.fork (.fork (.done [466,833,341])
(.fork (.done [466,648,880,757])
(.done [727,630,606,89,235,895,677])))
(.fork (.done [466,862,194,677])
(.done [727,630,606,235,895,677])))
private theorem test1975d13 : verify pool buyer (upper buyer) 1975 13 path1975d13=true := by decide +kernel
theorem proof1975d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1975 (2^13) :=
  NativeUpperPathAPI.sound inv fund test1975d13
private def path6071d16 : Tree := (.fork (.done [400,853,233,268])
(.fork (.fork (.fork (.done [466,685,709,561])
(.done [400,341]))
(.fork (.fork (.done [727,341])
(.done [727,410,561]))
(.done [694,83,192,268])))
(.fork (.done [466,685,884,561])
(.done [694,209]))))
private theorem test6071d16 : verify pool buyer (upper buyer) 6071 16 path6071d16=true := by decide +kernel
theorem proof6071d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6071 (2^16) :=
  NativeUpperPathAPI.sound inv fund test6071d16
private def path38839d17 : Tree := (.fork (.fork (.done [466,374,346,811])
(.fork (.done [727,352,677])
(.done [466,374,720,677])))
(.fork (.done [432,233,268])
(.fork (.fork (.done [667,600,677])
(.fork (.done [549,194,826,273,677])
(.done [549,346,811])))
(.fork (.done [549,346,811])
(.fork (.done [508,600,677])
(.done [549,114,222,116,757]))))))
private theorem test38839d17 : verify pool buyer (upper buyer) 38839 17 path38839d17=true := by decide +kernel
theorem proof38839d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 38839 (2^17) :=
  NativeUpperPathAPI.sound inv fund test38839d17
end CollatzConjecture.NativeUpperForest

namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path104375d17 : Tree := (.fork (.done [694,233,268])
(.fork (.fork (.fork (.fork (.fork (.done [320,366,626,429,268])
(.fork (.done [466,210,690,268])
(.done [466,210,690])))
(.fork (.done [466,857,142,526,221,677])
(.done [466,857,142,736,221,677])))
(.done [647,566,622,268]))
(.done [387,366,571,624,622,268]))
(.done [727,880,248,622,268])))
private theorem test104375d17 : verify pool buyer (upper buyer) 104375 17 path104375d17=true := by decide +kernel
theorem proof104375d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 104375 (2^17) :=
  NativeUpperPathAPI.sound inv fund test104375d17
private def path22455d15 : Tree := (.fork (.fork (.fork (.done [466,363,808,677])
(.done [466,846,194,622,268]))
(.done [466,648,341]))
(.done [466,846,233,268]))
private theorem test22455d15 : verify pool buyer (upper buyer) 22455 15 path22455d15=true := by decide +kernel
theorem proof22455d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22455 (2^15) :=
  NativeUpperPathAPI.sound inv fund test22455d15
private def path14263d14 : Tree := (.done [727,294,853,658,369])
private theorem test14263d14 : verify pool buyer (upper buyer) 14263 14 path14263d14=true := by decide +kernel
theorem proof14263d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14263 (2^14) :=
  NativeUpperPathAPI.sound inv fund test14263d14
private def path4023d12 : Tree := (.fork (.fork (.fork (.fork (.done [697,853,529,185])
(.done [434,818,606,89,268]))
(.done [201,846,897,251,278,268]))
(.fork (.fork (.fork (.done [743,538,606,424,526,677])
(.fork (.done [727,410,83,192,268])
(.fork (.done [434,893,268])
(.done [466,455,529,268]))))
(.fork (.done [876,29,422,677])
(.fork (.done [743,893,142,622,268])
(.done [743,880,248,757]))))
(.fork (.done [727,394,529,142,526,677])
(.fork (.done [466,846,529,268])
(.done [743,893,268])))))
(.done [201,846,854,658,369]))
private theorem test4023d12 : verify pool buyer (upper buyer) 4023 12 path4023d12=true := by decide +kernel
theorem proof4023d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4023 (2^12) :=
  NativeUpperPathAPI.sound inv fund test4023d12
private def path119d10 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [727,644,740])
(.done [770,728,690]))
(.done [434,595,880,268]))
(.done [727,92,341,689,677]))
(.done [434,697,587,624,369]))
(.fork (.done [434,595,341,689,677])
(.fork (.fork (.done [434,630,658,573,568,677])
(.done [434,630,602,677]))
(.done [434,630,658,573,142,736,677]))))
(.done [434,697,341,122,677]))
private theorem test119d10 : verify pool buyer (upper buyer) 119 10 path119d10=true := by decide +kernel
theorem proof119d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 119 (2^10) :=
  NativeUpperPathAPI.sound inv fund test119d10
private def path631d10 : Tree := (.fork (.fork (.fork (.done [434,294,853,603,658,573,268])
(.fork (.done [434,294,553,690])
(.fork (.fork (.done [727,595,880,248,142,736,677])
(.done [378,439,194,827,677]))
(.fork (.fork (.done [387,553,194,827,677])
(.done [387,587,573,142,736,677]))
(.fork (.done [378,439,83,192,370])
(.done [466,857]))))))
(.done [434,294,341,122,677]))
(.fork (.done [743,416,439,690])
(.fork (.fork (.done [434,294,853,854,560])
(.fork (.done [727,814,786,902])
(.done [434,846,359,624,369])))
(.done [434,294,341,122,677]))))
private theorem test631d10 : verify pool buyer (upper buyer) 631 10 path631d10=true := by decide +kernel
theorem proof631d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 631 (2^10) :=
  NativeUpperPathAPI.sound inv fund test631d10
private def path375d10 : Tree := (.done [466,648,549,644,325,529,268])
private theorem test375d10 : verify pool buyer (upper buyer) 375 10 path375d10=true := by decide +kernel
theorem proof375d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 375 (2^10) :=
  NativeUpperPathAPI.sound inv fund test375d10
private def path887d12 : Tree := (.fork (.fork (.fork (.fork (.done [727,564,880,268])
(.done [727,394,709,325,268]))
(.fork (.done [582,625,429,308])
(.fork (.done [727,394,758,308])
(.done [727,92,880,268]))))
(.fork (.done [544,644,325,268])
(.done [544,880,268])))
(.fork (.done [457,582,119,325,268])
(.done [516,128,880,268])))
private theorem test887d12 : verify pool buyer (upper buyer) 887 12 path887d12=true := by decide +kernel
theorem proof887d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 887 (2^12) :=
  NativeUpperPathAPI.sound inv fund test887d12
private def path2935d12 : Tree := (.fork (.fork (.fork (.fork (.done [466,857])
(.fork (.done [544,533])
(.done [544,644,786,233,369])))
(.done [544,341,689,677]))
(.done [544,880,369]))
(.fork (.fork (.done [544,818,644,786])
(.done [582,803]))
(.fork (.fork (.done [582,597,854])
(.done [522,634,880,268]))
(.fork (.fork (.fork (.done [466,212,880,268])
(.done [466,212,880,369]))
(.done [466,790,365,122,677]))
(.fork (.done [727,451,854])
(.done [727,394,606,268]))))))
private theorem test2935d12 : verify pool buyer (upper buyer) 2935 12 path2935d12=true := by decide +kernel
theorem proof2935d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2935 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2935d12
private def path1911d12 : Tree := (.fork (.fork (.fork (.done [727,394,880,142,736,677])
(.done [457,439,194,603,298,268]))
(.fork (.fork (.fork (.done [727,294,880,526,677])
(.fork (.done [544,839,677])
(.fork (.fork (.fork (.done [727,173,606,677])
(.fork (.done [743,440,677])
(.done [466,719,854,158])))
(.fork (.done [466,460,846,359,54,308])
(.fork (.done [727,294,341,308])
(.done [544,839,359,308]))))
(.done [727,829,854,298,268]))))
(.done [727,294,880,736,677]))
(.fork (.fork (.done [727,294,341,43,677])
(.done [727,294,880,736,677]))
(.done [727,394,644,786,298,268]))))
(.done [727,294,341,689,677]))
private theorem test1911d12 : verify pool buyer (upper buyer) 1911 12 path1911d12=true := by decide +kernel
theorem proof1911d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1911 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1911d12
private def path3959d19 : Tree := (.done [400,154,73,369])
private theorem test3959d19 : verify pool buyer (upper buyer) 3959 19 path3959d19=true := by decide +kernel
theorem proof3959d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3959 (2^19) :=
  NativeUpperPathAPI.sound inv fund test3959d19
private def path266103d22 : Tree := (.fork (.fork (.fork (.fork (.done [715,673,677])
(.done [544,904,571,677]))
(.done [715,154,677]))
(.fork (.done [400,429,308])
(.done [351,839,308])))
(.fork (.fork (.done [727,315,277,677])
(.done [694,142,736,677]))
(.done [592,608,622,268])))
private theorem test266103d22 : verify pool buyer (upper buyer) 266103 22 path266103d22=true := by decide +kernel
theorem proof266103d22 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 266103 (2^22) :=
  NativeUpperPathAPI.sound inv fund test266103d22
end CollatzConjecture.NativeUpperForest

namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path2363255d22 : Tree := (.fork (.fork (.done [466,857,359,185])
(.fork (.done [715,608,677])
(.fork (.fork (.done [387,880,758,268])
(.fork (.done [466,857,301,268])
(.done [247,429,127,369])))
(.done [247,839]))))
(.fork (.fork (.fork (.done [466,857,84,185])
(.done [400,808,43,677]))
(.done [400,808,17,677]))
(.fork (.fork (.done [551,142,369])
(.done [727,420,369]))
(.done [466,857,84,185]))))
private theorem test2363255d22 : verify pool buyer (upper buyer) 2363255 22 path2363255d22=true := by decide +kernel
theorem proof2363255d22 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2363255 (2^22) :=
  NativeUpperPathAPI.sound inv fund test2363255d22
private def path1314679d21 : Tree := (.fork (.fork (.fork (.done [466,857,571,757])
(.fork (.done [466,857,572,308])
(.done [254,507,722])))
(.fork (.done [351,429,308])
(.done [466,857,572,308])))
(.fork (.done [466,857,142,308])
(.done [466,790,429,308])))
private theorem test1314679d21 : verify pool buyer (upper buyer) 1314679 21 path1314679d21=true := by decide +kernel
theorem proof1314679d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1314679 (2^21) :=
  NativeUpperPathAPI.sound inv fund test1314679d21
private def path790391d20 : Tree := (.fork (.fork (.done [387,752,69,268])
(.fork (.done [727,394,233,369])
(.done [544,674,369])))
(.fork (.fork (.fork (.fork (.fork (.fork (.done [592,673,677])
(.done [544,674,677]))
(.done [544,233,224,308]))
(.done [544,760,224,308]))
(.fork (.done [592,673,677])
(.done [544,674,677])))
(.fork (.done [544,674,677])
(.done [387,673,677])))
(.done [387,690,758,251,278,369])))
private theorem test790391d20 : verify pool buyer (upper buyer) 790391 20 path790391d20=true := by decide +kernel
theorem proof790391d20 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 790391 (2^20) :=
  NativeUpperPathAPI.sound inv fund test790391d20
private def path135031d20 : Tree := (.done [466,212,154,73,369])
private theorem test135031d20 : verify pool buyer (upper buyer) 135031 20 path135031d20=true := by decide +kernel
theorem proof135031d20 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 135031 (2^20) :=
  NativeUpperPathAPI.sound inv fund test135031d20
private def path659319d23 : Tree := (.done [466,857,882,265,66])
private theorem test659319d23 : verify pool buyer (upper buyer) 659319 23 path659319d23=true := by decide +kernel
theorem proof659319d23 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 659319 (2^23) :=
  NativeUpperPathAPI.sound inv fund test659319d23
private def path4853623d24 : Tree := (.fork (.fork (.done [466,316,15])
(.fork (.done [444,720,677])
(.done [444,341,43,677])))
(.done [727,690,897,308]))
private theorem test4853623d24 : verify pool buyer (upper buyer) 4853623 24 path4853623d24=true := by decide +kernel
theorem proof4853623d24 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4853623 (2^24) :=
  NativeUpperPathAPI.sound inv fund test4853623d24
private def path13242231d25 : Tree := (.fork (.fork (.done [727,451,281,308])
(.fork (.done [466,716,359,13,308])
(.fork (.done [727,393,677])
(.done [727,673,369]))))
(.done [727,690,897,308]))
private theorem test13242231d25 : verify pool buyer (upper buyer) 13242231 25 path13242231d25=true := by decide +kernel
theorem proof13242231d25 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13242231 (2^25) :=
  NativeUpperPathAPI.sound inv fund test13242231d25
private def path30019447d26 : Tree := (.fork (.fork (.fork (.done [727,690,301,44,308])
(.done [727,690,897,308]))
(.fork (.fork (.done [727,690,897,308])
(.done [727,690,233,44,308]))
(.done [727,270,736,51,677])))
(.fork (.fork (.done [612,144,369])
(.done [727,690,301,44,308]))
(.done [727,451,897,308])))
private theorem test30019447d26 : verify pool buyer (upper buyer) 30019447 26 path30019447d26=true := by decide +kernel
theorem proof30019447d26 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30019447 (2^26) :=
  NativeUpperPathAPI.sound inv fund test30019447d26
private def path63573879d32 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [727,481,112,369])
(.done [351,346,66]))
(.done [551,117,757]))
(.done [727,451,307,308]))
(.fork (.done [551,117,757])
(.fork (.fork (.done [466,46,138,278,369])
(.done [727,481,305,677]))
(.done [466,231,307,308]))))
(.fork (.done [551,117,757])
(.fork (.fork (.fork (.done [727,530,109])
(.done [770,488,109]))
(.done [432,610,705,308]))
(.done [351,346,66]))))
(.fork (.done [727,451,233])
(.done [727,481,757])))
private theorem test63573879d32 : verify pool buyer (upper buyer) 63573879 32 path63573879d32=true := by decide +kernel
theorem proof63573879d32 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 63573879 (2^32) :=
  NativeUpperPathAPI.sound inv fund test63573879d32
private def path2211057527d32 : Tree := (.fork (.fork (.fork (.done [466,154,308])
(.done [466,496,233,308]))
(.done [466,496,610,705,308]))
(.fork (.done [466,332,308])
(.done [466,496,233,308])))
private theorem test2211057527d32 : verify pool buyer (upper buyer) 2211057527 32 path2211057527d32=true := by decide +kernel
theorem proof2211057527d32 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2211057527 (2^32) :=
  NativeUpperPathAPI.sound inv fund test2211057527d32
private def path1137315703d31 : Tree := (.done [727,879,335])
private theorem test1137315703d31 : verify pool buyer (upper buyer) 1137315703 31 path1137315703d31=true := by decide +kernel
theorem proof1137315703d31 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1137315703 (2^31) :=
  NativeUpperPathAPI.sound inv fund test1137315703d31
private def path600444791d30 : Tree := (.done [727,451,298,757])
private theorem test600444791d30 : verify pool buyer (upper buyer) 600444791 30 path600444791d30=true := by decide +kernel
theorem proof600444791d30 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 600444791 (2^30) :=
  NativeUpperPathAPI.sound inv fund test600444791d30
private def path332009335d29 : Tree := (.done [727,451,301,1,308])
private theorem test332009335d29 : verify pool buyer (upper buyer) 332009335 29 path332009335d29=true := by decide +kernel
theorem proof332009335d29 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 332009335 (2^29) :=
  NativeUpperPathAPI.sound inv fund test332009335d29
private def path197791607d28 : Tree := (.fork (.done [466,889,341,112,152,101,677])
(.done [466,879,335]))
private theorem test197791607d28 : verify pool buyer (upper buyer) 197791607 28 path197791607d28=true := by decide +kernel
theorem proof197791607d28 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 197791607 (2^28) :=
  NativeUpperPathAPI.sound inv fund test197791607d28
private def path130682743d27 : Tree := (.done [727,690,897,308])
private theorem test130682743d27 : verify pool buyer (upper buyer) 130682743 27 path130682743d27=true := by decide +kernel
theorem proof130682743d27 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 130682743 (2^27) :=
  NativeUpperPathAPI.sound inv fund test130682743d27
private def path2756471d22 : Tree := (.fork (.fork (.done [351,390,233,369])
(.done [508,879,275,369]))
(.fork (.fork (.done [466,857,882])
(.fork (.done [727,451,233,369])
(.done [727,451,897])))
(.fork (.done [466,690,233,369])
(.done [466,857,571,369]))))
private theorem test2756471d22 : verify pool buyer (upper buyer) 2756471 22 path2756471d22=true := by decide +kernel
theorem proof2756471d22 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2756471 (2^22) :=
  NativeUpperPathAPI.sound inv fund test2756471d22
private def path1707895d22 : Tree := (.done [351,880,142,736,677])
private theorem test1707895d22 : verify pool buyer (upper buyer) 1707895 22 path1707895d22=true := by decide +kernel
theorem proof1707895d22 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1707895 (2^22) :=
  NativeUpperPathAPI.sound inv fund test1707895d22
private def path3805047d24 : Tree := (.fork (.fork (.done [466,496,758,251,369])
(.fork (.fork (.done [540,194,101,677])
(.done [540,720,335]))
(.fork (.fork (.fork (.done [540,144,308])
(.done [540,144,279,268]))
(.fork (.done [466,496,610,0,308])
(.fork (.done [540,488,0,308])
(.done [661,897,369]))))
(.done [466,496,359,0,308]))))
(.done [540,144,52,268]))
private theorem test3805047d24 : verify pool buyer (upper buyer) 3805047 24 path3805047d24=true := by decide +kernel
theorem proof3805047d24 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3805047 (2^24) :=
  NativeUpperPathAPI.sound inv fund test3805047d24
private def path12193655d24 : Tree := (.fork (.done [466,496,233,279,369])
(.fork (.fork (.done [544,144,308])
(.fork (.fork (.done [466,496,359,308])
(.done [544,880,265,66]))
(.fork (.done [544,488,52,369])
(.done [551,233,369]))))
(.done [387,293,226,308])))
private theorem test12193655d24 : verify pool buyer (upper buyer) 12193655 24 path12193655d24=true := by decide +kernel
theorem proof12193655d24 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12193655 (2^24) :=
  NativeUpperPathAPI.sound inv fund test12193655d24
end CollatzConjecture.NativeUpperForest

namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path7999351d23 : Tree := (.fork (.done [727,451,760,308])
(.fork (.done [727,451,758,251,278,369])
(.fork (.fork (.done [712,897,369])
(.done [727,836,369]))
(.fork (.done [820,346,66])
(.done [712,83,369])))))
private theorem test7999351d23 : verify pool buyer (upper buyer) 7999351 23 path7999351d23=true := by decide +kernel
theorem proof7999351d23 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7999351 (2^23) :=
  NativeUpperPathAPI.sound inv fund test7999351d23
private def path397175d19 : Tree := (.fork (.done [387,154,73,736,677])
(.fork (.done [387,690,674,268])
(.done [387,154,73,268])))
private theorem test397175d19 : verify pool buyer (upper buyer) 397175 19 path397175d19=true := by decide +kernel
theorem proof397175d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 397175 (2^19) :=
  NativeUpperPathAPI.sound inv fund test397175d19
private def path69495d17 : Tree := (.fork (.done [906,154,73,369])
(.fork (.fork (.fork (.fork (.done [744,243,658,308])
(.done [551,658,625,308]))
(.fork (.done [727,328,677])
(.done [773,341,677])))
(.fork (.done [466,857,571,268])
(.done [773,880,142,308])))
(.done [727,860,429,308])))
private theorem test69495d17 : verify pool buyer (upper buyer) 69495 17 path69495d17=true := by decide +kernel
theorem proof69495d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 69495 (2^17) :=
  NativeUpperPathAPI.sound inv fund test69495d17
private def path36727d16 : Tree := (.done [466,128,880,568,674,677])
private theorem test36727d16 : verify pool buyer (upper buyer) 36727 16 path36727d16=true := by decide +kernel
theorem proof36727d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 36727 (2^16) :=
  NativeUpperPathAPI.sound inv fund test36727d16
private def path20343d16 : Tree := (.fork (.fork (.fork (.done [727,394,606,268])
(.done [452,880]))
(.done [466,37,690,298,268]))
(.fork (.fork (.done [466,37,690,658,625,308])
(.done [356,880,142,308]))
(.done [466,857,882])))
private theorem test20343d16 : verify pool buyer (upper buyer) 20343 16 path20343d16=true := by decide +kernel
theorem proof20343d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20343 (2^16) :=
  NativeUpperPathAPI.sound inv fund test20343d16
private def path53111d16 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [906,533,484,308])
(.done [715,690,298,268]))
(.done [439,709,226,308]))
(.done [466,37,880,142,52,268]))
(.fork (.fork (.fork (.done [544,367,298,757])
(.done [466,857,88,116,268]))
(.fork (.fork (.done [544,367,233,369])
(.done [906,690,758,308]))
(.done [466,553,194,87,677])))
(.fork (.done [544,839,142,52,268])
(.done [466,650,606,116,268]))))
(.done [727,294,880,674,677]))
private theorem test53111d16 : verify pool buyer (upper buyer) 53111 16 path53111d16=true := by decide +kernel
theorem proof53111d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53111 (2^16) :=
  NativeUpperPathAPI.sound inv fund test53111d16
private def path12151d15 : Tree := (.done [727,692,880,568,674,677])
private theorem test12151d15 : verify pool buyer (upper buyer) 12151 15 path12151d15=true := by decide +kernel
theorem proof12151d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12151 (2^15) :=
  NativeUpperPathAPI.sound inv fund test12151d15
private def path28535d15 : Tree := (.fork (.fork (.done [466,857,561,298,757])
(.fork (.fork (.fork (.done [551,341,689,95,677])
(.fork (.done [774,559,677])
(.done [551,341,677])))
(.done [466,553,808,677]))
(.fork (.fork (.fork (.done [551,488,156])
(.done [727,839,95,677]))
(.done [551,880,342,95,677]))
(.fork (.done [551,341,43,677])
(.done [466,662,808,677])))))
(.fork (.fork (.done [727,814,786,298,757])
(.done [712,341,43,677]))
(.fork (.fork (.done [466,553,346,811,842])
(.done [712,341,43,677]))
(.fork (.done [712,346,811])
(.done [727,814,786,298,757])))))
private theorem test28535d15 : verify pool buyer (upper buyer) 28535 15 path28535d15=true := by decide +kernel
theorem proof28535d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28535 (2^15) :=
  NativeUpperPathAPI.sound inv fund test28535d15
private def path8055d14 : Tree := (.done [727,294,880,568,674,677])
private theorem test8055d14 : verify pool buyer (upper buyer) 8055 14 path8055d14=true := by decide +kernel
theorem proof8055d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8055 (2^14) :=
  NativeUpperPathAPI.sound inv fund test8055d14
private def path16247d17 : Tree := (.fork (.fork (.fork (.done [727,215,358])
(.fork (.done [544,346,811,301,308])
(.fork (.done [727,690,841,54,308])
(.done [727,481,677]))))
(.fork (.fork (.fork (.fork (.done [906,880,571,677])
(.done [906,341,43,677]))
(.done [444,529,277,335]))
(.done [544,346,811]))
(.done [466,790,346,811,301,308])))
(.fork (.done [727,294,880,6,358])
(.fork (.fork (.done [544,529,625,308])
(.done [727,215,308]))
(.done [694,15,228,370]))))
private theorem test16247d17 : verify pool buyer (upper buyer) 16247 17 path16247d17=true := by decide +kernel
theorem proof16247d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16247 (2^17) :=
  NativeUpperPathAPI.sound inv fund test16247d17
private def path81783d17 : Tree := (.fork (.done [727,294,880,625,358])
(.fork (.fork (.fork (.done [727,814,786,560])
(.fork (.fork (.done [466,719,15,628])
(.done [466,719,341,677]))
(.done [727,814,359,370])))
(.done [727,814,678,176]))
(.fork (.fork (.done [727,690,141])
(.done [727,270,677]))
(.done [727,814,786,560]))))
private theorem test81783d17 : verify pool buyer (upper buyer) 81783 17 path81783d17=true := by decide +kernel
theorem proof81783d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 81783 (2^17) :=
  NativeUpperPathAPI.sound inv fund test81783d17
private def path49015d21 : Tree := (.fork (.fork (.fork (.fork (.done [351,341,335])
(.fork (.fork (.done [727,814,3,268])
(.done [351,346,811]))
(.done [351,341,677])))
(.fork (.done [351,346,811])
(.done [351,341,677])))
(.fork (.done [466,439,341,43,677])
(.done [466,439,15,228,370])))
(.fork (.done [466,439,15,228,370])
(.fork (.done [466,439,880])
(.done [727,430]))))
private theorem test49015d21 : verify pool buyer (upper buyer) 49015 21 path49015d21=true := by decide +kernel
theorem proof49015d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49015 (2^21) :=
  NativeUpperPathAPI.sound inv fund test49015d21
private def path1097591d21 : Tree := (.fork (.fork (.done [727,215,677])
(.done [727,481,677]))
(.fork (.fork (.done [727,215,677])
(.done [727,481,677]))
(.fork (.done [727,481,701,335])
(.done [351,346,811]))))
private theorem test1097591d21 : verify pool buyer (upper buyer) 1097591 21 path1097591d21=true := by decide +kernel
theorem proof1097591d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1097591 (2^21) :=
  NativeUpperPathAPI.sound inv fund test1097591d21
private def path573303d20 : Tree := (.fork (.done [727,533,515])
(.fork (.fork (.fork (.done [466,475,880,248,268])
(.done [727,814,141,359,370]))
(.fork (.done [727,814,282])
(.done [727,690,80])))
(.done [466,475,341,43,677])))
private theorem test573303d20 : verify pool buyer (upper buyer) 573303 20 path573303d20=true := by decide +kernel
theorem proof573303d20 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 573303 (2^20) :=
  NativeUpperPathAPI.sound inv fund test573303d20
private def path311159d20 : Tree := (.fork (.fork (.fork (.done [466,792,194,677])
(.done [727,533,515]))
(.done [727,481,274,677]))
(.fork (.done [544,390,268])
(.done [727,690,658,268])))
private theorem test311159d20 : verify pool buyer (upper buyer) 311159 20 path311159d20=true := by decide +kernel
theorem proof311159d20 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 311159 (2^20) :=
  NativeUpperPathAPI.sound inv fund test311159d20
end CollatzConjecture.NativeUpperForest
