import Collatz.Community.Ledger.TriplingClockTwoNineKernelCover
namespace CollatzConjecture.TriplingClockTwoNineKernelInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def t125_0 : NCover := tree 0x991f
theorem c125_0 : gSafe mask 38 38 t125_0 2527 10368 = true := by decide +kernel
noncomputable def t125_1_0_0 : NCover := tree 0x298fb6a628dab00bd50cd9d3b4ea19d3f8a46c51f049580173a3714be8a57149e293aaa9d3f3a869d3b433700be291a092b002e746e28fc51b8a2f1144c00b801722898017002f143c2d4e005c00bbffb
theorem c125_1_0_0 : gSafe mask 38 38 t125_1_0_0 7711 62208 = true := by decide +kernel
noncomputable def t125_1_0_1_0 : NCover := tree 0x2d1144c00b801722898017002f143c2d4e005c00bc53b6a28baac5375a3db4775a39b46f31d663ce4c79a63ad5a39b46f629bad1dda3daab46f68e6ad1dda3dc53731d663ce8a57149e29385a9c00b80174c79a63ae22898017002f143c8a26005c00bd450f22898017002e4513002e005e9468c6005da2f80bcc005b45b0179800b68b6b14cd4cf699dd468c6005da2fad1ada33a67f50179800b68b63463002ed17c05e6002da2dc51750179800b68b63463002ed17c05e6002da2d85a9c00b8017
theorem c125_1_0_1_0 : gSafe mask 38 38 t125_1_0_1_0 38815 124416 = true := by decide +kernel
noncomputable def t125_1_0_1_1 : NCover := tree 0x5595fdfafecd6071b037d81bf036e2adb041e2ab9144c00b80170b538017002ebfab48aa7153e2a5ab71f6e46b71b5b89adc4db8bc54762a1d514fe29fc53f8a2f14fc2d4e005c00bc4513002e005c8a26005c00bc50f
theorem c125_1_0_1_1 : gSafe mask 38 38 t125_1_0_1_1 101023 124416 = true := by decide +kernel
noncomputable def t125_1_0_1 : NCover := .two t125_1_0_1_0 t125_1_0_1_1
theorem c125_1_0_1 : gSafe mask 38 38 t125_1_0_1 38815 62208 = true := pair c125_1_0_1_0 c125_1_0_1_1
noncomputable def t125_1_0 : NCover := .two t125_1_0_0 t125_1_0_1
theorem c125_1_0 : gSafe mask 38 38 t125_1_0 7711 31104 = true := pair c125_1_0_0 c125_1_0_1
noncomputable def t125_1_1_0_0 : NCover := tree 0x56a275c4eba275c4eb8abed13ae275c573a2b7c4eb89d744eb89d744eb89d713ad4c79a63ad5a37b473568f6d1dd68feb48368fea99fc68c6005da2fb45338a67513ae2afc4eb89d713ad4cf699dd589d6bfab9a2b5c4eb89d744eb8acf13ae2b1d13ae89d713ae275c4eba2a3c547a275c4eba2afc4eb89d6ab5a3582eed66e0bba9a4d347c4eb
theorem c125_1_1_0_0 : gSafe mask 38 38 t125_1_1_0_0 18079 186624 = true := by decide +kernel
noncomputable def t125_1_1_0_1 : NCover := tree 0x2affeea8abf13ae275c4eb89d744eb89d715eea275c4ebaa275c57789d713ae275c4eb89d713ae27598fb
theorem c125_1_1_0_1 : gSafe mask 38 38 t125_1_1_0_1 111391 186624 = true := by decide +kernel
noncomputable def t125_1_1_0 : NCover := .two t125_1_1_0_0 t125_1_1_0_1
theorem c125_1_1_0 : gSafe mask 38 38 t125_1_1_0 18079 93312 = true := pair c125_1_1_0_0 c125_1_1_0_1
noncomputable def t125_1_1_1 : NCover := tree 0xd130e898744c3a261c4c38987130e261d44c3a261c4c3a2bfc4c38987130e261c4c3
theorem c125_1_1_1 : gSafe mask 38 38 t125_1_1_1 49183 93312 = true := by decide +kernel
noncomputable def t125_1_1_2_0 : NCover := tree 0xd5132ea265d132e8997161e265c4cb8997132e265c4cb8997132e899744cb899745838997132e265c4cb
theorem c125_1_1_2_0 : gSafe mask 38 38 t125_1_1_2_0 80287 279936 = true := by decide +kernel
noncomputable def t125_1_1_2_1 : NCover := tree 0xd162e8b17162e8b17162e89b7162e2c5d458f8b17162e2c5c58b
theorem c125_1_1_2_1 : gSafe mask 38 38 t125_1_1_2_1 173599 279936 = true := by decide +kernel
noncomputable def t125_1_1_2_2_0 : NCover := tree 0x15551a31801768beb46768d699fd8a66a67b4cee98f35629bad1eda3bad1cda3798eb5818f172d6061b45c78b8f45c78b8e45c3002ee17e2dfab16ed007c5b78b66aaab7236e3ec5af8b56b169d8b46c0d781a6dc3dfd5b167d8b3f041e2a3ab166e2cbc59354d269a3d6b46c17760bbb59b
theorem c125_1_1_2_2_0 : gSafe mask 38 38 t125_1_1_2_2_0 266911 559872 = true := by decide +kernel
noncomputable def t125_1_1_2_2_1 : NCover := tree 0xa63ed7ff6ac51f4e8fafb1df65aa9d3f3a869d3b807f00be8bfe45fb002e005e8bef17ce8bdf45eb8bcf45e322ef8017217f45db8baf174e2e7aab9755cbab9b4c998646c00b9917
theorem c125_1_1_2_2_1 : gSafe mask 38 38 t125_1_1_2_2_1 546847 559872 = true := by decide +kernel
noncomputable def t125_1_1_2_2 : NCover := .two t125_1_1_2_2_0 t125_1_1_2_2_1
theorem c125_1_1_2_2 : gSafe mask 38 38 t125_1_1_2_2 266911 279936 = true := pair c125_1_1_2_2_0 c125_1_1_2_2_1
noncomputable def t125_1_1_2 : NCover := .three t125_1_1_2_0 t125_1_1_2_1 t125_1_1_2_2
theorem c125_1_1_2 : gSafe mask 38 38 t125_1_1_2 80287 93312 = true := triple c125_1_1_2_0 c125_1_1_2_1 c125_1_1_2_2
noncomputable def t125_1_1 : NCover := .three t125_1_1_0 t125_1_1_1 t125_1_1_2
theorem c125_1_1 : gSafe mask 38 38 t125_1_1 18079 31104 = true := triple c125_1_1_0 c125_1_1_1 c125_1_1_2
noncomputable def t125_1_2_0 : NCover := tree 0x34c60f31f7180e301a63ee8c07180e8c07460b8c07180e301d4603a301d180e8c07181e301c6038c07180e301c603
theorem c125_1_2_0 : gSafe mask 38 38 t125_1_2_0 28447 62208 = true := by decide +kernel
noncomputable def t125_1_2_1_0 : NCover := tree 0x2b5180e311c6038c4746038c47180e301aad180e30fd186e301c603a8c07180e30bc6178c26feae301ab72b6301d151e2a3d151e301c6036a301c5478c07151e2a3c603
theorem c125_1_2_1_0 : gSafe mask 38 38 t125_1_2_1_0 59551 124416 = true := by decide +kernel
noncomputable def t125_1_2_1_1 : NCover := tree 0x2aad180e8c0f180e303d180e315c603a8c57180e301c603a303c6078c07030d5a11c0af8c06a648cc93c0c7598a66a67b4cee02f30016d16d8a66a6774cf6a67f1a31801768beb5180e313c603a301c6038c4f189cc7598f3
theorem c125_1_2_1_1 : gSafe mask 38 38 t125_1_2_1_1 121759 124416 = true := by decide +kernel
noncomputable def t125_1_2_1 : NCover := .two t125_1_2_1_0 t125_1_2_1_1
theorem c125_1_2_1 : gSafe mask 38 38 t125_1_2_1 59551 62208 = true := pair c125_1_2_1_0 c125_1_2_1_1
noncomputable def t125_1_2 : NCover := .two t125_1_2_0 t125_1_2_1
theorem c125_1_2 : gSafe mask 38 38 t125_1_2 28447 31104 = true := pair c125_1_2_0 c125_1_2_1
noncomputable def t125_1 : NCover := .three t125_1_0 t125_1_1 t125_1_2
theorem c125_1 : gSafe mask 38 38 t125_1 7711 10368 = true := triple c125_1_0 c125_1_1 c125_1_2
noncomputable def t125 : NCover := .two t125_0 t125_1
theorem c125 : gSafe mask 38 38 t125 2527 5184 = true := pair c125_0 c125_1
noncomputable def t75_0_0_0_0 : NCover := tree 0x5554a1ba943b287e510c2866000ca179daf3b56c769c9a183fb550ed180173b3e766cecbaa8764c2179d8f8ec5934307f6a1d77002e005e3b160fec9a1c4d0c1fd9d8b4ec3a875dc00b80170ec195333afe1d77002e005d43aee005c00ba1d7b002e005c3aee005c00ba1d77002e005c3ae6005c00ba75bd2bce95e34ba9974f40286005ca019d67
theorem c75_0_0_0_0 : gSafe mask 38 38 t75_0_0_0_0 495 20736 = true := by decide +kernel
noncomputable def t75_0_0_0_1 : NCover := tree 0x149c7cd1dbf3b7f476fcedf9dbf3b7e76fd52c56756d3b7e506e3b86770e3b86771cee19dbf27071343589a1c4d0c9a19dbb2686a58aceada03f3002e005ca0d9383a89a1c4d0cedb934326864d0c9a193432686aa506c1fda756cb15b03fb26971db307f60fec1fd9383
theorem c75_0_0_0_1 : gSafe mask 38 38 t75_0_0_0_1 10863 20736 = true := by decide +kernel
noncomputable def t75_0_0_0 : NCover := .two t75_0_0_0_0 t75_0_0_0_1
theorem c75_0_0_0 : gSafe mask 38 38 t75_0_0_0 495 10368 = true := pair c75_0_0_0_0 c75_0_0_0_1
noncomputable def t75_0_0_1 : NCover := tree 0x526b6a580cb03a95fb4af9a57dcaf9aa96bf2dde5b0cb5d96b7
theorem c75_0_0_1 : gSafe mask 38 38 t75_0_0_1 5679 10368 = true := by decide +kernel
noncomputable def t75_0_0 : NCover := .two t75_0_0_0 t75_0_0_1
theorem c75_0_0 : gSafe mask 38 38 t75_0_0 495 5184 = true := pair c75_0_0_0 c75_0_0_1
noncomputable def t75_0_1 : NCover := tree 0x934f
theorem c75_0_1 : gSafe mask 38 38 t75_0_1 3087 5184 = true := by decide +kernel
noncomputable def t75_0 : NCover := .two t75_0_0 t75_0_1
theorem c75_0 : gSafe mask 38 38 t75_0 495 2592 = true := pair c75_0_0 c75_0_1
noncomputable def t75_1_0_0_0 : NCover := tree 0xa993f4c9fa993f63a0f1d073a0e4d0ce83993f327e994b65543b96005c00b9dcf339ea8772c00b80174cd999b73396672d33c6a1dcb002e005ccef8772c00b80174cf3a99eb0cf9801733dea19ff002e67eccfbaa683cd059a0b340e4d0c1fd99af
theorem c75_1_0_0_0 : gSafe mask 38 38 t75_1_0_0_0 1791 20736 = true := by decide +kernel
noncomputable def t75_1_0_0_1_0 : NCover := tree 0x9963
theorem c75_1_0_0_1_0 : gSafe mask 38 38 t75_1_0_0_1_0 12159 41472 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_0 : NCover := tree 0x9343
theorem c75_1_0_0_1_1_0 : gSafe mask 38 38 t75_1_0_0_1_1_0 32895 124416 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_0 : NCover := tree 0x9dd3
theorem c75_1_0_0_1_1_1_0 : gSafe mask 38 38 t75_1_0_0_1_1_1_0 74367 373248 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1_0 : NCover := tree 0x183db6005c00baa8696cf6b9a533da66a0c3d9e7b2cf63aa9ec353d7eaaa9eb73d767adcf59a7abd4f5587a9c00b80173d469e9f553d369e974f49a7a3d3d167a1cf41a79fd3cf679dcf399e6f553cd69e670f319e5f34be796d4f2b9e533c9e9e4b4f23a791cf21aa9e3f3c768482c1ed9e374f199e2f3c561e273c46787d43bfe77ecefba1e1b0006785d43c3613fcf0ba784d3c1e9e0b3c0e780c3bfe77ecefba1df33bde77acef3a778c3bbe005ceed9dd7
theorem c75_1_0_0_1_1_1_1_0 : gSafe mask 38 38 t75_1_0_0_1_1_1_1_0 198783 1119744 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1_1 : NCover := tree 0x9edf
theorem c75_1_0_0_1_1_1_1_1 : gSafe mask 38 38 t75_1_0_0_1_1_1_1_1 572031 1119744 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1_2 : NCover := tree 0xc7bde3de61eef00067bacf739ee3
theorem c75_1_0_0_1_1_1_1_2 : gSafe mask 38 38 t75_1_0_0_1_1_1_1_2 945279 1119744 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1_1 : NCover := .three t75_1_0_0_1_1_1_1_0 t75_1_0_0_1_1_1_1_1 t75_1_0_0_1_1_1_1_2
theorem c75_1_0_0_1_1_1_1 : gSafe mask 38 38 t75_1_0_0_1_1_1_1 198783 373248 = true := triple c75_1_0_0_1_1_1_1_0 c75_1_0_0_1_1_1_1_1 c75_1_0_0_1_1_1_1_2
noncomputable def t75_1_0_0_1_1_1_2 : NCover := tree 0x143e167c1cf8187bfc0019efb
theorem c75_1_0_0_1_1_1_2 : gSafe mask 38 38 t75_1_0_0_1_1_1_2 323199 373248 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1_1 : NCover := .three t75_1_0_0_1_1_1_0 t75_1_0_0_1_1_1_1 t75_1_0_0_1_1_1_2
theorem c75_1_0_0_1_1_1 : gSafe mask 38 38 t75_1_0_0_1_1_1 74367 124416 = true := triple c75_1_0_0_1_1_1_0 c75_1_0_0_1_1_1_1 c75_1_0_0_1_1_1_2
noncomputable def t75_1_0_0_1_1_2 : NCover := tree 0x83fb
theorem c75_1_0_0_1_1_2 : gSafe mask 38 38 t75_1_0_0_1_1_2 115839 124416 = true := by decide +kernel
noncomputable def t75_1_0_0_1_1 : NCover := .three t75_1_0_0_1_1_0 t75_1_0_0_1_1_1 t75_1_0_0_1_1_2
theorem c75_1_0_0_1_1 : gSafe mask 38 38 t75_1_0_0_1_1 32895 41472 = true := triple c75_1_0_0_1_1_0 c75_1_0_0_1_1_1 c75_1_0_0_1_1_2
noncomputable def t75_1_0_0_1 : NCover := .two t75_1_0_0_1_0 t75_1_0_0_1_1
theorem c75_1_0_0_1 : gSafe mask 38 38 t75_1_0_0_1 12159 20736 = true := pair c75_1_0_0_1_0 c75_1_0_0_1_1
noncomputable def t75_1_0_0 : NCover := .two t75_1_0_0_0 t75_1_0_0_1
theorem c75_1_0_0 : gSafe mask 38 38 t75_1_0_0 1791 10368 = true := pair c75_1_0_0_0 c75_1_0_0_1
noncomputable def t75_1_0_1 : NCover := tree 0x16553e7ea7cdcf9d9f3753e667cbd54f9587c9c00b9f233e3e7c6d3e2e7c4d37fe9c03380e99833e1e0fec9a19967
theorem c75_1_0_1 : gSafe mask 38 38 t75_1_0_1 6975 10368 = true := by decide +kernel
noncomputable def t75_1_0 : NCover := .two t75_1_0_0 t75_1_0_1
theorem c75_1_0 : gSafe mask 38 38 t75_1_0 1791 5184 = true := pair c75_1_0_0 c75_1_0_1
noncomputable def t75_1_1_0_0 : NCover := tree 0xab1d173a2f1d173a2e4d0d53a3e092b002e746d3ee69f6f0fb580173ecea7d8d4e9f9d434e9b9d3b89a183fb53ebe9f5b53eae9f5350fa78017002e1f4b002e005c3e8e74acc5f9f430e979d2b317ea990354ea59d473a96640d321e642cc7f98fb
theorem c75_1_1_0_0 : gSafe mask 38 38 t75_1_1_0_0 4383 20736 = true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_0 : NCover := tree 0x163246648cc91c649cc939927
theorem c75_1_1_0_1_0_0_0_0 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_0 14751 331776 = true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_1_0 : NCover := tree 0x1630a6614cc29c615cc2b9857
theorem c75_1_1_0_1_0_0_0_1_0 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_1_0 180639 663552 = true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_1_1 : NCover := tree 0x34c7e6cfcdc7e6e3f36984f4c23984b3f367e6e0fd39fa33f3e1fa73f467e7e50fdb80173f667e2d4fbd9faf3eee1fa73f467e7c3f56005c00bc87e9cfd19f9f53096611cc27a7e6c3f4e7e8cfcfc87e9cfd19f9f3f369f9b0fd39fa33f3f21fa73f467e7cfcda7e6c3f4e7e8cfcfa1fa73f467e7cfcdc7e4d0fd39fa33f3e7e6e8fcb9f973f267e5cfc9aa7e2c9a1ac4d0e89a193433f0e4d0c9a1b134326867e0d26867dfcfbd9f774c27a611cc25d1f8f11d623ac9a588eb
theorem c75_1_1_0_1_0_0_0_1_1 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_1_1 512415 663552 = true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0_0_1 : NCover := .two t75_1_1_0_1_0_0_0_1_0 t75_1_1_0_1_0_0_0_1_1
theorem c75_1_1_0_1_0_0_0_1 : gSafe mask 38 38 t75_1_1_0_1_0_0_0_1 180639 331776 = true := pair c75_1_1_0_1_0_0_0_1_0 c75_1_1_0_1_0_0_0_1_1
noncomputable def t75_1_1_0_1_0_0_0 : NCover := .two t75_1_1_0_1_0_0_0_0 t75_1_1_0_1_0_0_0_1
theorem c75_1_1_0_1_0_0_0 : gSafe mask 38 38 t75_1_1_0_1_0_0_0 14751 165888 = true := pair c75_1_1_0_1_0_0_0_0 c75_1_1_0_1_0_0_0_1
noncomputable def t75_1_1_0_1_0_0_1 : NCover := tree 0xaaa62cd02398af81fd9343554e0ba9c230e0f801738361c27002e706d3856a1ca3393e726ce53aa9c775021a1ca3407e726d01da80dd4066a02f5015a02750e359c6738c671bce2f870bc00b9c1b314ea621d4c4d989f5312e624c311e005cc45a808d30de61ad500fa806cdb9986731c6a8805c00ba013401e802d89a1a8801c00b801710018017002ea1fff002e005d4ffda7fed3fee1ff309fe7fbd50ff58003317e1fe7085e7f8cfef9fdb3fae0fed4fe7a9fd33f9e7f3d3f96a1fc700067f0cfdf9fbb
theorem c75_1_1_0_1_0_0_1 : gSafe mask 38 38 t75_1_1_0_1_0_0_1 97695 165888 = true := by decide +kernel
noncomputable def t75_1_1_0_1_0_0 : NCover := .two t75_1_1_0_1_0_0_0 t75_1_1_0_1_0_0_1
theorem c75_1_1_0_1_0_0 : gSafe mask 38 38 t75_1_1_0_1_0_0 14751 82944 = true := pair c75_1_1_0_1_0_0_0 c75_1_1_0_1_0_0_1
noncomputable def t75_1_1_0_1_0_1 : NCover := tree 0x298f743a16005cdcd98f3
theorem c75_1_1_0_1_0_1 : gSafe mask 38 38 t75_1_1_0_1_0_1 56223 82944 = true := by decide +kernel
noncomputable def t75_1_1_0_1_0 : NCover := .two t75_1_1_0_1_0_0 t75_1_1_0_1_0_1
theorem c75_1_1_0_1_0 : gSafe mask 38 38 t75_1_1_0_1_0 14751 41472 = true := pair c75_1_1_0_1_0_0 c75_1_1_0_1_0_1
noncomputable def t75_1_1_0_1_1 : NCover := tree 0x983f
theorem c75_1_1_0_1_1 : gSafe mask 38 38 t75_1_1_0_1_1 35487 41472 = true := by decide +kernel
noncomputable def t75_1_1_0_1 : NCover := .two t75_1_1_0_1_0 t75_1_1_0_1_1
theorem c75_1_1_0_1 : gSafe mask 38 38 t75_1_1_0_1 14751 20736 = true := pair c75_1_1_0_1_0 c75_1_1_0_1_1
noncomputable def t75_1_1_0 : NCover := .two t75_1_1_0_0 t75_1_1_0_1
theorem c75_1_1_0 : gSafe mask 38 38 t75_1_1_0 4383 10368 = true := pair c75_1_1_0_0 c75_1_1_0_1
noncomputable def t75_1_1_1 : NCover := tree 0x991f
theorem c75_1_1_1 : gSafe mask 38 38 t75_1_1_1 9567 10368 = true := by decide +kernel
noncomputable def t75_1_1 : NCover := .two t75_1_1_0 t75_1_1_1
theorem c75_1_1 : gSafe mask 38 38 t75_1_1 4383 5184 = true := pair c75_1_1_0 c75_1_1_1
noncomputable def t75_1 : NCover := .two t75_1_0 t75_1_1
theorem c75_1 : gSafe mask 38 38 t75_1 1791 2592 = true := pair c75_1_0 c75_1_1
noncomputable def t75 : NCover := .two t75_0 t75_1
theorem c75 : gSafe mask 38 38 t75 495 1296 = true := pair c75_0 c75_1
noncomputable def t22_0 : NCover := tree 0x8463
theorem c22_0 : gSafe mask 38 38 t22_0 363 864 = true := by decide +kernel
noncomputable def t22_1_0_0 : NCover := tree 0xd060b0c17060b8305860b8305860b830586130c16182ea0c16182c0c1e005c009860b0c16182c305860b
theorem c22_1_0_0 : gSafe mask 38 38 t22_1_0_0 795 5184 = true := by decide +kernel
noncomputable def t22_1_0_1_0_0 : NCover := tree 0xc01ac035c01ac035806b
theorem c22_1_0_1_0_0 : gSafe mask 38 38 t22_1_0_1_0_0 2523 20736 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_0 : NCover := tree 0x14387c0713002e005e0e1e1c3c387870f
theorem c22_1_0_1_0_1_0 : gSafe mask 38 38 t22_1_0_1_0_1_0 12891 62208 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_1 : NCover := tree 0x5838581c1c00b80130e0707035501eea03cc01de005c075803bc00b80eb54083a010301fe03ec01de005c075a042d0226043d008f80170236045d00958017024e048c03181c1c00b8013
theorem c22_1_0_1_0_1_1 : gSafe mask 38 38 t22_1_0_1_0_1_1 33627 62208 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2_0_0_0 : NCover := tree 0x1a500aea80db01be038c073a804f5438baa07dc0fd81f300ff8017002e07bc029a012d0086011c38faa039d01c680db01be015d50086011c025a013d00a6a807fc00b801740f9a07dc0fd871703de1c6d5501be036c07180e700aea805340f7aa81fb03ee07cc03fe005c00b8717009e804b40238043
theorem c22_1_0_1_0_1_2_0_0_0 : gSafe mask 38 38 t22_1_0_1_0_1_2_0_0_0 54363 1119744 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2_0_0_1 : NCover := tree 0x8723
theorem c22_1_0_1_0_1_2_0_0_1 : gSafe mask 38 38 t22_1_0_1_0_1_2_0_0_1 427611 1119744 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2_0_0_2 : NCover := tree 0x554071a036c06f80e700aea012d0086011d5438ba81f340fb81fb00ff8017002e07bc029804f
theorem c22_1_0_1_0_1_2_0_0_2 : gSafe mask 38 38 t22_1_0_1_0_1_2_0_0_2 800859 1119744 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2_0_0 : NCover := .three t22_1_0_1_0_1_2_0_0_0 t22_1_0_1_0_1_2_0_0_1 t22_1_0_1_0_1_2_0_0_2
theorem c22_1_0_1_0_1_2_0_0 : gSafe mask 38 38 t22_1_0_1_0_1_2_0_0 54363 373248 = true := triple c22_1_0_1_0_1_2_0_0_0 c22_1_0_1_0_1_2_0_0_1 c22_1_0_1_0_1_2_0_0_2
noncomputable def t22_1_0_1_0_1_2_0_1 : NCover := tree 0x2a812300958017024ea03dd0077801701d6803bc00b80eb01e6a810b4089810f5008180ff01f600ef002e03ac083a045c0e4e000c3718063
theorem c22_1_0_1_0_1_2_0_1 : gSafe mask 38 38 t22_1_0_1_0_1_2_0_1 240987 373248 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2_0 : NCover := .two t22_1_0_1_0_1_2_0_0 t22_1_0_1_0_1_2_0_1
theorem c22_1_0_1_0_1_2_0 : gSafe mask 38 38 t22_1_0_1_0_1_2_0 54363 186624 = true := pair c22_1_0_1_0_1_2_0_0 c22_1_0_1_0_1_2_0_1
noncomputable def t22_1_0_1_0_1_2_1 : NCover := tree 0x1839b87334397872b
theorem c22_1_0_1_0_1_2_1 : gSafe mask 38 38 t22_1_0_1_0_1_2_1 116571 186624 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2_2 : NCover := tree 0x2873ba839d873b839dc87470e861cec39d873b0e761cec39dc1cee0e7e1cec39d873b
theorem c22_1_0_1_0_1_2_2 : gSafe mask 38 38 t22_1_0_1_0_1_2_2 178779 186624 = true := by decide +kernel
noncomputable def t22_1_0_1_0_1_2 : NCover := .three t22_1_0_1_0_1_2_0 t22_1_0_1_0_1_2_1 t22_1_0_1_0_1_2_2
theorem c22_1_0_1_0_1_2 : gSafe mask 38 38 t22_1_0_1_0_1_2 54363 62208 = true := triple c22_1_0_1_0_1_2_0 c22_1_0_1_0_1_2_1 c22_1_0_1_0_1_2_2
noncomputable def t22_1_0_1_0_1 : NCover := .three t22_1_0_1_0_1_0 t22_1_0_1_0_1_1 t22_1_0_1_0_1_2
theorem c22_1_0_1_0_1 : gSafe mask 38 38 t22_1_0_1_0_1 12891 20736 = true := triple c22_1_0_1_0_1_0 c22_1_0_1_0_1_1 c22_1_0_1_0_1_2
noncomputable def t22_1_0_1_0 : NCover := .two t22_1_0_1_0_0 t22_1_0_1_0_1
theorem c22_1_0_1_0 : gSafe mask 38 38 t22_1_0_1_0 2523 10368 = true := pair c22_1_0_1_0_0 c22_1_0_1_0_1
noncomputable def t22_1_0_1_1 : NCover := tree 0x3501d2c00b801380e96005c00981d2c00b801343b581d4c00b876703a580170026074b002e004c0e96005c009d40707002e004e0383801700260707002e004c0e0e005c00981c1c00b801303a580170026074b002e004ea838187630e061c0c38187030e061d7c0e96005c00981d2c00b8013a03a580170026075b002e004c39b81d2c00b801380e96005c009a1d5c0ea6005c3a781d2c00b8013
theorem c22_1_0_1_1 : gSafe mask 38 38 t22_1_0_1_1 7707 10368 = true := by decide +kernel
noncomputable def t22_1_0_1 : NCover := .two t22_1_0_1_0 t22_1_0_1_1
theorem c22_1_0_1 : gSafe mask 38 38 t22_1_0_1 2523 5184 = true := pair c22_1_0_1_0 c22_1_0_1_1
noncomputable def t22_1_0_2_0_0 : NCover := tree 0x1401faa1a0d0cfe19ed40286005c09f813b550cee86734337a866b433586674331ac18fc0c5e005c00b865f0cb6195d0ca6193c325812f5558203840780c8e005c3218407080e840b081e8105c00b841308368403015b801707fe00cc01b802b
theorem c22_1_0_2_0_0 : gSafe mask 38 38 t22_1_0_2_0_0 4251 20736 = true := by decide +kernel
noncomputable def t22_1_0_2_0_1_0 : NCover := tree 0xa85c3404985bf5603178017002e18fe835586a70d461a7e0d361a5c349aa1a3d0d161a1d0afe857b0aee15ac2dd8023
theorem c22_1_0_2_0_1_0 : gSafe mask 38 38 t22_1_0_2_0_1_0 14619 41472 = true := by decide +kernel
noncomputable def t22_1_0_2_0_1_1 : NCover := tree 0x1502b6ad06f7836f869b037380030dc61a7c31f818bc00b801740dfe005c37dd069f80dce000c371869b0dbe1bdc0c5e005c00b863f00e581c70387418cd0de6062f002e005d03178017002f06330c6e18cd50ddec1bae0d3606e700061b8c36f869f50db61b5d0369842f0d9e86cb0363842f0d86159d435f86bb0d6f063f90d5e18fd0c7e1acc31fa18fc357801f
theorem c22_1_0_2_0_1_1 : gSafe mask 38 38 t22_1_0_2_0_1_1 35355 41472 = true := by decide +kernel
noncomputable def t22_1_0_2_0_1 : NCover := .two t22_1_0_2_0_1_0 t22_1_0_2_0_1_1
theorem c22_1_0_2_0_1 : gSafe mask 38 38 t22_1_0_2_0_1 14619 20736 = true := pair c22_1_0_2_0_1_0 c22_1_0_2_0_1_1
noncomputable def t22_1_0_2_0 : NCover := .two t22_1_0_2_0_0 t22_1_0_2_0_1
theorem c22_1_0_2_0 : gSafe mask 38 38 t22_1_0_2_0 4251 10368 = true := pair c22_1_0_2_0_0 c22_1_0_2_0_1
noncomputable def t22_1_0_2_1 : NCover := tree 0xab418fe0c7e18fc31f863f80c5e005c00bc18cc31986370c66a8043008e012d009e805354099e005c00b8136c26b84d3540fb81fb03e601ff002e005c0f7a80e7501be036c071805754091804ac00b8127550077801701d603cc01de005c07580f75008f80170236045d4085a044c087a8040c07f80fb0077801701d6041c031806b
theorem c22_1_0_2_1 : gSafe mask 38 38 t22_1_0_2_1 9435 10368 = true := by decide +kernel
noncomputable def t22_1_0_2 : NCover := .two t22_1_0_2_0 t22_1_0_2_1
theorem c22_1_0_2 : gSafe mask 38 38 t22_1_0_2 4251 5184 = true := pair c22_1_0_2_0 c22_1_0_2_1
noncomputable def t22_1_0 : NCover := .three t22_1_0_0 t22_1_0_1 t22_1_0_2
theorem c22_1_0 : gSafe mask 38 38 t22_1_0 795 1728 = true := triple c22_1_0_0 c22_1_0_1 c22_1_0_2
noncomputable def t22_1_1_0_0 : NCover := tree 0xc026c04d809b
theorem c22_1_1_0_0 : gSafe mask 38 38 t22_1_1_0_0 1659 6912 = true := by decide +kernel
noncomputable def t22_1_1_0_1_0 : NCover := tree 0xaa849ba0ee61dcd83b9877b0ee707730ee61dde0ee61dce0ee61dcc39d8773017f048f80ede005c113848f091e123d0147011bc00b820702378017040f0082c00b820750bb6177c08de005c103811bc00b8207
theorem c22_1_1_0_1_0 : gSafe mask 38 38 t22_1_1_0_1_0 5115 20736 = true := by decide +kernel
noncomputable def t22_1_1_0_1_1 : NCover := tree 0x1a0c7f063b0c7e18ec31dd06330c6e18cc319818bc00b8017501058017040e028d091ea126e031584a3093f06230c4e188c31180bf
theorem c22_1_1_0_1_1 : gSafe mask 38 38 t22_1_1_0_1_1 12027 20736 = true := by decide +kernel
noncomputable def t22_1_1_0_1_2 : NCover := tree 0x2d060b83058187c00b82270c16182e0c16182e0c36182c305860b60c174182c30b860b0c16182c08de005c10380a3
theorem c22_1_1_0_1_2 : gSafe mask 38 38 t22_1_1_0_1_2 18939 20736 = true := by decide +kernel
noncomputable def t22_1_1_0_1 : NCover := .three t22_1_1_0_1_0 t22_1_1_0_1_1 t22_1_1_0_1_2
theorem c22_1_1_0_1 : gSafe mask 38 38 t22_1_1_0_1 5115 6912 = true := triple c22_1_1_0_1_0 c22_1_1_0_1_1 c22_1_1_0_1_2
noncomputable def t22_1_1_0 : NCover := .two t22_1_1_0_0 t22_1_1_0_1
theorem c22_1_1_0 : gSafe mask 38 38 t22_1_1_0 1659 3456 = true := pair c22_1_1_0_0 c22_1_1_0_1
noncomputable def t22_1_1_1 : NCover := tree 0xc01bc037806f
theorem c22_1_1_1 : gSafe mask 38 38 t22_1_1_1 3387 3456 = true := by decide +kernel
noncomputable def t22_1_1 : NCover := .two t22_1_1_0 t22_1_1_1
theorem c22_1_1 : gSafe mask 38 38 t22_1_1 1659 1728 = true := pair c22_1_1_0 c22_1_1_1
noncomputable def t22_1 : NCover := .two t22_1_0 t22_1_1
theorem c22_1 : gSafe mask 38 38 t22_1 795 864 = true := pair c22_1_0 c22_1_1
noncomputable def t22 : NCover := .two t22_0 t22_1
theorem c22 : gSafe mask 38 38 t22 363 432 = true := pair c22_0 c22_1
end CollatzConjecture.TriplingClockTwoNineKernelInterval
