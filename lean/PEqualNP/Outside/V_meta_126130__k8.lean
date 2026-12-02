import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126130__k8
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 3 → Bool) : Bool := (74 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7]

def F : List (List ℕ) := enc2 3 4 (rowFun 3 fn) rows

def kw : List Nat := [
0x8390000e01b83606a0d0000330640c41802f0000001702d0580ac0002a0000a40002800000000027000000000000000001302500000000024046088000000420800f81e0000740e01b0000680c8180000000b8160000000001500000000014000000000130000480881000003c0700d01802c0500901001c0300500800c01001,
0x800000000378000dc0000006d0000003606b0d41a4000680ce19800000000194320630c41843005f0bc0002e85c0b61682c8580ae0002b0000aa150298520a20000005009e000000000000000004e09a1302580000000000000094124000480000000004708c11400044000000218000841042003f07c0000000007a0f01d83a,
0x8000002740009c00026c4d09913025c0009612a2500009300024800091000000000900000000000011e0000000011c0000008d1180000008b1142240008810e21842884106208408800001fc3f07d0f81ec3d0790f01dc000000001d80007500000000074000000000730001c800071000000000700000000000000000000000,
0x8001702dc000b60000000000016a00000000000000000000000005a00000000000000166000000000000000000000000059000000000000001622c00000015e2b80000015a2b055800000000000001542a4540a714c000528a400000000000000000000a30000005100014200000000000000000000000005000013e27800000,
0x8000000006b0d5000350698d2000344000d019e338000cd19800065800000000000ca0003240000000000000000000000000c800000000000000000000000000006380000000000000000000000c6000000000000000000000000031462000186000000c2182000000c017e2f800000000000000000002f4000bc1762e85c800,
0x8000000000010720c4148210320400000000202000800ff0003f87e8fc1f6000000fa1f23e0000f70003d87a8f4000000798f21e2000000f01de3b8768001d8000000001d63a8000000003a4740001ce000000001cc39400000000000000e4000000000e300000071000000000708e01be3786e8001b80006d8da0003646c0d7,
0x800000000988000000009812f000000970000000009680000000096000256000000002544a4000002500000000024e49800125248000919222424808f91e23a4708d91a0000008c91822e0000011622a0008a000226448889100000000000000043c0010e21a000000000004308590a000424001080000000000000000000000,
0x95a2b2560000002ae00000156000000001552a800000000000000a995200000000000000000a895029e0000014e00000000000000000a68000000000000029852ca5000000524000000000000000029051c0014628a000a2143284000001412800000013f27c4f40013c2764e8001392704dc0013626a0009a0000004cc00132,
0x98b314624c418730c614c200000060cc11813005fcbf17d2f85ecbd0000005e4bc1772ec000001752e85ccb90000005c4b816f2dc0000016d2d85ac00000000000000000005a800000000000b4800000000001682ce00000000000000b300000000000165000000000002c858c00000000588b09602be578ae95c00056c00000,
0x9bb3746e4000003706dcdb0000006d4da1b3364000001b13606bcd700000000000000000000001ad3586ac000000006a8d480000000000000000000001a834e000d300000000000000000000d29a4346688d09a033e678ce8000006700019b33400000000000000cc99832e658ca994326648c89900000000000031e638c698c,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c500000000000000000e21c3384704e01bf0006f8de9bc,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c838e7180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]


noncomputable def kk : List Nat := unpack 11 kw

def pw : List Nat := [
0x97481a58dff967802582019610013b4351bc39201c8b85f22a6e4899b8620514370030d251dde8c138002c8e98738e6208d98538a6188c9833866113416223e5e8e497ba1e5e0369444ce57e0515b80a571000d700c5b25417c80e575110fc0505c26517d812579221210945d2069637fe59e00960806584004ed0d46f0df1c8,
0x95f81456e0295c40035c0316c9505f20395d4443f0141709945f60495e4884842517481a58dff967802582019610013b4351ca00e4542f113370c40a286e0061a4a391734eef4601be390474c391b30a464c1a682c447cbd50f2f01b4a22672bf028adc052b88006b8062d92a0be4072ba8887e0282e1328bec092bc9109084a,
0xb1929ec54a506a39447cbd50f2f01b4a22712d09bcb326b2c899cafc0a2b7014ae2001af01cae919306018b62221f9024af11b30b2a0be0282e09109091d30f328be84a2e900cb0c012c0ffcb3c0d2c6002769cb28ac442e86e006448038692a845cd311534af1c649bc392474c391b30a464c1a722d247cbd50f2f01b4a2267,
0x968814740002713b259a051d00009bcec1658147400026c3ae592051d00009aceb162814740002683aa57e051d000099cea17ba1e73c001c93a65ea879cf00047ce9179a1e73c0006d3a25ae879cf001028e817e9da72c0050f39e5de769cb000694e71769da72c000fb39a5d6769cb00012ce60072261cc8b87022a1b18d952,
0x8ad3c00105781615a6bd5a0eb0107785898d1665b80020a41b2a0030042ac564ef8171580115b0ec15e62c010001665b85898d00083654006008564041de1d0acc0a0080002b0020031da2c4c60af314d84488b32dc0010420d950018021573ba020ad8952b2250ab893000571b11dc2d5028e80004ea76cb4c0a3a0001391da,
0x80e00e5b4028f56c4770ae96f0012a10720016278c6c00831caac070b00082bcf08ad3c0d784815a010564ef9573ba0147ab623b8574b78b32dc01c6bca930683c41a0c0f282c3a2090e280430800620c618d31e63a464f10000063cc049b057006c028f5000838033632b02bcf08000063a4049af5680540020a00c010ab35f,
0x80e160799001e500e5b4028f56c4770ae96f0012a0ab20e41a79c0c0ae008adc790ad35e020f20b32dc0025415641c834581e60082bc068ad35eaa86c0083c82c4f18b32dc0025415641c835001e50082b40b8af3c2ad8761593bc008000072da2ccb70051ead88ee15d2de0025420e41a2c0041e400000c798091b0ae00e2ab,
0x979136354cbb7b13cde44e0291f835cb90272300011122f461329c297d3d6014689b219e6c4000d61a85e0bd0d20567a87e82a328b340f800445328be8d33d2014699b31a26c8679b11aa6f81500104a440138fa70628dbb09a2fc024be8a72f6298bc8a50523f00022245e358c020c402025c21e8000024790031a8ad80caab,
0x8282f8090699ef0125ecc9979324348f697d3d65fc540d72e4604b98004448bd184ca41c831c29ee00a3440f0cf03a354da2cc1fa0a8008253d80a47e0272300011122f460359063852fc348f68051a20d06a83119e0b96d9165b043c0022f460359063851a4094f60051a20d06782e5b64596c10f048004159ea1a67a4bd89d,
0x8002b8559aa9f30082bc068ad018000590b05567c81b0d43d4b688c82a3e034cf7825220e0c5197e0125f45397b14c5e452b853dc834f38291f835cb91812e6001112264548bd184ca950559071f100a344128cf05cb44832d8226354cc02600235cb90252200011322f9940a0bfb821a40a8f800104e428159b35a80a00022a,
0x8d532c35cb9000994348150ce2f67e8028d532a344c80d72e4002650d219c5e4fc9f070628c0022645f328140d2054830bf9f80020948782721cb64172d60540011622f0500a8679f700a354100d103c33c0e8001ac349002cd3ec0105881c15e06d5c8f715a6bc000b22ac83c049f53e42c407000164aacfa0082b6228ac889,
0xa2f46132a541563fe3f4151fb59a7d8148fc1ae5c8be9fd0008891622f46132907a001a47f8f5b8414e0011122f461328be9fd0000146b0031aa01cb6aab3e82ccb7000950d50042013f84596d0340480046800504e4606a9987082a4bf0092f67e8bc9f919e7dc6b9723025cc0022c45e8c26502841e348be02a3f601468991,
0x80940a82500a0e1a45fd010051a20946a82919e0b9689055aa4256c10f0008991522f1ac8246937b6fe095008a16fe424bf0090487bcbd9932f26496a0283025cc0022a9940a0be2091a680054b8522c5f8048243de5ecc9979324b681a8d23fc804fe0093ead54f9a0e3e20a47e1812e65f4fe8b32dc574b78004448991522c,
0xab8034acc0a2af0242b0020b13182bcc51563feaacfa0b32dc0a47e0d72e4604b997d3fa001112264548b117a309952a1028051a2078679b15983f4002221ac348bc0d40568107e82a31eb340e8ce3f2001114ca1a45e5019ea1aa6f81500104a804138fa2f6298bc8a56fc285bd09f6ec269c28a80523f00022244c8a9178d6,
0x9cf23e749391da4ea76d389d94de761359d60da745339d4000f21e331040e810bca030547ec69a0041c3d9040e71aa5fc0316c950814be9fd1ae5c8148fc9966151888545c1ed168754561c91386e44618c00310628c618d31e63a46d031fa19e7dc15a041aa658bd0092f280cbfa021a6801078f7400361040e840838804189,
0x85e226175882070d25508f9d24ea76c369d14ce751391da000f21e320a1a0708dda0e104c78ad2753b6001e406f232824699c637a9484331e2b49d4ed8007901bc8ea0801671cd61c535670cd511c00e46d031193c444c399170e04543631c2aac7cac31b2a4c64a7b152941a80186f28a6f4669bf19c704678692a8724e9d0f,
0x8092f682cc097300132911a0f1a45f0bc02a41e004138fb04a3e1bb89959a7d8149711ae5c8004ca4463481517f400838020b10382bc0d8ad034000592b841a7ccab888000571aaa0c1f609800acd03a0947c8ce3f4ddc4b8292e2002652231a40a8bda0b1a2710de230108468039194124750431e2b41b80186b28445c2f915,
0xa1300a3440f0cf03ab307d8260020acf517b13a0947c8d532edec4f3771305f1081794220a4b88d72e40026523144a8bd11a0f1a48488102a31eb38108ce3f2002652251a45e5088051aa0dc6882f5b6468679b15b24541520f1ae5c8004ca4628bd11a0f1a45f0bc2103f80247bb55418ae10695d2de2ccb74a93008010717e,
0xa44402680243991ee85c01047246134db2f107e12ce600048e120cf0f542c0082392309a6d57883e0967300024709067079a1522a0a909ad80603490900046289517cca44683d0a1fc0123ddaaa0c570834ae96f1665b900099952601bb0fb2fc024130012fa650149713025ccbc9922f664c128f859a07c004ca44683c6982a,
0xa1508c0087ba1733e2b8ce8ad0924f8d08ba7302b1cd0b074c2f07ca184003600400000a3d0018f3570835b11dc2ba5bd559f41665ba5496c00e3d87d9cd096730002314a294912a474469110704c346864d21a2014134939a134667cd119d34266cd02f00853b4e59a539c00112a471f28600104723a134dbaee07812ce6000,
0xab841ad88ee15d2deaacfa0b32dd2a4b60071ec3ece684b3993b4e59a539c00118a514a489523a234888382621d0041249f047248e985cb9b15c12ce60004a491c2619f4380082493e08e491d30b87362b4259cc0009492384c33a86c030f73383d4cd8f33343c4cc8fb39b3b4e58001f0130cda1a0a03c0032fa2683d50b0f3,
0x8f40063cdb11dc570834ae96f1665ba5496c00e3d907a1448a2fd110627765066598545c1ed8e1531f2861230c377851d120686245187d9cd4ce751341d54e47680011b46271c34a514a4c450f0501e00197d1341e68547aa1608c0082491f1ee67dcc0aa340028cfa1c33a86ccda1a3468647ca184003600400000a3d0018f3,
0x8f74182b51100104e42c128ff6fc281bc89c2f8024bda202fe7e0158fd59a7d8bca030525c46b9723025cc004ca44a8bd1120c9508005695b44c8a869221388338fd0d532c002654a815a56c6902a2fc5ed1000415a03c5881915e061568db56e3bc002024182c802a1f00c3d41d0f30723c41c2ee2443dcdf84c43a02000005,
0x94978431ddf0c54984c0ad0084904a97b84b2b223979844412395ad8e340a380ab9895660515801355e04814971996615120686245191707b63854d038495ea4b5250c6780531009fc6aa830ae96f00400002a1f1665ba549810126fc038dd4061057892748c30dde1474de761359d64d0755361d74e47680011b38e1a51104d,
0xa1f2ba5bc5996e00e374049bf952605068544061047b0061ea148798471e20f57d93a5ea4b578927494319e014c1f2861230c377851d120686245187d9cd4d0755361d700046ce38694a288826a24124568043611dc564c5957314ad80c15d2de001064a801000c57a233de0947f17d3d2b3c118d24428ac392270dcc64a7315,
0xa155f815c0025248e67079a26026ac4720ac008020000b13182bcc50051e800c799563ce83c2d20c0a6818242fd278be89a2f42561180104927ce985e3623b8ae1069a2014574b78b32dc01cb69a133f2a4c084b398694e74ed39600118a514a492c2619a3386787ba2501056cc715931a55cc60b00082bd118ad44400800005,
0xa271e68987ba2533e870cea1b33686826a2444618d88a1e1f2861250c648c30d12068780531de147624519298d34a032c3400338c02c379bc38a345180840d6560de8cd37e338e08cf78c828e19a81f6734259cc4d875d341d50da744e49d34ea76e879cf000f208db1f4500187a8581e21587d9cd0003e07b0f25f889c9e848,
0x8e255e049041dd0107905600400a3d45898c15e629b10931665b8ab1e700e3d9060b5952609078bb340028cf8b91f6734d29ce0003d87c19a490930ce04774a3c0d13a6454140780065f44d07aa1608c0082493d5f889c79a2633e870cea1b1f6734259cc000945290f60983e123a290a03c0032fa2683d50b0460041249eafc,
0xb1d40c93463a4918ac6ca93c32a0c64a7bbf296c54a53112841a80186928eef461a4745266d0d06f2b412ce62713b29bcec26b3ac99cea06d3a29a0eaa753b60008db1e38e945290f60983e1168b83388a8000f8334921263a608ee947b0f03448b1138f30ae0007b0f85f88ac030f30863d4252f3250bdc9739c162e8059a04,
0xbbd186ee85fa4724e910912f007abbc1c0f000c3d4290f30a23e42dafb274bf09f84c45c1bcad23110a1b4e8a683aa99cea0fb39a9d4ed800236c78e3a514a43d91780a346690d09a333e688ce9a13366807c22d9da72cd29ce000c78e3a514a446c7b04c45c8b0d18b61e2141d393c7484d57d13408c0082493d5f88ad1787c,
0x99b33867ccf22e0f6c70a9a713b29aceb26f3b012ce62673a89c8ed1a539d3b4e5800236c78e3a521ee13034a454647a1c29ee1ae5c8c09730013291822f444839008094188c431b11282889120680061aca1bba17e910912ef076804fe00937ed550615d2df2a4c0a673a81b4e88002361b8e3a511ee135180030d251c35943,
0x93249e321d10b478a545162056348191386e62a525df0c54904a5158725e41158c94e408389e10c755e0492612f1580117b04c1626305798a410774ab1e74188c4041fc00a3d10003b41e169771205fa4f42400208e471cc8ab44618d889417742fe659854622140396d5708345996e6aa830ae96f952604d100a34267cce99d,
0x81000e5b4ae96f0012a00420315e8d4f20b13c60246c2ab3e82ccb700095080106a0e4680105680f1626305798a55a37cab1e7404101062315e048d118ac41e3dc2300273285c041fc0924790003b5708345996e6aa830ae96f952604d100a34267cce99d336670cf99e096730d29ce9da72c004ca4603dc2624745e91177a33,
0xa3a00a3541b8d106833c198001ac34907ada4720041391704a3f8159b35b40d5678230000a1182252f834d1c00104e438128fe0566cd6b02c59e08c691fe0525c4be9fd0013291822545e8011120f4588dc6424e262f14a8ba2168c683aa713b20008d9c73461a423af945a8d86e3571180100015a01000c6c95931655cc52ad,
0x8b32dcd88ee15d2de0025400841c8ec028cf05c354168d1056b6087ad62180900082722eb691ca0b09cbe51b22c46e1180104927abf02d1a2014684cf99d33a66cce19f33c0ac7eacd3ec34d1c17d3fa8b83db1c2a68903431228c0a4b88d72e532cc284b3989a0eaa723b4694e74ed3960008da3038e9487b84c0d28011120f,
0xa2e0f691861a240d0c70a9bbc28ec48a30292e235cb94cb30a8c442aab3e82ccb74a9302135180f645e1bcad04b3989c8ed2683aa9d4ed800236c78e3a514a41a51f11505484d6c03000132917a0f44634d1e8082b6230ab8916ac369b00ed2b27780100000e5b4ae96f0012a00420341a0111e00000a3d0018f300e5b55c20d,
0x9c6016714d4a3110a1bcad31f45070cd44cb30a6f4669bf19c70467bc641412ce62713b29bcec26b3ac99cea06d3a2694e74ed396724e9d0f39e9d4ed80079046d1f8051aa0c86882f19e6c56c9150540041391704a3e16d23959a7d8bca111a68f5060535f44d0230020924f51123a5f81690723b0123610083c5de8cd22a32,
0x91c0de9040391d3584644186f2b445c4091510044c3f91f3a543ce7a753b60008d20f38ec792023441814d0083c41e1697d1385de4797e93d0900082393574a2d917a0545a1d51587244e1b9228bf44618d8d95263253d8a94a77650d889420d400c34a3e344028d099f09a8c0cf99e33a674cd99c9526047b22f4a634d280cb,
0x9470d000c37a4123a2183595863c900be9fd45c2d9d21353440282300234267c2493d09a4e9298d34a032de320a2368fc149711ae5c8c0973336670ce99d33e6797e05a4d0754369d14ea76cd29ce096732769cb000f22650f75f680107a3044471d210072328248b9ba22a6e4899b837a334df8ce38233c8da3f23e748003c8,
0x84d274940659c648670c683c6414be82a19d33a66cce19f33c694e74ed39612ce62683aa9d4ed86d3a2001e44ca1ee8350020f460910d59c4016470d71bd19a6fc671c119f43ce79c93a73b4e5800790708e32430125fc5497b144e148b38021a0900082722e0ac7eada472b34fb17940634d1c22c46e89057b9a24891861bbc,
0xa0a2368fe6597c336670ce99d33e6797d0544d875c369d14ea76e769cb000f22540f741a801228051aa0c86882f19e6c56c9152f28441500104e45c128f85b48e5669f61a68f5112420525c46b97245c2d9d21354482bdcd12448c30dde1470d000c37a4123a2183595863c9008da3f08c0082493d4a634d7e05a344028d099f,
0x91f3a49c8ed2683aa001e4201404471242080dc6b2879cf000f20e391d48e01c8987322e1c08a86c2321858d95263253d8a94a622508350030de9048da3f23e749389d94de761359d64ce750369d1000f210086823891912a30488928633c02981a00186f4824744306b2b01349d31e48094c69a50196719219c31a08391a3c6,
0x8ad01e2ccb715d2de0025420315c0155624b0082c40c8af030adc7920c0f2460038ad01e44c3b1170cc45432aad1bec70a9b1228c8092406848c020fe11b47e475248b32dcd550615d2de47ce92723b49a0ea8007912a100a4a48671d239c335543ce7800790475248072261d88c86722e1988a86563854d891460d09188da3f,
0x9812e60026520d0548911722d4448ac6924f00a33c108d506434417acf200b64890001ac8351222e1a409d2720f2fa260bc8966ec3ec1300104a3e1669f61a684c149711ae5c8004ca40083c1522349a028d19a434268ccd9a033e870cea1b1f08a6769cb34a7380025248e9447b04c498020ab98c2b6230ac88b160011ab0dc,
0xa414a032de320a4a634ce31ae23a925359d64de7607d9cd4e27648f9d24e4769341d50da7453a9db9da72c003c895094488b821480900097e01209c8917d3d25ecc9979324b60180292e2604b98009948341522e44434d280092fe660be9971a8014678272f62886882b5a8421c010d5ac4301200104e938bca030525c46b972,
0xa254300ace00f800c3c41e8f50a43cc28af8266bc493afb2741312624f190f14a8b1a0e882875157312ad00a8ac0082c408aac4960111e0af46a3dd22a020ce8303c91800e44c3b24618645c331150cac70a9bbc28ec48a30680061acac31e4808391d8091b0805251812e635cb90292e2aacfa4cb2f8574b78b32dc46d1f86f,
0x9536245183424640035c8c98300c5b25425123a9248da3f23e749391da4d0754003c84a4660bf0091a8014be89e19e091bd1045a040d130465e44a9248c577e5258a06d408385ac08d2b0020ad88f6ba39904871632539e10c72f62886882b4984c1c010d5ac4317b84d04800515a4f04e938bca031a694111a4d45813d17855,
0x8692a645c3c1150eec752a11f3a499cea4ed3961b4e886b4a69c8ed0004a28b88c25501671cd61c3354470039c51946f4649c11826fc601170cc45432bc62a8ef0a3b1228c1a00191b0f61bcab1130ec724e9d0f39e47ce92723b49a0ea86d3a21ad2980045c4618ea542b29d4edbc84a400035a5300e44c3b1170cc45432b1c,
0x86f2ac130d21a201467cd119d34266cd01a13473b4e5a723b41b4e886b4a6694e70001f24618ea570082b4078b13182bcc52ad1be558f380847683c41a020cec7cabb1228c1a0018b32dc1bcab4a9306c703d2723b41ad2986d3a29a0eabc84a49d4ed80041a4652b1bc23401ce28ca226175e30cc620514e31ae0dc00c8e87e,
0xca93068352b2673a81b4e886b4a69c8ed0002329642e2fd2808c0422521a4468039c635c44c2e91d386c78ad31028a1b8018692a645c3c1150eec752b84c3486880519f344674d099b340684d1bc84a447ce94ed3969d4eda673a81b4e886b4a69c8ed1a539c0007c9184b06b8e38cb23a1f52893a78c5517d0550d000d17254,
0xa0d1665b9aaa0c2ba5bc004a84460a907a5d0082c4088af020ab06f0ad02e80c20ab61e2bc4928084761200120f0b411c9d8f64562ccb74a92d801c7804b3983e52d00041894d2304c5f8970298f6456be89cafd2803e52d00041894d2804d4b69608ca590003e52d1fc400180049c1620514370036aa830349532ba5bd8e879,
0x9c245e1f112869444188e21bc620515899480dc00c349539525b0038f04a4348259cc232965e42524d075435a530da745391da4ce7500031c41871c8da6000c3d41d0f3072bb88d8460041249b2fa4bc3e52d0fb39a12ce60004a0914260f61e097c030f50a43cc288f94b43ece68001ec3c17d25e3f8801268091ef32cbe2b8,
0x9535708345996e6aa830ae96f1ae5ca6597c9525b0038f00967307ca5aa1e73c8f9d2232965e42524ce75035a530da745391da4d875d341d5000c71061c74c40082492508e46d7803d5de0e0259cc00013122a461e29840104924a11c8daf007abbc1c0f04be3dc2ca0f4babf12e04d4b691c6224417c9452abbd184ee85e82b,
0x9ae9da72c0006f38c98c028d104434c130d506233c172ce202b4883ad82280a926a22156894582291648bc5bb98240e6c9339f258e949b84800411c8daef076804fe0091ee8382c8f64be3c530afc4b8688d6a4b0de91c35a440c89443f04d386714d591c00e46d302521a44543b9170f0c4ca431729a44c2eb1028a1b801869,
0x84b3984652c91f3a499cea06b4a61b4e8a723b4f21290006383dd329fc0123dd0003b41c1657711b5f84ec230026aa8315c20d0924d8ae96f1665b97d0549526047b25f1e29852386b4881912887e09a70d88145626521290d2418988e32630dc00c3495309673035a530da745391da790949341d54ce7500031c23a990de91c,
0x8623886f08d00723a991290d238c98c8985d626521881450dc00c3495322e1e08a8771f29688ca5923e749e42524d0755339d40da74435a534e47680031c4cc008269bf08e4ec0423b5fa1642493641e9757d054952605290d2418988e3263444188159c24a29551787c23401c8ea6422e1e08985d620514370030d254c8a877,
0x80022a9bcabbc84a49d4ed8684d40018fa6e2a89c8ed0684d4001e326d28e9a0ea8684d4001de26c28c9a0ea8684d40018926b0061ad2986d3a21bd340000d09a92a1194b2c713300045c9a4ab2723b4c71330000de9a03b31c4cc00089a674be3c53084d280bf1158f74ca91c6224417c9452abbd184ee85ea2f0f889434a22,
0x8c338c6b88e8874a49d4788505f44d0230021f29687d9cd7789b2769cb63e9b928274096730000f60901313b06a2386b923a4c38e3498926b9da72d28274790948000f60989493a9ae38e32c8e87d9da72de326d638998002504e8325e326d0006f5398c17789b0001c14e4301de26c0006fd388666249ac001174e01958926b,
0x9812e600265225054340670d24f40041391704a3f96d03459e088002254600a0150d14f2014678211aa0c8698301a20bd679025b2455120681ae5ca6598545c9a58926b0008348d82b4f049d2306a5e00f48e1ae1e0978e38d25f64e9299405f88ad8926b9da72de42524a09d07ca5a0003d826a7700c3d41f8f307cbc091a46,
0x8002349fcd74ed3964753e80038c9f8059c7358714d59c3354705391c93a66f5399bf4e343ce786f4d00008ea7d00209c8b82521eb6819ad905c3393d0d34f63453c82b4f00a4b8a3110a890344cb30a8b934b1f4dcc493580041a46d3e1942f88e01497100132912a3005434d3d8092fe660be9971a8014bd9fa2f28446b972,
0xa7a996a011228145c9a518a82052a100002a1a03494520c2baa20003555125be54a870005754416c00ea18004a950e3c106a8300001d43172996a00000d750a5c665a800000a54227c2349fc0020d5062158fa6e2349fc002315041a18926b2349fc002245026148d27f00132d400072329648aa6f23e74889a6722e9c08ea7d,
0x80059aa50fe4a950ed554480952400100a9337c0a9458d452200004a9200a35d428d351e345470cf5200006a291042b3d4680019ea40182d951800069a8f05eb65460001a2a38812245020a94580059ea348aa2e4d20a9458005b2a31450d34f63453ca3150489140ccb5000a542000054a2c0082722e09487ada066b64170ce,
0x8485369dc7ba990001354d0ac73247cd100a090008d099f08e4d026a305f614ccf99e33a674cd99c444a5522a9834a738259cc9da72d282740de9a0e327e2349fd06a830003dd4c8bf38c9f9dda970009154c1410d09a9339d4620a58003bb52e18c8d27f444a540031052c3f41528b59aa500022252a7d86ba851a6a3d00a93,
0x8061f67347ca5a1e2a787ba991e6a7c7aaa0000a84e38d45223e52d4cb50068d4e8001eaa80e30d45223e52d4cb50068d4e8001e6a7ce28d45223e52d4cb50068d4e8001e2a785622252ae654e000346a748fa455301214d800732a713b0f75321354d000]


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F kk 11 pw (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (74 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 3 4 fn rows (by decide) unsat

-- gate elimination by restriction: the lemma and its helpers are adapted from the public proof of L-meta-70670
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

def f0 (x : Fin 6 → Bool) : Bool := (8609324964886151152 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (1465187580 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (4334 : ℕ).testBit (tableIndex x)

theorem e0 : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem e1 : (fun x : Fin 4 → Bool => f1 (insertBit ⟨0, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem e2 : (fun x : Fin 3 → Bool => f2 (insertBit ⟨0, by omega⟩ false x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lo2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e2]; exact sub_lower)
  exact h

theorem lo1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [e1]; exact lo2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 8 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [e0]; exact lo1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩], 13⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126130__k8

theorem PEqualNP.Outside.V_meta_126130__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8609324964886151152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8609324964886151152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126130__k8.upper, PEqualNP.Outside.V_meta_126130__k8.lower⟩
