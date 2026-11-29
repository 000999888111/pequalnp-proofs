import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70622__k6
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (60104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw : List Nat := [
0x1000000000b10000005800015e000000ae000000000000000000000000000037000088000000000002b400000158000000000580ac558aa000000000a9000000000000002a0000a70da10c3606b0120380400600e00401805,
0x1000000000b7000124000000900000000016c0003901d08e118000000000000001c0000000000016a0000002d0002d0598710e011437800000000000000000000000000000000000000000000001640000000000000000000,
0x100000000000000000000000000000000000000000000174000000000000000000000000000000000000000b90000000000009800017000000000000b80000000000000000000000000000000000000002580009400000000,
0x118a0000000009a000000000000000000000004818000188000000001860001780b1843040000000000000022000000000c00000000000017e2f8000000002f4000001780440202104007c0f0000000000000017600000000,
0x1000000000000000c4000000000000000000000000000000000000000000000004e0000000000000000065800194058000001920000000000008c000c800000000000000000000000000000000000031c000c601e00000000,
0x1000000000000000000000019e000000000000000000019c000000000ec1d40000000000000074000000000000000000004f0e633400000198000000000000000000000000000000000000000000000000000000000000000,
0x1000000000d3000000000000000000000000000000000000348000500f41e43c000000000000000000000000000000000000000000000001a2000000000000000000000000000000000000000001a00000007700000000000,
0x1000000000000000000000000000000000000380000df0000006f0001ba1fc6e00000036c0007e0000000000000000000000000000000da1b2360000001ae0000000000000000000000358000000fa000000001aa3503e07b,
0x11d800000000102030000801d63a80000000005c00000000000000e90000002a0e81ce00000000000398000320a61480000000000000000000000728e41c63880000000000000000000000000000000000000000038400051,
0x10000000000000020800000000000000000000007a0340003cc000001e400000033000000000f10000000000000000000000000000000000003c0128001de000000001dc00076800000000000000000000002400000000000,
0x11063dc00000000000000000000007b0000000000003606a158000000000002a8000003d400000000000000000000000000000000000000000000000000000000000000000000026000000000000000000000000000000000,
0x1000000000001fe3f800000000000430fd00000000000000000000000000000000010a00000000000000000fc0b0000000000000007d800000000000000000007d0f900000000018000000000001f00004205700000000000,
0x120c41400000000410438000000000000000000000000000000000000000000000000000000000000000000000000000000000000081902000000000000000000000000000000000000000000000004040000000040000000,
0x1000000000000000000000021e0000010e00022c0010d11400000000000000860000000000005d0000002e0280000000005b216000850001120004405a0000000000021209c00000000420000000000002c80000000083837,
0x100000000000000000000000000000000000000000000000000000000000002f9192300000000000000000000000000000000000000000022e0008b0000004548a00022644846800222230000000000002f11000000000000,
0x102600000000000000481210000000003c0000004783b0740000002900000047000000000068100000000000007218830800000000900000001808f91e0000000000223a0001c11c0000000011b0000000011a00000000000,
0x1000000000000000004b1250ca0000000000000000000000000000000000000000024825491800000250000002440000000007c06400000000000498640c6000000000000000000000000000000124000000910000000003d,
0x1000000000000000000013500000000000268000000000004cc000000004c8988000004c09792e0000009692c000000958972544a494127000000000000000009300000000000000000000000000000000000000000000000,
0x107e5180500000051415144286508000002825009f93e0000009e815028068000002784ec0013a00000000000000000000000000000000027200000000000000000000000009c0000000000000026e000000000004d800000,
0x1000000000000000003395f2bc574ae15b03600000000000000ad1592b0000ab9560005540000000000000000000104aa1532a45445009f13c2744e09b1341984c9500000000000000053ca714d29852ca514913052020147,
0x100000000000000000000000000000000000000000000000000000a400000000000000000000000000000000000000000000000000000002cc28c00000000108001651441a0000a12c858cb11610000000000000058000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a14c00000000000000000000000000000000000000000000000000000001a452800,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P : List Nat := [
0x120a0015f92928777cb30004064a0a15df2cc0009d92728377cb30000d64709d5df2cc0025f1052512e893a5a0692f494806276a3082cbf12d5e814838278af88e5ac2881a8a04b32552d4964b725d2e497cc1262002ef966,
0x15b84cc9c4be20a0016b93226f2f8828005a64c49b4be20a0016813026b2f88280059e4bc9a4be20a0016512e2672f8828005924b4994be20a0016392c2612f8828005884ac96cbe20a0016192a2572f8828005822584b4be,
0x120a4ec93abf2521ac8e2d0260b0c955df2cc002d69f91ca005c381d0d8000970070ce0f03485f26a55c999552625522d8ed8a03949c83e26e026bd02957e4a43591c27649d6512e58225aef9660016b4fb9052732f882800,
0x10d22383380c26a5662b0eb8aa3a49c83e26e026bd0293ee414fc8e527649d5f9290d64716392c5884aeef9660016b4fd8e800e4c40f12f0cee180086c00019c1e8690704d4ac1332ad18478c521d04e41f1370135e8149f7,
0x126a080999642622849786770c004360000d22483380c8bc3c22a8ea3f81a8fd8e83f2394fb9053fe5149b8094025189c83eaf40a49d92757e4a43591c59e4bd6212b4064a0005ad1d201c9981f2622849786770c00436000,
0x10ce41c1f00051a0e81a8e101072c721c91c671c711c51c273c338008747303506a3fe578fe95d3f6570fc95b3ee5689c15f4064a2ef966b5a3a4002001424fed68e900073c3393eb5a3a40010707c4f6d68e90000e414807,
0x1076595d292673224dc989171a0a1460bb0d819ad68e920e0f81c8295b84cd681305944b96212bbbe599000a1000e1c9c8e20807300410400a72c279c90f271c3c1c50ee40c381010de3fc220fd0dd07081b5410d6b4749cf,
0x1152018668aa1962a4003281a4340670bb00a40cb19012c43fcb08fd2c041c1f000394720e31c42080ec35040208014e606a20612c8084a1fe1187e845876465b388c6c2229ad88806c0081a8e155632d4f8ca532319498c2,
0x1af60249b0072723889781d26a0809881e26607c9d927000e1d94a61154034cc84e32e1c8ca8cc7d415402004006150c983f6461ad2d00300e064cd814af60249b0072723889781d26a0809881e26607c9d927000e1c65808,
0x1330035f505532e52802004012210ca9493265219706d6461b0038193360500057a4ce96c678020e4034cc84e32e1c9f50550080100185432a25cc9947646108660061962a4048171a20ac6782a4b400c038191a604ccd814,
0x115e3405d8cf0e400c2b3291549b00aa6601c98005398030e480938c01e1980019b02834c0986d0835ec04a5a0064d8039391c41a48d9350404cc0f93103c4bc0ead0260b28972c42561ac8e13b24eafc9480070e7f82704e,
0x126c1b05780725e3109a8c1266301c901271803c9c8662621549d9275944b96212b400286ef9660004d8360670e4000338180d2185cc8c87142fc3591c5a04c16192a0004c43605529c660068091fe65ca699529864ca5b34,
0x1252b3c97ac7258001c33284c21a43300400a3f0048356642b5918a600e0d00026a4b43440105500e4d4639331864bc5e3970c6e3c1d38923c1a0000670e44e4331310aa4ec93acf25eb1c962c112c1ac8e20014377cb3000,
0x15924b4003864ce9843487200c32c560cd160cb47d33720033c150d105600194a6e4c83480286c0080147c00906aca855b230d83385d8d10aa00c2b00706896c080d30275ec04a63022e3c1d26b044e5c3193615e1b400abf,
0x10520014a2932020e81a09732803466006326338cc87532e1d0658437ec3edf808365c15c0100400a1b0048171a20ac6782a650198038344b604069813336052bd8094ca131c888f4de135cd89426c2bc3680157e4a569931,
0x105ad600db55088a3418c4f06ea440b4530700e414a00142b0c952bf2520014f8ff0d20d0041cb13e7244f1c713a7144e10200a4041a1cf0cf6b47490707c0014a2933984107f0fc0741980103704e0d42cb5c08ed6c0e039,
0x10ec65c669950e633c58bfb10afcc7cbef104cec808040083442a80703234c0999b028002bd2724d49892f25a198020010a600800c7e8051ec0241ab3515cc985432308400136a5e4b4334030970040d44583704c0ec1b367,
0x10021b05793b24eafc9480026c0ac368ce176cbc4232902e020530d10aa00c540cd12e01c0c8d3026002bd2724da9a933a624c29792d02a00c32c218d105633c1532e0aeca02b0004ce984690cc0062a01f99201a32803199,
0x108ad9c46361114d6c440360040d47083b0d441c1f0390520014f298524a34e51c838c710820140295ec0380033604c09d7b00e000698190335ec0380000e02404936056002bd80700e4e4711350404cc0f93103c4bc0eb86,
0x18c23ca2d8ee8aa1fd368c94ce3153082e73224dc989171a0a1460520d806a270513fc138e584f3921e4e387838a1ddc3010838346ef9665884ad6512e5a04c09b02b400286d68e900096ce681d00a40c259010943fc230fd,
0x1256000e68670760782d35a16aa4805a600151500638c01e1980006906f13818a8c06c0e8203551641b400b8700696c0ea001424d815ac42561ac8e2bf2536b47480039a4140a106074101aa0b32080514f8f35323bd49880,
0x1028afc94a001421ac8e136056000e683b040014818702021bc7f8441fa1b88383e000d548201f0d471c6d9c51ac72c3d9c90f50b86ec281b30886a26c02a99807260014e600c392024e30079050284d815ad0260b28972c4,
0x14cc7341a84000a3fc168fd09240c38901038d9845b60112d682ca9e066a60122920171801ec5a0791500610707c80050ad0260b28972c42560008206706a0781bc4e0621a00028c06c19c0f06d002e1c01a5b03ad540f905,
0x171a029308724cc100340000ce0783680170e00d2d81d20a051000a15884ac9b02b0d64715f9290007341a84404916848299218e4c074291b01a00006703c4140a06d002e1c01a5b03a80050aca25c4d815abf2521ac8e000,
0x116e404238ff0363f41636521ed7413b5904cd5c2c29d064a5411a9102ca3c29c5f12515c474530711442f9050280d8010350880ec1010707c80050acf25eb1c962c3254b044b039052000e686908002d498878a8236118d3,
0x1002e1c01a5b03a80050ad72644d815abf2521ac8e039052001399cd0aa059481088a6182100d27140841b00206a1101d8200cc000348400da005c38034b6075000a15864a89b02b57e4a43591c0720a40025f39a05002903,
0x1000734350325381762f862858369cb02206c0081a844076080330000d21003680170e00d2d81d4002856792f26c0ad5f9290d64701c8290009ace685604aa902f4670c90d07039e0600d8010350880ec100660001a42006d,
0x152816e2b839848355c70114c40a9358564e61552f8144d80553300e4c0029cc018724049c600f0cc0003484006c0081a8440760803680170e00d2d81d4002856392c26c0aebd8075a04c16512e5884ac3591c0720a55f929,
0x1216e6c910cf148d785b4621023f002aa022c3fc32c301bc404239050900ec2e35d04ea5411c57072e38088d30324d815807012b2496a00142b4c98d7b00e7343510707d6b474ac725800131a6138e4086806706e0080a023,
0x1050e30171cd0d473c338d30335ec03a00142b10959360561ac8e5df2ccb1c962ca25c00133a634c23f41b8200cc3fc4c0fd29e734355ad1d20014a29338a4101d01d0d899426004008e449000902f1607626f09aca05da96,
0x10d6472ef96600099d31a6106e050041cb1ae71c0a0031510a086903168344528cd146d8424b56058a601245a0787243e4250b67140e83b0b84142435d04ea5411c57072e3808a92017150060660001a43938709c7fc0d06d,
0x120a1221285b6ba09d4a8238ae0e5c70114b60414900b8a803136015730060330000d21c9c384e3fe068368287180b8cd813af601c0380926c0ac698195ae4c96792f4002856192a39a1a8e7867b5a3a56392c5a04c16212b,
0x17de208c983f008011398304d6088650060062a1cf86472e188668978cc0962f0324be0855205e538175c58608681421607d01205e29016394021940bb520098e38651a21a4678686b006c7f0661fa080e281d3921f01d85c,
0x1222a702ea9004c96c0838709c7fc0d06d076e3c17b580370b03ec2e1b90d02857b00e4d815acf25eb0c952d0260b28972c4256b5c9906b23880050ddf2ccb1c960004c472c7f83703a034cb8d03321d8ca873806409fd885,
0x11be1b41db8f05eda05c2d32628005086b2380e414ac72584d8158004c472c820ff0740601526b04497c10a6c02a998072600149cc183970c4e2c30398030e480938c01ee7c32066001198128690691781945202ca902f29e,
0x1020e1c271ff034ca05d8cf0d034434c230f50bc3f19b0275ec0380701234c0c936056b40982c4256b4c98ac925ab0c952001421ac8e1cd0d577cb30003924107f86c06a07491c621021a0002a022a19c0f0340040dc0ec30,
0x126c0ac002622083fc1d00d01a654679990ea65c3a3fc1fcfc04199307e008020ca00c0240b8050d83344ba6c02a9800526f09a9942625f042e6090b8c11ae6c4a39111ee2c30c6106715405868000a7c8829310e19c0f25b,
0x14002856392c26c0ac002622083fc098000ce0f4348388c20ce2901653e4494802606c0081a81d85e1f8e4008396060e38650da0edc782f6b006db382d38a2603591c5a04c16192a4002841c82939a1a8e7867b5a3a56392c,
0x16ae41d4988051c39e2a87f8a03993082e4b82f4ff04171a0a1c411f20a2808383e4002849b02b5884ad6089639a1a8000fe0da0ec068000ce494348348da3d14f1135564681d00d6e42e9b382d0da0edc782f0d64716e133,
0x10943f422b67228d848735b0b4a7819a98048a4805c6007b1681e4540181980006d01a1a41bc4e062a301b35503e4145010707c80050ad0260b28972c42561ac8e2bf252734350001fc0ec0a8052061c48081c1fa0b1ad10a,
0x106a05c041cb13e7244f1c713a7144e1cd0d473c33dad1d20008183a01a0081a85906e035ad81c0720a4002932020e80b07b3940221110939226ce389a38a265ad81c39a1a8e7867b5a3a4002932020e81b80d00a40c25901,
0x11347144cb6c1724d815abf2521ac8e2d726480050839052b10959cd0d473c33dad1d2001aa10107406028a5a0067f820b860021b00006912b19812c4f0a4a908ba8d10c4d815abf2521ac8e2d72648005080086adb5aa066,
0x1254b044b0006c0d5d9725a1981a41d00802e2a4048a270c0049b02b57e4a4000cb0da05828a5a0067f820b860021b00006912b13c2946604aa34822a42300d80103502e19c064340a107427c550167280429302c7244d9c7,
0x1bbe59abd80739a1a88383e0004107f01b12116c1239301ca6444a670ae0d00100214c0dc2c2730609ac1126302297c10a8f0a6e7c923970c6e3c1d38b0c31442faca25c800509360560e414d7b00eb5c992cf25eb1c962c3,
0x1724049c600f0cc000348170120d52d81070e138ff81a0da0599784364829d9186b194018688a519e290668a36c2125ab02c1f8014808186aa07c8180d0760549b02b582259000a100e024698190720a56512e5884ac3591c,
0x102a1a0e686a20a016bd8071fc020000cf0201187f008000d680681b20a014000fe010020e5953392548e395138a540e686a39e19ed68e9000414028be7124752e0f58a014c0200451c160018a806c0093300e4c00281a81e,
0x10720a5310076b40349b02b400284828055944b96212b00019c0983a58e4b1c70130001a40881126c0ad31007000e38098bb1a60646881519e0400032801004c828051fc0200026200e1a4e686a20a016bd8071fc020000d1,
0x170c0000026100600c9b02b70c0000025a0040583600200032c028a226c0ac360020000240080157e4a436002000e18000000d20443591c0ce04c0006c0040081b8140761693300e52402d3000a06a079c90128a8031c600f,
0x10a89680132300600800000000010038090120040280500000800042198000003230063dd940084c200c0000500a018698191a205467810196014000cc0002a994008]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 4 3 fn rows (by decide) unsat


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


def f0 (x : Fin 6 → Bool) : Bool := (16918030148870662848 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3939035840 : ℕ).testBit (tableIndex x)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨4, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨4, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    4 (by rw [f2_eq]; exact sub_lower)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (6 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f1_eq]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 10]] 11

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 6 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_70622__k6

theorem PEqualNP.Outside.V_meta_70622__k6 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030148870662848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030148870662848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_70622__k6.upper, PEqualNP.Outside.V_meta_70622__k6.lower⟩
