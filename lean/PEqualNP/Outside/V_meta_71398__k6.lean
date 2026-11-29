import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71398__k6
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (61088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw : List Nat := [
0x100000057000066000568ac00000000085000000000000000005580000000055084000000418820a0204000001002a4000000000003f87e000000000a8000000000000000980007d0f829c1287b0160680280a00c01001003,
0x10ae21c1a834000000000000ac000000000000000000010c2e400000000000000b80000000000016e2d85a8550000005a0540a6148288001662c8588000000000000000000000000000000000b015e0000000000000000000,
0x1000000000000000000000000000000000000000000bc0b40000000000000000000000000000000000005d800036000000001140d82c800000000000890000000000000000000000110000000000000002c0ba00000000000,
0x1000000600000000302f8000bc000000000000e0000000ba000000000000001b80000000000000000000000bf0000000005c000000000000400000000000016c0000017c0601381f03c0740e00017a0000000000000000000,
0x10000000000000018c0000000000000000000000000000000000000000000000000012000000000c4000618000000a4000610000000000000022c0006000000000000184000000c1000000000000000000002800000000000,
0x100000000000000000658ca0000006480000000000000000000000000000003208c0000000000000000000000000000000c818e3180000018a000620390000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000006b00000000000000000354000d41a634868800000000000000000000000000000000000000000000d019e000000000000000000000000067000000000000cd000000000cc00000000000,
0x10000000000000000000000000000000df11c0006f0001ba000000dc00036c0000000000000000000000000000000000000000000000000000000000000000006d0d911a0006c00000035c000000000000000000000000000,
0x11d000000000074000000000000000000000039c00000000000000e60000001500000000000000000394000130000000000000000000000000000720e31c438400000000000000000000000000000000000000000000000e0,
0x10000000000000000007000000000000001dc00000014000000000ed0000000008f000000000ec000000000000003ac00000000000000000000ec00000000000000000000000000d000000750001d20000002b00000000000,
0x10003c00000000000000000000000160000000000001601e3bc000000000001f0000000f40000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000,
0x1000000000001ee3d8000000000007a893000000000f400000000000000000000000000000000012419c000000000fc00000000000000001e6198000f20000000009100000000000000000000900ca3c40000000000000000,
0x11fc0007e8000003f07d800000000000001f40000000000000000000000000000000000000000000000000000000000000000000004a894000000000000000000000000000000000000000000f90000000000005a3e000000,
0x10000000000020a00000000000000000000001040000000010000000208000818002040b8000000000008086b00000000000000000000000d4000000000000000000000040000000000000348000003fc3400000000000021,
0x100000000000000000000000000000000000000000000000000000000000000006c2160000000000000000000000000000000000000000000000000097032428000002120008400020e088000000000000009600000000106,
0x1000444000001340000000002204000000000000388440e000000000000000000992201bc000000000000000013010c00000000000000000001b81806d0000000000821e0001790e0840000010d0000000010c00000000000,
0x1000000000000000004e8000e6000000000000000000000000000000000000000720000000001502445c000001380000000002e0c4000000000004d84622c00000115000000000000000008a1130000000000000044822800,
0x100000000126000000001250000000000024848c00000244000908000004808f8000000000011e0000008e91c0000008d89f2344648c09e000000000000000002404700000000000000000000000000000000000000000000,
0x1094280008000004d8191352684cc000002644c49812f0000009702300e1240000025a4b00012b000000000000000000000000000000000254000000000000000000000000000129000000000000004a00000000000093800,
0x1000000000000000001214929051ca314528800000000000000a1942282000a013f0004f8000000000000000000013c3c0770ec1d42704d09812c9e93c2764e89c8000000000000000028c9c000000000000001442843a137,
0x100000000000000000000000000000000000000000000000000000a500000000000000000000000000000000000000000000000000000002a4544000000005400014f1481e40000029c534a614b0000000000000052800000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa95414c000000000000000000000000000000000000000000000000000000054c3d000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P : List Nat := [
0x11fa0015f91926977caa80040646099ddf2aa0009d91726577caa8000d643895ddf2aa0025f0fd2312e88ba5a01d2f48c806258a307ecbf13d5e81883825aaf8875ac26a1a898cb32352d48e4b723f2e490cc1246002ef955,
0x15ae48c944be1fa0016912224f2f87e8005a0484934be1fa0016792024b2f87e80059847c924be1fa0016591e2452f87e800590474904be1fa0016391c23d2f87e80058a46c8ecbe1fa0016191a2372f87e8005822784f4be,
0x121cb208eac323577caa800b5a7e47200770e06c3600325c010338140d21b49a9402664f89893d8c63b6280e42721249b800af40c55f9190d64389d9175a44896089ebbe554005ad3ee3f4954be1fa0016e1242532f87e800,
0x18c23b22b0e72721249b800af40c4fb8fd3f23909d91757e4643590e5a04856391cbbe554005ad3f6394021310384bc3c38600e1b0018670201a44b9352824cc9fc591d1148729390924dc0057a0627dc7e93b22eafc8c86b,
0x125e1e1c30070d800c3489a0ce0422f0eb8b23a4fe07a3f6394fc8e43ee3f4ff89f26e00100936272126bd03127645d5f9190d643967920590475019180016b473804266074988a325e1e1c30070d800c338160d21c09a942,
0x106a380051cb1c6724711c71c2714701cf0f00021d1cc0f41e8ff9483fa51cfd9463f2514fb94427052501918bbe556d68e700080051930b5a39c001cf0f04bed68e700041c2492eb5a39c000390620109a81e266538988a3,
0x172a451c89105182f436023b5a39c838490720c56e1245a04856611f590476ef95540028c00387272340271cc014410049cb1a6724691c71a2714681030a6404290ff0a23f42841c1f6d507d5ad1ce73c3c1070920014683a,
0x11fa52883849000728e41c63884101d8bc2180e8273721796b4738005569e4e69050f4138820093981e8818891fe21c808861fa0ce1d90b6ce41db19046be4081b00106a381558c453e3094d8c152e2fc1d95174a275cc916,
0x11fa19c1d0bc0123f40d10106a40c2b0ff068da00c366042d78168340020ec5e1050f40dc7e1cb11871c6b9c91ba7146e41c1a90986cc301bc41c2483906200155aa153ea5d462794de9952d9cd17a0248194d2025307f94b,
0x1056e24360040051401480907c00c1ea8e0cecb04032404ac8c1203600232802835030344528cf0f233452369034d582a00709034c0357b00099005b9001ea8006c62028b044f2001460e418ad2244b208e8004b67309b904,
0x1010200010050cc02478b2e106cac540cc00a00c328cf10232c4000065899932a621a43400308c0147246d1cb1190b8844262060d80083505a71c9c9c5270d9c2c35f06873c3c0390636b47380053ea5ce60ff0742fc0fa5c,
0x11460e41893b22eafc8cac823ab4090ad2244b709200070e410808670742a00c99918e65c6319518afa87700400400c1e9930e6c8c1225a04c01c2419b0455ec001360084e46812f0364d40f1310384cc0e93b22e001c38cb,
0x106ad802bb5c0aa01c240d300d5ec001cd17aaa81e46c08e9e01c3a408ca8006c620289b80439a022a7809c6002ca580645802099005b9001ea340944f082968131360084e46812f0364d40f1310384cc0eac7238b2c8f200,
0x120e1249d91740028d5f919590475681215a44896e124000e1c820670743040100512000c1eb2a0fec8c3d8ce00a32c4000907c33427b2c11898c1ba6704ee3c37b930891581545a074a50352980800d800835042344aa367,
0x138e12ce284a204024808a81fe2fc7e8bc39a2f55503c8d811d3c0387481195000d8c4051370087340454f0138c00594b00c8b00413200b72003d4681289e1052d02626c0109c8d025e06c9a81e2620709981d39e1e2d68e7,
0x103c4cc0e9310384bc0d9cf0f16b473a00146b70922d2244b4090ac823aafc8c86b21c4ec8b80070e7f85e00920614c808521fe1447e8506a80801d0c151a04a2784120e125000a357e4640038720819c5400a396134e484c,
0x11ce0009c1050ce104051cb0ee7243b1c70ea7143a1041507345eaaa0789e01c2a001a9b80429e026a5806264016a340946c08ee9023462028e6808c6002d1600839001f13c208660061b4a7a5a04c4d8021391a01a486935,
0x157e4643590eb5a39ce7878bbe5540038620a0e01c2790f44d8022aa0784bc309330c04d42f1310bb1b023ba408ce6808b98060e40079cc01472c3b9c90ec71c3a9c50e84ec8ba00146b70922d2244b4090ac823a73c3c5ad,
0x1092001aa90407805d2d0b326c011aa02026a17c9985c26216c9785a51a049cb84571e10dc58427120be2782e0d000c33841074138e600a3961dce487638e1d4e287427208c3680727645d000a359e4816391c5864696089e,
0x1000cb1352664ca9892d0d208e0080182c00a0ad9b8326480946500519e1040483e1a22086684f000cb537a6d4ca9892e0d200c118010031ea01448335156ca83f8004da9886780800c104049030a6404290ff0a23f428107,
0x123cb1c8e2c113c00137a5a39a4dc3483508c1199604700e0380026f4da9a9332654c49712d0d20a004d4f9068c026e178db7320a1000a35a04840026c39a4dc3483509c00802892012055990846461f06808c0061940380e,
0x1244800518390624ec8bacf240b1c8e2c3234b044f2bf23377caa80070c3f434847018a5c80c5813309c6c3910169942826c09c9740fb8905e98c1bb8f08699c13b932229ac4539708a34c0357b00080051ac823ab3c902cb,
0x108c9b80439a0e318c068d300c01c072a10309740fd7b00096c0b8340024d8020370ce0ec101350be4cc2e1310b6a3c1492f0b4a340939708ae3c21b8b08514436b8905f13c171390461b403b550784141c3560a8da40d2d2,
0x1010018278051a22086684f19e2b59606566c0b00026f4ca348650030a00080182c00a0ac0481566e0c9920256460900380e0009bd2e25a196138010030580141580902acdc1932404ac8c120ca00a344528cf0f2334521cd,
0x10004dc820fd19419c040060a20a94a1008ae1be120d671c0dd310413981e6bd8004d80a1cc03006c0041a818540036310146d20681d83f52c0322c0106bc0cd000a358e4716411d0720c5691225a0484001372083f467867,
0x132622c6687e7e223d94864008008cd8224c20d9c686e8a80e54906906c0041a818540036310146d20681d83f52c0322c0106bc0cdad0b800614069806af6001370087340453200b72003d6411d5a44896291b40028c1c831,
0x1028e6808b98060e5089458020e40078660061a423b69034d7819b560a84e41186d00e4141c2c113c800518390624ec8bad2244b4090acc23eb208e86b21d77caaabf232001c30fd09e064cc8a232e4dc6800519e13cca863,
0x11a4068028d1158334550cf102cd47bb311e6cb41f0080a232c2725d03ee2436450052a38338d300c01c070360029b80426c0509a0602640175ec0025b02e0d40c03b07e4d8022a001a4bc309330c0a58061350bc4c42ec62,
0x13980281b0013961341a82d0761a0e484c38e12ce284a6be159ab8b639e1e01c831b5a39c0029751c974818330020d4168370d20ec3435f068d6842b571680e41880052ea49470ff0480146887c19e1ec668a619609000323,
0x1010a7809a96018e6808c6002d160081050703f42780701c66c113280facdc191930e60240ab2303434c0325b02f5ec002d7246b2c8f2001460e418907092b148dac113cb48912d0242b208e80070c4dc6586707c3560f8fe,
0x1128fdc48a730c499c13b9f0e4e4c224660771681d2a40d6a60200360020d41083b0d0db02cb6706ad802bb5716a400049030663fc122930731543719719ae301b28f052ff87c2600c914436004004e200f8030589702726e,
0x16b02dccd822af6001478298a21b5488e68a625d498398aa2616812140028d6411d0720c56291b5864696089e000650c91371fe1a41d0030300041a81806e1a9b48ba6b81541c831000a854a1010740b00c99919e65464c03,
0x1af60012d8170720c4e7878b5a39c8384940028d6912259e4816391c58a46d6089e57e4643590e000e189b8cb048331fe0f632c06536028332321cc09b7e83ca308134c802d4f8217202641a0018b20301b8ff52e091b3858,
0x132a18d5000d7e23c231071004009cd80800a0ad3784e0760814e88e52a0a9308364ba07d468128be26a2b87071a43dc482f89e0b8340030ce0f8c98736501f5920250da01daa83c20a0e07e84f00e0380481564606869806,
0x1018a5c1686b21cb208ea00146001af25a39a4dc3603504a035508968c41c61888d736021378465a4489000a3000968e69370d20d40f8968622341a0013980281b895396134e484c38e12ce284a6c8220810091fe0608082c,
0x106c0041a825398028e584d392130e384b38a129b60bb6c8221af85600e038cd8220120559181a1a601abd80059e4816b9235a44896411d0d6439000a30720c4e7878b5a39c0025a26e40c6506c0740a40f86800619c08459,
0x10004dc7f8ca0d80dc04006056064ca8a13262806600532e338678ae33232c688848062519d8937f63d199892008008018504d6229398624dc0213200b72e455cf872734045c800f0cc00c3489c8bc23a3303b5382555206b,
0x119a1f9fb89165e199f888f65219002002006141338274c20d9370084c802dc984471a1b9cd01172003c330030d22622d03a8a80e54c0405241a46980633608abd8006b4215b00b95964796291b5a44896411d0d6439000a3,
0x10020dc15b670b0d7c1a0fe01240c1486d00e4141c0fd09e01c0700902ac8c0d0d300d5ec0025b02e32c122c32341ac872d02428005183906241c24abf232001c31372000e80c8a23300646800532e328678a932a18cc988b,
0x105d1380928c0400e80c86d00ed541e1050703f42790709280051ad0242b308f86b21cafc8c80070c4dc800181de0100125f17c00c0c38b08465450993140c98538680063300286702c344a98cf2a5184099cd04aa7c10834,
0x18c0059cc0308b0041c800f1a601abd8006bc219b00576ce0d5b60595ae48d6591e40028d6391c0720c5691225a04856411d0004dc808ca0ce0200300901240c448ff10ed9c84b6320aa7809a9a1d51800b45c22619801869,
0x170c4dc040051a22bc6688367624d978664e61893382719e105cf872726111318378cc0ee2d03a71e1bd5206b5301022b02a0080081b0015280b00185006a0841d83f5400353700853c04d3602852c0313200b8c4051cd011,
0x1040a941da95054a340946713915c3844f05c1a00186701271c9d9c5274db02cb5c0aa4000c0cb0480240ab2303434c0300701d5ec0025b02e1b403b550784141c1cf0f00e418dad1ce80051ad7246b1c8e2bf2321ac87000,
0x140028d5f919000e180080426a17c9985c26216c9785a72e115c7843716109c482f27208c3680726e0209d91759e4816391c5864696089e40028eef95557e464003860d20006f9ca0150d4851cd03e0d0009c92780dc3503b,
0x10004e40481e70c00400135010075c30010004cc0381c70c0040013100606dc30010004bc0000425e1849986026a1789885d734045cc03072003c330030d20009b80827208c3680727645d691225a04856411d0d643aef955,
0x1012122bd80000001c041500d80109b00b000024039433fc02aef95526c02c0006c008099c300126c02c0025a00627cff00a0015ec0000427645c988032720249a80825e000998070004d8058bc70c004001fe014341c3001,
0x1000334008f94f201802001000d040000200e02004807006000000040020f52d0036460040000300030c9b00b74a0000027900c06869809000c8c0088070c0040480700032c0209d5b849036004000e9400006af6000000d3,
0x100a34c048cf00432c020d1006334008000002c9a0800000344018b1682000000cf0042c1a0800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (61088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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


def f0 (x : Fin 6 → Bool) : Bool := (16918030148870646272 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4008636064 : ℕ).testBit (tableIndex x)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨1, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨3, by omega⟩ false x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    4 (by rw [f2_eq]; exact sub_lower)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f1_eq]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 10]] 11

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 6 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_71398__k6

theorem PEqualNP.Outside.V_meta_71398__k6 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030148870646272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030148870646272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_71398__k6.upper, PEqualNP.Outside.V_meta_71398__k6.lower⟩
