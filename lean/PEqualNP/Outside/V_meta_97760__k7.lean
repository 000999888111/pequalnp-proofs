import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97760__k7
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
-- The gate-elimination block (stepGate to size_ge_add_one_of_restrict) is by flixen5, from step L-meta-70709 (pull request 74583 of this repository), reused under the repository licence, Apache 2.0.

def fn (x : Fin 4 → Bool) : Bool := (64648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [1,3,5,6,9,10,12]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

set_option maxRecDepth 1000000 in
def c_Kw_0 : List Nat := [
0x8000000000003005e0b8000000000b4160000560000000005400000000000000000000520a013800000000000260000940002400008c110210400000f81e03a0700d81a000000000190300000b81602a0500000000000009800000000090110000000800f01c000000000000340000001802c0500901001c0300500800c01001,
0x80000000000000000000000000000000004f000000000000000000000009c00000000000000000000000002680009812c00000094000000490001202380000000023000000000228000880000000000000021842082000000400000000000007e0000003e0000000003d0000f01d83a0720001c0000000dc1b0350680cc19031,
0x800000000000740e61c8000710001c0000000de1b8000000001b4000000001b0358000d41a434067000000330650c80000000000018c000000c4000308600000000005f0bc174000000000000005c000000000000b61682c800000000000580000002b800000000000000ac0002a800000150298520a21400000000000000000,
0x89913025c0009612a00000000000000000000002504989200000000091000000480000000000000011e000000000002380000000023446000000000000000000004580000022844800000000000000002200008710c2140000010800000083000208408001001fc3f07d0f80003d87a0001e43c0000ee0000007600000000075,
0x800194000000c919031c000000000000000018c3146200000030c0000018400000000182300000bf17c0005e8bc176000000ba0000005c8b816e0005b0b5168000000b31642c4000b015e2b8000000002b456000000000558aa0002a4540a7000000530a5000000000a414600000000144284000a013e2780000013a2704d89a,
0x8001ee3d87a8f4000000798f21e23c0778000003b8768ec1d6000000ea1d23a073800000398728001c80000000000000071800000000000e2000000000001c2000000001c037c000000000006f0dd0000006e0db1b43646c0d71ac354000001a8000000001a6348688000003400000000033c67000000000000cd19832c00000,
0x80000000000000000000910000000000012124047c8f11d00000000000000000000000000000011c00000000000000000000002364688c91822e4580011522844c000002244448800021e4380010d000000000000000000010c2164288490820e41882904206408809001fe3f800000000000000fd1f83ec7d0000000007c8f8,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928000000000000000000000000000000000000000000000000000000000248000000000000000000000000000000000000000000000000000000000091800000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
def c_P_0 : List Nat := [
0x8005a44bc70cbe24c0016892e1c12f8930005964b46f4be24c0016492c1b92f8930005884ac6ccbe24c0016092a1e177c928004064a477ddf24a0009d9281dd77c928000d649c725df24a0025f1261af2e86aa5c1092f46c0061caa384ccbf1b35e8788381d2b005edac1e41a876cb31ad2dc6d4b91b72d46fcc11ba002ef925,
0x8691904d48813321d168379f80107dc988671a47f43f1fb0fa4e47aa011ec4dc799ff1e95e87893b250b049506b24eb2c96ddf24a80c94ad6260002d6c66264309c60370d8008970050d22f09a90f2664349890c8a01889c8f526e3cebd0f15884ac359272764a16092abbe494005ad0cc7dc988e397c498002d626038a5f126,
0x9fc0107ec999f90f87dc3dc662647fc7a1371e68047b1391eb5e87893b250b049506b24eb44972c425680c94800b5a4d0029330644bc8e13123ae205f06c0041a4628671804d488c580d9154339391ea4dc79d7a1e27dc3d9f90f91989913b250b049506b24eb24962c425777c92800b5a7ec998052620c49791c7102f836002,
0x83926ab1095a0027177c92ac12540009c9c7274010819032024007f8fe1fa3f483936b5a4d00003a2087149c8083fe464fe9183f645cfc9163ee4549c11b4064a6ef925b5a4d0002002703b2d693400073c9b8ebb5a4d00010726c3aad69340000e49a80526a0cc9791c2624749991e7102f8360020d2330338c08c01d22a868,
0x9c527a0041b8b106a2561805d83e1441d92151c0d9c40be542121cd8d00d84681c9355a44bd00138bbe4956092a0004e4e593c0020dc5b83512b0d03041f0a00ec90a8e06ce205f2a5098e7c6a06c2340e49aad62608009c5df24ab04950002727249d80106e2781a8958441520f84f076485470367102f94983c71a3083611a,
0x83b242e7c6a39b1a0e346106c23441c9b03926b6b49a1cf26eb58982d225eb1095ddf24a8009c0002724fc020fd04c40c0e1010363fc0d36014ad584a28e06ce205f298084e4864905216730039c527a72c9e1c72747249d83b2421b08d10726c8009c5df24b6b49a1cf26eb2c96ac12540009c83527c4e482907b5a4d00003a,
0x85f8682e1520808cc349b682d39e4dc9c93f2764a16592d4004e16b1305a44bd6212b0007103392e06e3f54c94100a4dc9012f2384c48e93523e4cc8f13927e4ec940003fc7f0fd1f83ec1b4a00042020bc8182c1fe0807e81f6da2d9b48b06b62741b00106a4f88290b39801ce293d3964f0e493b38e4e95284c5421214983c,
0x9044e75e8030fd850020669440000144500910acb007b250163380180311e3440b0cd02801c420004b89bc690ca4c8cd8a180000623c0488800a20d9b8136500319200900e2100025c4c29bc6594200e7342ca670824d80293107ee4c631cb0b10a05445a0e64cc1c135072e305fb6104c7242e430164a803cc6219cda4151c7,
0x9931f2340018cd288024490cf02acd8a1a6507d0a453a99282e4461c580dca585135e0489c82500710834c7399b1d15ec798cb2849b82339a19a9801d13600a4c424b9e1a24d41c933070e305fac92588009c2c42564ec9413927eb58982d225e000e21040ce4b92e0371fa5144600400099c2d0031267309133b030cb808800,
0x8302660e1c60bf7122ea2806539e4ded693420e4d9001385824a89d9285884ac9c93f5ac4c00003a208a3c3383729001ce68523961460f098392408e39016ae06ce293d39e4ded69340000e947a5c06e404a380739a148e58513921420f09838e3fdab81a38a4f4e7937b5a4d00003a51e9701b8ff28c018cc8fc32e3ecca8fa,
0xb37026cbc0832401201c420004b89bd330cb2940107e82a2060708081b1fe069b40ae6ac2501a00106e521500798c4338330020d22f22806520e4d81c9354004e16912f0d649d6092a0001b01d10451e524291cc00f0784c1cb20c724829c7208d5c0e102008404a38ff28c3f4a29c527a9741a93600a4c424b9e1a24d41c92f,
0x8844ce1053283eaf63cd3904a4dc1192e83526c0149a8432620fc9983d25e0c1cd0cf73c34dcc8cb72631dc88c47122ee318795422b9b482a8ce201528b46da0b49c93f2764a16912f5ac4c16892e5964b56492c5824a9001380004107e8350d25302cc28288730910002083f539d7a4cc018040cd2960000188f01223402883,
0xc6710118c3ca9914aa945a2a115cd8413369054db41693927e4ec942cb25ab109586b24eb4897a00270000820fd06a5381a25d0c64d8029fe2804bc8e1f70c4e205f13323c4d48f93123a4e49f93b250b04950003f07f0fd06d8a0534031991f865c7d9951f464c7c8d0006334a580912433c0ab3628632ca519b1d034c73807,
0x8361fe19ca80020da534348c83fa1c0fd86c0ce300fc8668b41ce2c86d8aa1aa288645302a54b8a45262854789b0740041a94e6c2099af0246b407dab0190d649d6592d5884ad001380724d40010406c3f4a78714cc100ff12026c014978372624749a91f266479c90c971a308360020d2530fd87d0ce338fe8773f21da2d872,
0x80a19800c0289019604c03884000970692734dc338683372a60000189300a2319d81865c044660031a25440489219e0559b143196528038841a639c0025caf4991332734de548031991f865c7d9951f464c7c99b1d0002bd0081a2544008351680ec50aa4100a48354661a51506035a040db41703926a8009c2d6260b1095800,
0x8af5401e6310cf736119379524e4129cf0d38ce200698e700e211528b44ce1053283eaf63cd2e8350680049b0050762689a8432620fc9983d51e1949783073232dc98c7722312288bc7122edab81a6da0b9001385a44bd6b1300724d49c93f2764a16892e5964b56492c5824a80010406c3fc3495400000c4980910acec0c325,
0x835128a603928e0c916838c5029a998201fe2407f48a1fb2267e48913600a4bc1b9350664cc19131062e4864b8d184e205f06c0041a4aa0672a0d8013b570340e49aa0027177c9293927e4ec942cb25ab1095ac12541ac938002080d87f95500000c49805106cec0bb24012328018091223340a3372a6344920cf2467342f430,
0xd7b1e6b4897ac42568009c03926ab2c96ac9258b049500006c4049b8692b00041d8b906a271520805241aa330d28a8301ad8216d80bc1c9354004e16b1305884ac0003620219cab8010762a81a8945301c9470648b41c62814d3fc481ab81b6c00a0fc9123f644cfe9140724d500138bbe494000362024dd3386d2ac0041d8aa,
0x8020d2560339575964b4359270000d8809372b2018cc84d32e139f80877ee22c0100000a230ca8f83263dd9701119800c689510122486781566c50c6594a4dc1193003a73433dc60c18c61e62a86a5422b94989c0680041d89a4ce1053283e51e1952e83572631dc88c48a22f1c48bb6ae06dad8216d20ac038e61a639ccd8e8,
0x8020ce344348c773e125c903f0d649d6b1305964b40006c262570029350864c41f93307a4bc18399196e4c63b91188e245d8680041b4ad1372b219cab86b24eb04952c9258b2c96ad125c4ec9413927e0001b1012b60149783726a0cc998322620c5c68c27102f89c93f2764a16212b5824a8001360da568202672ace486486c,
0xad62600009b86906a735391610020ec59835138a803ca920d5188674541800e49aa00270b4897ac42560001b35a6d219cb00020ce334348bb736115c40300d649d6912f5824a80006c25e57c0106919619c5fb98086e341c86b24eb44972c4256000361352bc008348c40ce2fdc803d71a0e0359275924b16212b0001b09995d,
0x9524e4584e60073964181a001076269338414ca0f9478654ba0d5c98c7722312288bc7122ec34002af63cc9b00525e57c9a95e2665749895c6ae070e290338e410e49050ce581b402c6b6089001385a44bce7937b5a4d01c9355964b56492c5824a8359272724fc9d9280000d88186c2c4201528b58cc34e1a86173e12900138,
0xa6f08e9841d9362b4e7c6a39b1a0e34610362c641c9b200270b58982d225eb10958002081b4b200106a2501d8a051c1914986b8a05362a8693fc480fe9143f644cfc9124c20ec9b15a71a308361626b6089ab81c2040108095b1fe5547e94f20e4d96212bbbe495001380724d40010406c58c3caa115f18867c310bce6c2326f,
0xac9258b449713b2504e49facb25a1ac93ad225f6b49a0002083fd2e96700001446003104cb808b250143300180912432c098071cc34c73800af49bd3325d19c3419b9662920ec4da8e12c0d8b186d2c8000823572ca0108082f2060b07f8201fa07db68b66d22c1ad89d54a2055087a5261ae3387f8c61e22a8693fc4813984b,
0x8ac52e1b94f8758b230e308ca7200f9cc0444c82293608e008000048866680499600d6480246500300623c6681466e5986892419e48ce685300e398698e7af63cce28fe38e3fe0f89751e5241d8aa4dc119cd0cd4ce105c98c60cc008348c88b41cd4c0a66c009c1b16326c0149795f26a5789995d2625703696439e4dd00138,
0x92339a15e138a352e1ba2c8c37200f9321521965092e9674ce1053904a4dc1193003a726319cf0d1734335c60bf0cc008348c88b41cd4c0a66c009c1b16300e398698e7af63cc9b00525e57c9a95e2665749895c0da591001385924b16592d5ac4c16912f5884ac359272764a09c93f0004107f96800e7242b1cb0b709c51c2f,
0x8cd8a83003300283e25c348c58b41cce490251e5262c06e5302981d8a452c288e390138a401b00286bc095ad82106c58ebd8f326c0149795f26a5789995d2625703696439e4dd001385924b16592d5ac4c16912f5884ac35927b5a4d09d9282724fc001042025a40000511800c4480910acb808b2d01cc94050cc006344920cf,
0x80525e57c9a95e2665749895c39801ce59060762b4e290338e410e49050cc008348cc8c01d54f0ab6cc0a4810042025a47e8196ae5947f96806c58c369644004e16492c0d649d6892e20e4d8e7937b5a4d09d9282724fc001044ca5a8039cd0a672c2aa5c2a50884fa6507c99c20a720949b8232920d4e4461b9318ce7868b9a,
0xb9e1a2e6866a5d0a6198011cc00f07c4b86919872c8328f2931803a83b15aa78559c920a71c821c5206d9814902008404b48ff2d03f40cb572cb5ec7993600a4bcaf9352bc4ccae9312b81b4b20362c68009c2cb25ab58982d225e1ac939cf26eb44975ad26841c9b13927e4ec940002085ac3729614716461c260aee401f136,
0xa8f0ca9741ac51178e245d83a2e2410b5a00270b049500026e1a4b910b2085aed69343985c00003a2e201ce79373925b8e396d38a5b0e596f000730b810ab5a4d08216b00072cb7909b5a4d08216b000724b7108b5a4d08216b00071cb6907b5a4d08216b000714b607353029e2d8c6850169c90414cc5493296a4e412937046,
0x86d2ea000979792bc1b4ba80026a5e0ae86d2ea000999772b81b4ba8002625d8ad1372e800036975136d580f28e0c89701a45029ae205f06c00419cb98692e47f48a1fb2267e48903a2e2410b5a00270b049506b24f77c9280026e5d050b5a046a48352600751506038c17e0e8b89042d68009c2c42560009b8672e6269ab81d,
0x40293b2504c4bb1332ee4dcba13927e4d4bc12f2f2000bd15f]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (64648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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

def f0 (x : Fin 7 → Bool) : Bool := (340282366683245513310716802255969845248 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18445891922116476928 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (4236832768 : ℕ).testBit (tableIndex x)

theorem eq1 : (fun x : Fin 6 → Bool => f0 (insertBit ⟨2, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem eq2 : (fun x : Fin 5 → Bool => f1 (insertBit ⟨2, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem eq3 : (fun x : Fin 4 → Bool => f2 (insertBit ⟨4, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower2 : ∀ t : ℕ, HasCircuitSize 5 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq3]; exact sub_lower)
  exact h

theorem lower1 : ∀ t : ℕ, HasCircuitSize 6 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq2]; exact lower2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 7 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 6 => (32 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq1]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97760__k7

theorem PEqualNP.Outside.V_meta_97760__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683245513310716802255969845248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683245513310716802255969845248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97760__k7.upper, PEqualNP.Outside.V_meta_97760__k7.lower⟩
