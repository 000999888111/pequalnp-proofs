import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90511.Source
open Nat (eq_of_testBit_eq land shiftRight lor beq add ble pred rec testBit_or testBit_and testBit_xor eq_of_beq_eq_true ble_eq_true_of_le beq_refl find)
open Bool (and_eq_true or_eq_true not_eq_true' eq_false_iff cond_eq_ite not_eq_true not_eq_false)
open List (pairwise_cons length_map all_eq_true filter_cons filter_sublist mem_toFinset mem_map mem_filter Perm map_cons nodup_cons mem_cons mem_map_of_mem pairwise_map mem_singleton length_cons mem_of_mem_filter getD_eq_getElem?_getD getElem?_map getElem?_eq_getElem range mem_range any_eq_true mem_append map_nil not_mem_nil)
open Or (inl inr)
open Finset (insert_erase insert_comm subset_insert card_insert_le card_insert_of_notMem card_le_card filter_insert mem_insert insert_eq_of_mem card_pair coe_insert mem_coe mem_erase image_insert)

private def packed0 : Nat := 0x1000010800000020000000000000000084210840000000000000000000000000000800000000
private def packed1 : Nat := 0x21000200000000000000000800000001000000040000020000010000000000004000000000000
private def packed2 : Nat := 0x108000000000000000000000000000000000000000842000000080000000000000
private def packed3 : Nat := 0x21000200000108000000000800000001000000040000020000010842000000084000000000000
private def packed4 : Nat := 0x20004200000108400000000042108421000000000000000000000842000000080000000000001
private def packed5 : Nat := 0x21080200800008000000010800000021000000840000420000010002008001004000000008000
private def packed6 : Nat := 0x20084200040000401000000042108421000000002108420000000000000000000000040000001
private def packed7 : Nat := 0x84000040108001000000040000000000000002108420000000842000000080000040000000
private def packed8 : Nat := 0x4000042100000084000000008000000200000108000084000800100420000010000100000
private def packed9 : Nat := 0x210002108000000000002000000080000000000001084210842000000080000002000000
private def packed10 : Nat := 0x4010002108000004200000008400000010000008000004200840000421000000000100400
private def packed11 : Nat := 0x10000108000000000000000000080000000000000000000842000000080000000000000
private def packed12 : Nat := 0x1000210802000020000000002000000084210840000001084210000000000000000802000000
private def packed13 : Nat := 0x1000010800108020000000000000000084210840000000000000842000000080000800000000
private def packed14 : Nat := 0x21000200042000000080000800000001000200040100020080010000100400004010000000000
private def packed15 : Nat := 0x80000840008000000010000100020004000802000401000000002108001000200000008000
private def packed16 : Nat := 0x4000002108000004000000008000000000000008000004000842000420080000000100000
private def packed17 : Nat := 0x1000000000000000000000000000000000000040000000000000000000000000000000000000
private def packed18 : Nat := 0x1004000002108000004000000008000000000040008000004000842000420080000000100000
private def packed19 : Nat := 0x80000800108000000010000000020000000800000400000000842008001080000000008000
private def packed20 : Nat := 0x200000000000000000000000000000000000000000000010000000000000000000000000
private def packed21 : Nat := 0x80200800108000000010000000020000000800000400000010842008001080000000008000
private def packed22 : Nat := 0x1000010840000020000000000100000084210842000001000000000108000000200800000000
private def packed23 : Nat := 0x4000000000000000000000000000000000000000000000000000000000
private def packed24 : Nat := 0x1000010840000020004000000100000084210842000001000000000108000000200800000000
private def packed25 : Nat := 0x20000000000000000000000000000000000000000000000
private def packed26 : Nat := 0x210042000000080000002000000080200000100001084210000100400000010002000000
private def packed27 : Nat := 0x210042000000080000002000020080200000100001084210000100400000010002000000
private def packed28 : Nat := 0x4210040100001000000002100000004200000108000084000002000401000200800000001
private def packed29 : Nat := 0x42000421000000000000400000010000000000000210842108400000010000000400
private def packed30 : Nat := 0x10800008021000200000008000000000000000421084000000108400000010000008000
private def packed31 : Nat := 0x10000108001000000002000020004000800100400080200000000421000200040000001
private def packed32 : Nat := 0x20000010002100021000000042000000084000002100000080000040008401004200000000001
private def packed33 : Nat := 0x42108020080000800000001080000002100000084000042000001000200800100400
private def packed34 : Nat := 0x14363004081b5802
private def packed35 : Nat := 0x2729d272956739d675b56939d696a529394e9394ab5a4e95a4e939d2759d293a4a738ce528ca52
private def packed36 : Nat := 0x2739d6739d6949d695b5a939d696ad2939d2b49ceb5ace95a5293a52759d6b3a4a7394e538ca52
private def packed37 : Nat := 0x2329ce349d2728ceb5ada9394e549ca51a56b59cab4ace759d29294a349d2b3946729ce538ca50
private def packed38 : Nat := 0x2338ce339ce7394eb3ada739ce549ca51a56b49ce739c6559d273a4e749d292a4a729c6538c650
private def packed39 : Nat := 0x25194e738ce529d274ad272956949d2939ceb494a759ce93a4a93952738ce73a4a3394e518ca32
private def packed40 : Nat := 0x2528ce539ce928d6b3b5a7394e96ace92a56d49ca739c655a527294a359d692946739c6538c652
private def packed41 : Nat := 0x2529ce5394e529d295a52939d2759ce729d29494ab39ce9594a93952739ce73a4a7194e518ca51
private def packed42 : Nat := 0x2529d6539d672956b5b5a9395676ad2929d6d59cab5ace749ce7294a559d6b3946739ce338ca52
private def packed43 : Nat := 0x27294e72952528d694b52539d2969ca939d2b394a949ca75a4a5394a759ce71a4a7394a518c252
private def packed44 : Nat := 0x2739d6739d6739d6b5b5a939d676ad2939d6d59ceb5ace949ce739ce759d6b39ca739ce338ca52
private def packed45 : Nat := 0x2739d6749d6949d6b5b5a939d696ad293a56d59ceb5ace95a5293a52759d6b3a4a739ce538ca52
private def packed46 : Nat := 0x2939ce729d67295695b5293a56969d294952b49ceb59ceb5a4e9394e559ce739ce7394e518ca52
private def packed47 : Nat := 0x2938c6729ce718d693b5273a4e969ce949d2b39ce738c695a4e738ce359ce529ce73946518c652
private def packed48 : Nat := 0x2b39ce739d6739d675b5293ad6769d2959ce939ceb59ced49ce739d6759ce73ad2738ce318ca52
private def packed49 : Nat := 0x2b49ce939d6739d695b5293ad6969d2959d2b49d2b59ced5a4e949d6759ce73ad27394e518ca52
private def packed50 : Nat := 0x251ace539ce5295275a5695952959ceb29ce539c6b3a56769d2b294a53aca95946718ce729ca51
private def packed51 : Nat := 0x2529d2549c65494e949d67395273a4e73a4e959ce73ace9495292a52519ceb3a4a319ce538ca31
private def packed52 : Nat := 0x252a5233a4e32952b5a5a9495255a4e929d695a4ab3ad2748ce7194a53a4eb4946719ce3394a51
private def packed53 : Nat := 0x271a4e339ce339d275a56949d2559ce939ce539c6b3a52948ce719d273a4a94a4a718ce3294a51
private def packed54 : Nat := 0x2729ca539ce3295295a52939d27594e739d2749cab39ce9594e92952539c673a4a7194e518ca51
private def packed55 : Nat := 0x273ad275ace74a52b5a5a959d295a4eb3ad695aceb3ad6969d6b3a5293aceb5a4a719ce739ca51
private def packed56 : Nat := 0x272a5251956518d675b56949d676a52b38ce9394ab5a52949ca728c635a52948ca738ce3294a52
private def packed57 : Nat := 0x27394e52a4e718d6b3b5a749ce76aceb39d6d4a4e739ca749ce528c635a56938ca739c63394652
private def packed58 : Nat := 0x292a52529d6529d675b5694a5656a52b494e939cab5a52b394a5294e75a52949ce738ce1294a52
private def packed59 : Nat := 0x294a5673a56739d6b5b5a94a5676ad2b49d6d5a52b5ad2b49ce739ce75a56b49ce739ce3394a52
private def packed60 : Nat := 0x272a52539d6739d675b56949d676a52b39ce939cab5a52949ce729d275a5294a4a738ce3294a52
private def packed61 : Nat := 0x2b3a52739d674a5675b5694ad676a52b59ce939ceb5a52d49ce73a5695a5294ad2738ce3294a52
private def packed62 : Nat := 0x29294a529ce7295673b5674a4e76a4eb49ce929ca7394a949ce5294e55a52739ce738c63294652
private def packed63 : Nat := 0x2949ce94aceb39d6b3b5a75a4eb6aced4ad6d4ad2739ce96ad6949ce75ad6949ce739c6739c652
private def packed64 : Nat := 0x2739ce73946539ce749ce73a52739ce749ca94952739ced494a949d6719ce73ad23194e518ca31
private def packed65 : Nat := 0x2949d6949ce959d294ad673a5694ad295a4ed59d675aced4a5294ad6739d6b3ad2339ce538ca32
private def packed66 : Nat := 0x272ace74a567295695b52959d6b69d2d3a52b4a4ab59d696aceb394a55ace7594a7394e719ca52
private def packed67 : Nat := 0x2739d6549d692956b5b5a939d696ad293a56d59ceb5ace95a529294a559d6b394a739ce538ca52
private def packed68 : Nat := 0x293a52b39ce94ad274ad274a56b4a52d59ce939ce75a56d4ad2b5a56b39d295ad2338ce729ca32
private def packed69 : Nat := 0x293ace94a56739d695b5295a56b69d2d4a52b4a4eb59d6b6aceb49ce75ace759ce7394e719ca52
private def packed70 : Nat := 0x2949d6749d6939d6b5b5a93a5696ad294a56d59d2b5aceb5a52939ce759d6b39ce739ce538ca52
private def packed71 : Nat := 0x295a5273a4e75a52b5a5a94ad275a4e949d695a56b3ad2d49ce73ad693a4eb4ad2719ce3394a51
private def packed72 : Nat := 0x2b39d2939d6749d675b5693ad696a52959ce939ceb5a4ed5a4e94a56759d293ad2738ce528ca52
private def packed73 : Nat := 0x2b49ceb3a4e73a5693b5275aceb69ced5a52b3a52739ce96ace959d2b5ace74ad273946719c652
private def packed74 : Nat := 0x2b4a4e739d673a5695b5294ad6769d2b59d2b49d2b59d2d49ce739d695a4e74ad27394e3194a52
private def packed75 : Nat := 0x2b59ce939ce949d6b3b5a73ace96ace95a56d49d6739ce95a5274ad2759d693ad2739c6538c652
private def packed76 : Nat := 0x25294a52a4a72a4e72a5295ace52a4eb49ce53a56929529494e939ce539ca92a52538ca5294650
private def packed77 : Nat := 0x25294e73a4a53a4a52a5295ace73a4ab49d272a56939d2949d27294a5294a93a527294a5294251
private def packed78 : Nat := 0x2529527294e52a4a52a4e959ce54a4eb29ce929d2729d2929569394e72a4a9294a549ca5194610
private def packed79 : Nat := 0x23294e7294e7495252a5255aca93952b495674a56749ca5294eb4a4e7294a94a4e7294a5284a52
private def packed80 : Nat := 0x25194e72a4e7294e929ce74a4a53a4e749ce9395692a4a94956739ce74a4a52a52549c25294650
private def packed81 : Nat := 0x212952929ce529ce52a5275ac6549ceb48ce93a5652a4e73952939ca7494a92a4a549ca528c650
private def packed82 : Nat := 0x23294652942318ce328ce528ce73a52518ce549ca5194e938c6739c65394a5194a338ce7194231

variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.sol {m T q u S} (h : Steps m T q u S) : Sol Z0 m T q S := by
  induction h with
  | done h => exact .done h
  | un ha _ ih => exact .un ha ih
  | bi ha hb _ ih => exact .bi ha hb (al0 _ _ _) ih

def NoShort (m T k t : ℕ) (S : Set ℕ) : Prop :=
  ∀ q u, u ≤ t → q < k → q + t ≤ k + u → ¬ Steps m T q u S

lemma NoShort.of_sol {m T k t : ℕ} {S : Set ℕ} (h : ∀ q < k, ¬ Sol Z0 m T q S) : NoShort m T k t S :=
  fun q _ _ hq _ hs => h q hq hs.sol

lemma NoShort.mono {m T k t : ℕ} {S S' : Set ℕ} (h : NoShort m T k t S') (hs : S ⊆ S') : NoShort m T k t S :=
  fun q u hu hq hqt st => h q u hu hq hqt (st.widen hs)
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Live.steps {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Steps m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ NoShort m T k t (C m S)
lemma Un.steps {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact inl rfl
    · exact inr (inl h')
  · exact inr (inr hx)
lemma Bi.steps {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact inl rfl
    · exact inr (inl h')
  · exact inr (inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hqt hs => hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hqt hs => hm (q + 1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k t le_rfl (by omega) (by omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := card_insert_le a U
    rw [card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := card_insert_le a (insert b U)
    have h2 := card_insert_le b U
    rw [card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := card_insert_le a U
      rw [card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht'
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (t2 + 1) (by omega) (by omega) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.steps.widen fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact inr (sub_C _ _ (by simp))
        · exact inl rfl
        · exact inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht']; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact inr (inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact inr (inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact inr (inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine inr (inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (t0 + 2) (by omega) (by omega) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (inr (sub_C _ _ (by simpa using hcS'))) (hb1.steps.widen fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact inl h
          · have := hsub1 h; simp at this; exact inr this
        rcases h3 with rfl | rfl | h3
        · exact inr (inr (sub_C _ _ (by simp)))
        · exact inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact inr (inl rfl)
          · exact inr (inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine inr (inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact inl h
  · exact inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [filter_insert, ite_eq_left hc]
      have := card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
    have ca := card_insert_le a (U.filter (Cst n))
    have cb := card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (inl hca) hs⟩
      rw [filter_insert, ite_eq_left hca, filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [filter_insert, ite_eq_left (op_cst2 d hca hcb), card_insert_of_notMem (by simp [hf])] at hq
        have := card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [filter_insert, ite_eq_right hca, filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [filter_insert, ite_eq_left ((Cst_neg hn).2 hc), card_insert_of_notMem (by simp [hf])] at hq
      rw [filter_insert, ite_eq_left hc]
      have := card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
    have ca := card_insert_le a (U.filter (Cst n))
    have cb := card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (inl hca) hs⟩
      rw [filter_insert, ite_eq_left hca, filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [filter_insert, ite_eq_left (op_cst2 d hca hcb), card_insert_of_notMem (by simp [hf])] at hq
        have := card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [filter_insert, ite_eq_right hca, filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hu, hq, hs⟩ := h.projectCount (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q u hu (by omega) (by omega) hs
  exact ⟨fun h0 => key 0 h0 (inl (by simp)), fun h1 => key m h1 (inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : NoShort m T (k + 1) t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [card_insert_of_notMem hf] at hs ⊢
  have h1 := card_insert_le a (insert b U)
  have h2 := card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : NoShort m T (k + 1) (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [card_insert_of_notMem hf] at hs ⊢
  have h1 := card_insert_le a U
  have ha : a ∉ U := fun h => by rw [insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : NoShort m T k 0 (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (inl rfl)
    rw [card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [insert_eq_of_mem hb, insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 0x1d5
def AA : Nat := 0xfffbfff7ffd7ffefffafffd6efffb7ffefffd5ddfffaeeddffddffd775fffb6dfffafffdfffb5fffb7ffedfffafffdfffbfff0000000000000000
def HX : Nat := 0x2200288a000492000500020004a0004800120005000200040000000000000000000
def HY : Nat := 0x10004000800280010005000291000480010002a2200051122000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  land (Nat.xor s (land (shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => lor (land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (beq (land (land f e) HY) 0))) (false) (beq (land (land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := add (land (sp d l w.s) o) AA
def flag2 (d : Bool) (l o : Nat) (w : W) : Nat :=
  Bool.rec (motive := fun _ => Nat) (flag false l o w)
    (Bool.rec (motive := fun _ => Nat) (flag false l o w) (flag true l o w)
      (beq (land (sp false l w.s) o) 0)) d
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (d : Bool) (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag2 d l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def fhit (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e _ ih => Bool.rec (motive := fun _ => List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (anyE (fhit f t))) m
def clq4 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (clq3 (fhit f t))) m
def clq5 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (clq4 (fhit f t))) m
def clq6 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (clq5 (fhit f t))) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (d : Bool) (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag2 d l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, shiftRight w.s NN, land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (beq w.s y)) (ih h) (beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (beq o.s w.s)) (ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (beq (land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (beq s m))) (false) (beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (add z (land a.c c.c)) (lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (beq da 0) (beq dc 0) (put m s x y v)))) (beq (land (Nat.sub (add z (land a.c c.c)) (lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (beq (lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (land u q') (land u' q) (lor s s') (land a.a c.a) (lor a.b c.b)) (true) (h a c (Nat.xor (land u s') u) (Nat.xor (land u' s) u') (land s s') (lor a.a c.a) (land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (beq c.s q))) xs) (beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (beq c.s q'))) xs) (beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (ble n e)))))))))) (false) (beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := match t with | 0 => false | _+1 => true
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (pred n) z v)
def frz (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun w _ ih => ⟨w.s, w.a, w.b, w.c, 3⟩ :: ih) v
def max0 (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih (Bool.rec (motive := fun _ => Nat) w.s ih (ble w.s ih)) (beq w.r 0)) v
def midO (thr : Nat) (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (mid f m g e n z v a c da dc s x y) false (ble s thr)
def nodeO (thr : Nat) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
    (mkX d l (wst d l v) v))
  (midO thr f m g e (pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | n+1 => h n
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (F 0)
            (Bool.rec (motive := fun _ => Bool) (F 0) false (flk d l (wst d l v) v clq6))
            (beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
          (Bool.rec (motive := fun _ => Bool) (F 0) false (flk d l (wst d l v) v clq5))
          (beq (Nat.succ (Nat.succ (Nat.succ n))) e))
        (Bool.rec (motive := fun _ => Bool) (F 0) false (flk d l (wst d l v) v clq4))
        (beq (Nat.succ (Nat.succ n)) e))
      (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk d l (wst d l v) v star)) false (bip d l (wst d l v) v []))
      (beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v' v') (Bool.rec (motive := fun _ => List W) (frz v) v (pos s)))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : land a b = a &&& b := rfl
lemma no (a b : ℕ) : lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (lor (land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, testBit_or, testBit_and, Bool.or_eq_false_iff] at h
    refine pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, testBit_and, testBit_xor, and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
lemma flag2_pol {r : List W} {S : Finset ℕ} {d : Bool} {l : ℕ} (hr : Rep r S) {w : W} (hw : w ∈ r) :
    ∃ u p, flag2 d l (wst d l r) w = u + AA ∧
      (∀ i, u.testBit i = true → l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = p) := by
  cases d
  · refine ⟨land (sp false l w.s) (wst false l r), true, rfl, fun i hi => ?_⟩
    obtain ⟨q1, q2⟩ := uq_of hr hw (d := false) hi
    refine ⟨q1, q2, ?_⟩
    simp only [nl, testBit_and, sp_bit, and_eq_true] at hi
    have hs := hi.1.2; revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  · change ∃ u p, (Bool.rec (motive := fun _ => ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
        (beq (land (sp false l w.s) (wst true l r)) 0) : ℕ) = u + AA ∧ _
    cases h0 : beq (land (sp false l w.s) (wst true l r)) 0
    · refine ⟨land (sp false l w.s) (wst true l r), true, rfl, fun i hi => ?_⟩
      have hi2 := hi
      simp only [nl, testBit_and, sp_bit, and_eq_true] at hi2
      obtain ⟨q1, q2⟩ := uq_of hr hw (d := true) (by
        simp only [nl, testBit_and, sp_bit, and_eq_true]
        exact ⟨⟨hi2.1.1, sepb_weak _ hi2.1.2⟩, hi2.2⟩)
      refine ⟨q1, q2, ?_⟩
      have hs := hi2.1.2; revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
    · refine ⟨land (sp true l w.s) (wst true l r), false, rfl, fun i hi => ?_⟩
      obtain ⟨q1, q2⟩ := uq_of hr hw (d := true) hi
      refine ⟨q1, q2, ?_⟩
      have hz : land (sp false l w.s) (wst true l r) = 0 := eq_of_beq_eq_true h0
      by_contra hwt
      have hwt' : w.s.testBit i = true := by cases h : w.s.testBit i <;> simp_all
      have hi2 := hi
      simp only [nl, testBit_and, sp_bit, and_eq_true] at hi2
      have hsp : (land (sp false l w.s) (wst true l r)).testBit i = true := by
        simp only [nl, testBit_and, sp_bit, and_eq_true]
        refine ⟨⟨hi2.1.1, ?_⟩, hi2.2⟩
        have hs := hi2.1.2; revert hs; simp only [sepb, cond_true, cond_false, hwt']; cases w.s.testBit (NN + i) <;> simp
      rw [hz] at hsp; simp at hsp
def segsX : List (ℕ × ℕ) := [(63,78), (78,93), (93,108), (108,110), (110,125), (125,128), (128,143), (143,146), (146,161), (161,163), (163,166), (166,181), (181,196), (196,198), (198,213), (213,216), (216,219), (219,222), (222,237), (237,239), (239,243), (243,247), (247,249), (249,261), (261,265)]
def segsY : List (ℕ × ℕ) := [(265,277), (277,281), (281,284), (284,288), (288,292), (292,294), (294,309), (309,313), (313,317), (317,319), (319,321), (321,336), (336,351), (351,354), (354,368), (368,372), (372,375), (375,377), (377,392), (392,394), (394,408), (408,423), (423,425), (425,439), (439,454), (454,468)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [testBit_or, Nat.testBit_two_pow, or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := all_eq_true.1 hL s hs
  simp only [segOk, and_eq_true, decide_eq_true_eq, not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, beq (land (land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : beq (land (land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : beq (land (land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply eq_of_testBit_eq; intro i
    rw [testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← testBit_and, ih]
    · rw [← testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, testBit_or, or_eq_true] at hf
  exact hf.elim (fun h1 => inl (h.ca j hj h1)) (fun h1 => inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (filter_sublist.map _))]
    apply card_le_card
    intro x hx
    simp only [mem_toFinset, mem_map, mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    beq (land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(beq w.s x || beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (beq w.s y)) (rm x y v h) (beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, filter_cons]
    cases beq w.s x <;> cases beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif ble w.s o.s then (bif beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (beq o.s w.s)) (ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, Perm.refl _, fun h => ?_⟩
      have : beq o.s w.s = false := eq_false_iff.2 fun h => hv w (by simp) (eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (Perm.cons w hp).trans (Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → beq x y = false := fun x y h => eq_false_iff.2 fun h' => h (eq_of_beq_eq_true h')
    simp only [mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [filter_cons, this]; simp
    · rw [filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(beq w.s x || beq w.s y)) =
    (v.filter (fun w => !beq w.s x)).filter (fun w => !beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases beq w.s x <;> cases beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(beq w.s x || beq w.s x)) = v.filter (fun w => !beq w.s x) := by
  congr 1; funext w; cases beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [map_cons, nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [map_cons, mem_cons, hvS]
  have haS := (hvS a.s).1 (mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [map_cons, nodup_cons, mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [map_cons, mem_cons] at hx
    rw [mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (inr (inr h1)) with e | e
      · exact inl e
      · exact inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [map_cons, nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [map_cons, mem_cons] at hx
    rw [mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (inr h1) with e | e
      · exact inl e
      · exact inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [map_cons, nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [map_cons, mem_cons] at hx
    rw [mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (inr h1) with e | e
      · exact inl e
      · exact inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(beq w.s a.s || beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(beq w.s c.s || beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(beq w.s a.s || beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !beq w.s a.s) := by
      rw [mem_filter]; refine ⟨hcr, ?_⟩
      rw [eq_false_iff.2 fun h => hac (eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !beq w.s a.s) := by
    rw [mem_filter]; refine ⟨hc, ?_⟩
    rw [eq_false_iff.2 fun h => hac (eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [testBit_or, or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [testBit_and, and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [testBit_and, and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [testBit_or, or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, mem_insert]
    constructor
    · rintro (h | h)
      · exact inl h
      · refine inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact inl h
      · rw [e1] at h; simp only [mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, mem_insert] at this; rw [h]; exact this
        · exact inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, shiftRight w.s NN, land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif ble n e then (bif ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases ble n e <;> cases ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : ble n e with
  | false =>
    have := h0 (fun h => by rw [ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : beq (Nat.mul da dc) 0 = true := by
        change beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then land (land (sp d l a.s) o) (shiftRight c.s NN)
  else Nat.xor (land (land (sp d l a.s) o) c.s) (land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : beq o.s 0 = false := eq_false_iff.2 fun h => h0 (eq_of_beq_eq_true h)
  have hb1 : beq o.s m = false := eq_false_iff.2 fun h => h1 (eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (beq da 0) (beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : beq (land (Nat.sub (add z (land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → ble (Nat.succ n) e = true := fun h => ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → ble (Nat.succ (Nat.succ n)) e = true := fun h => ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, testBit_and, sp_bit, and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨ua, pa, efa, hua⟩ := flag2_pol hr.rep ha
  obtain ⟨ub, pb, efb, hub⟩ := flag2_pol hr.rep hb
  rw [efa, efb] at h
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hAa : ∀ i, ua.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hua i hi).1).2
  have hAb : ∀ i, ub.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hub i hi).1).2
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok hAa hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok hAb hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok hAa hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok hAb hs2 y2
  obtain ⟨l1, u1, p1⟩ := hua i1 a3
  obtain ⟨l2, u2, p2⟩ := hub i2 b3
  obtain ⟨l3, u3, p3⟩ := hua j1 c3
  obtain ⟨l4, u4, p4⟩ := hub j2 d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {d : Bool} {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag2 d l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag2 d l o w) (flag2 d l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag2 d l o b) (flag2 d l o a) = true → col b.s ≠ col a.s) → bip d l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [pairwise_cons] at h4
    change join (bip d l o v) (flag2 d l o w) cs [flag2 d l o w] [] [] = false
    refine join_false (F := flag2 d l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, mem_cons, not_or]
      simp only [mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact inl h
    · exact inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := mem_map.1 he
            by_contra hc
            rw [not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (d : Bool) (l o : ℕ) (v : List W) : ∀ k, flk d l o v k = k (v.map (flag2 d l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk d l o v (fun r => k (flag2 d l o w :: r)) = _
    rw [ih]; rfl
lemma fhit_eq (F : W → ℕ) (f : ℕ) (t : List W) : fhit f (t.map F) = (t.filter (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)) : List ℕ) = _
    rw [filter_cons]
    cases hit f (F x) <;> simp [ih]
lemma anyE_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 0)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : anyE (v.map F) = false := by
  refine anyE_false ?_
  rw [pairwise_map]
  refine hp.imp_of_mem fun {a b} ha hb h => ?_
  cases hh : hit (F a) (F b)
  · rfl
  · exfalso; have := h hh; have := hc a ha; have := hc b hb; omega
lemma clq_step {g : List ℕ → Bool} {c : ℕ}
    (hg : ∀ {F : W → ℕ} {col : ℕ → ℕ} {v : List W}, (∀ w ∈ v, col w.s ≤ c) →
      v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s) → g (v.map F) = false)
    {F : W → ℕ} {col : ℕ → ℕ} : ∀ {v : List W}, (∀ w ∈ v, col w.s ≤ c + 1) →
    v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s) →
    List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (g (fhit f t))) (v.map F) = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w t ih =>
    intro hc hp
    rw [pairwise_cons] at hp
    change (Bool.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (g (fhit f t))) (t.map F))
      true (g (fhit (F w) (t.map F))) : Bool) = false
    rw [bR, fhit_eq]
    have hsub : g ((t.filter (fun q => hit (F w) (F q))).map F) = false := by
      let col' : ℕ → ℕ := fun x => if col x < col w.s then col x else col x - 1
      refine hg (col := col') ?_ ?_
      · intro u hu
        rw [mem_filter] at hu
        have h0 := hc w (by simp)
        have h1 := hc u (by simp [hu.1])
        have h2 := hp.1 u hu.1 hu.2
        dsimp only [col']; split_ifs <;> omega
      · refine (hp.2.sublist filter_sublist).imp_of_mem fun {a b} ha hb hab hh => ?_
        rw [mem_filter] at ha hb
        have h1 := hp.1 a ha.1 ha.2
        have h2 := hp.1 b hb.1 hb.2
        have h3 := hab hh
        dsimp only [col']; split_ifs <;> omega
    rw [hsub, Bool.cond_false]
    exact ih (fun u hu => hc u (by simp [hu])) hp.2
lemma clq3_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 1)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq3 (v.map F) = false :=
  clq_step (c := 0) (fun h1 h2 => anyE_col h1 h2) hc hp
lemma clq4_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 2)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq4 (v.map F) = false :=
  clq_step (c := 1) (fun h1 h2 => clq3_col h1 h2) hc hp
lemma clq5_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 3)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq5 (v.map F) = false :=
  clq_step (c := 2) (fun h1 h2 => clq4_col h1 h2) hc hp
lemma clq6_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 4)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq6 (v.map F) = false :=
  clq_step (c := 3) (fun h1 h2 => clq5_col h1 h2) hc hp
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk (pos' t) l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag2 (pos' t) l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact inr h
      · exact inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (inr rfl))
    rw [card_insert_of_notMem hf] at h1
    rw [eS, card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, insert_eq_of_mem hbU, insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [card_insert_of_notMem hf, card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (inl rfl)
    rw [card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif beq (v.length + 1) (k + 1 - t) then (bif bip (pos' t) l (wst (pos' t) l v) v [] then false else
        (bif flk (pos' t) l (wst (pos' t) l v) v star then F 0 else F 1)) else
      (bif beq (v.length + 2) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq4 then false else F 0) else
      (bif beq (v.length + 3) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq5 then false else F 0) else
      (bif beq (v.length + 4) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq6 then false else F 0) else F 0)))) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (F 0)
              (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq6))
              (beq (v.length + 4) (k + 1 - t)))
            (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq5))
            (beq (v.length + 3) (k + 1 - t)))
          (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq4))
          (beq (v.length + 2) (k + 1 - t)))
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk (pos' t) l (wst (pos' t) l v) v star)) false
          (bip (pos' t) l (wst (pos' t) l v) v [])) (beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR, bR, bR, bR, bR]
  have hchr : ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k' + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      v.Pairwise (fun a b => hit (flag2 (pos' t) l (wst (pos' t) l v) a) (flag2 (pos' t) l (wst (pos' t) l v) b) = true → f a.s ≠ f b.s) := by
    obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
      rcases Nat.eq_zero_or_pos t with h | h
      · exact inr h
      · exact inl (by simp [pos', h]))
    have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := pairwise_map.1 hs.rep.1
    exact ⟨x, f, q1, q2, hnd.imp_of_mem fun {a b} ha hb hab hh =>
      q3 a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) hab (hit_ht X hs ha hb hh)⟩
  cases h1 : beq v.length (k + 1 - t) with
  | true =>
    have h1' := eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, inl rfl⟩
  | false =>
    cases h2 : beq (v.length + 1) (k + 1 - t) with
    | true =>
      have h2' := eq_of_beq_eq_true h2
      have hbip : bip (pos' t) l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact inr h
          · exact inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk (pos' t) l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
    | false =>
      cases h3 : beq (v.length + 2) (k + 1 - t) with
      | true =>
        have h3' := eq_of_beq_eq_true h3
        obtain ⟨x, f, q1, q2, q3⟩ := hchr
        have hcl : flk (pos' t) l (wst (pos' t) l v) v clq4 = false := by
          rw [flk_eq]
          exact clq4_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
        exact ⟨0, fun F => by rw [e, h1, h2, h3, hcl]; rfl, inl rfl⟩
      | false =>
        cases h4 : beq (v.length + 3) (k + 1 - t) with
        | true =>
          have h4' := eq_of_beq_eq_true h4
          obtain ⟨x, f, q1, q2, q3⟩ := hchr
          have hcl : flk (pos' t) l (wst (pos' t) l v) v clq5 = false := by
            rw [flk_eq]
            exact clq5_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
          exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, hcl]; rfl, inl rfl⟩
        | false =>
          cases h5 : beq (v.length + 4) (k + 1 - t) with
          | true =>
            have h5' := eq_of_beq_eq_true h5
            obtain ⟨x, f, q1, q2, q3⟩ := hchr
            have hcl : flk (pos' t) l (wst (pos' t) l v) v clq6 = false := by
              rw [flk_eq]
              exact clq6_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
            exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5, hcl]; rfl, inl rfl⟩
          | false => exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5]; rfl, inl rfl⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound_mid {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply eq_of_testBit_eq; intro i
      have := hu i
      rw [testBit_xor, testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply eq_of_testBit_eq; intro i
      have := hu i
      rw [testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := card_le_card this
    rwa [card_pair hb.1] at h2
  have hpr : pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
  gate_sound_mid X hs hm hk hd hn hSe hb hl ha hc (pair_false hp d')
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [map_cons, nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, mem_insert]
    constructor
    · rintro (h | h)
      · exact inl h
      · refine inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact inl h
      · rw [e1] at h; simp only [mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, mem_insert] at this; rw [h]; exact this
        · exact inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [map_cons, nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [map_cons, mem_cons] at hx
      rw [mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (inr h1) with e | e
        · exact inl e
        · exact inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact Perm.subset hsh (by simp [hw])
      · exact Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [testBit_xor, testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [testBit_xor, testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (ble n e)))))) false (beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [mem_cons] at ha
    rcases ha with rfl | ha
    · rw [eq_false_iff.2 fun h => hq (eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : ble (v.length + 1) e = true := ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(beq w.s a.s || beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [length_cons] at hlen
    have hb1 : ble v.length e = true := ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : beq x y = false := eq_false_iff.2 fun h' => h (eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (beq x.w.r 0)
    simp only [mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (beq x.w.r 0)
    simp only [mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : PEqualNP.Outside.L_meta_90511.Source.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma frz_map_s (v : List W) : (frz v).map W.s = v.map W.s := by
  induction v with
  | nil => rfl
  | cons w v ih => change w.s :: (frz v).map W.s = _; rw [ih]; rfl
lemma frz_len (v : List W) : (frz v).length = v.length := by
  have := congrArg List.length (frz_map_s v); simpa using this
lemma frz_mem {v : List W} {w : W} (hw : w ∈ frz v) : ∃ w0 ∈ v, w = ⟨w0.s, w0.a, w0.b, w0.c, 3⟩ := by
  induction v with
  | nil => simp [frz] at hw
  | cons u v ih =>
    change w ∈ (⟨u.s, u.a, u.b, u.c, 3⟩ :: frz v) at hw
    simp only [mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨w0, h1, h2⟩ := ih hw; exact ⟨w0, by simp [h1], h2⟩
lemma frz_cnt (v : List W) (j : ℕ) : cnt (frz v) j = cnt v j := by
  induction v with
  | nil => rfl
  | cons w v ih => change fl ⟨w.s, w.a, w.b, w.c, 3⟩ j + cnt (frz v) j = _; rw [ih]; rfl
lemma frz_rep {v : List W} {S : Finset ℕ} (h : Rep v S) : Rep (frz v) S := by
  refine ⟨?_, ?_⟩ <;> rw [frz_map_s]; exact h.1; exact h.2
lemma frz_wok {P : List ℕ} {v : List W} (h : ∀ w ∈ v, WOk P w) : ∀ w ∈ frz v, WOk P w := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
  have h0 := h w0 hw0; exact ⟨h0.pa, h0.pb, h0.ec, h0.ca, h0.cb⟩
lemma frz_good {l : ℕ} {v : List W} (h : ∀ w ∈ v, Good l w.s) : ∀ w ∈ frz v, Good l w.s := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw; exact h w0 hw0
lemma max0_le {v : List W} {thr : ℕ} (h : ∀ w ∈ v, w.r = 0 → w.s ≤ thr) : max0 v ≤ thr := by
  induction v with
  | nil => simp [max0]
  | cons w v ih =>
    change (Bool.rec (motive := fun _ => ℕ) (max0 v) (Bool.rec (motive := fun _ => ℕ) w.s (max0 v) (ble w.s (max0 v))) (beq w.r 0) : ℕ) ≤ thr
    have ih' := ih fun u hu => h u (by simp [hu])
    cases hr : beq w.r 0 with
    | false => exact ih'
    | true =>
      have hw := h w (by simp) (eq_of_beq_eq_true hr)
      cases ble w.s (max0 v) <;> simpa using (by omega : _)
lemma max0_mem_le {v : List W} {w : W} (hw : w ∈ v) (hr : w.r = 0) : w.s ≤ max0 v := by
  induction v with
  | nil => simp at hw
  | cons u v ih =>
    change w.s ≤ Bool.rec (motive := fun _ => ℕ) (max0 v) (Bool.rec (motive := fun _ => ℕ) u.s (max0 v) (ble u.s (max0 v))) (beq u.r 0)
    simp only [mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hr, beq_refl]
      cases hb : ble w.s (max0 v)
      · exact le_rfl
      · exact Nat.le_of_ble_eq_true hb
    · have ih' := ih hw
      cases beq u.r 0
      · exact ih'
      · cases hb : ble u.s (max0 v)
        · have : max0 v < u.s := by by_contra hc; rw [ble_eq_true_of_le (by omega)] at hb; simp at hb
          change w.s ≤ u.s; omega
        · exact ih'
lemma max0_zero {v : List W} (h : ∀ w ∈ v, w.r ≠ 0) : max0 v = 0 :=
  Nat.eq_zero_of_le_zero (max0_le fun w hw hr => absurd hr (h w hw))
lemma nodeO_eq (thr : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO thr f d l m g e n z v go = go (pair (modeF n e (midO thr f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases ble n e <;> cases ble (Nat.succ n) e <;> rfl
lemma midO_eq {thr : ℕ} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc s x y : ℕ} (hlt : thr < s) :
    midO thr f m g e n z v a c da dc s x y = mid f m g e n z v a c da dc s x y := by
  have hb : ble s thr = false := eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega
  unfold midO; rw [hb]
lemma modeF_midO {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {a c : W} {da dc s x y : ℕ}
    (hlt : thr < s) (h : modeF n e (midO thr f m g e n' z v) a c da dc s x y = false) :
    modeF n e (mid f m g e n' z v) a c da dc s x y = false := by
  unfold modeF at h ⊢
  cases b1 : ble n e <;> cases b2 : ble (Nat.succ n) e <;> simp only [b1, b2, Bool.cond_false, Bool.cond_true, f0, f1, f2, bR] at h ⊢
  · cases b3 : beq (lor da dc) 0 <;> simp only [b3, Bool.cond_false, Bool.cond_true] at h ⊢; rwa [midO_eq hlt] at h
  · cases b3 : beq (lor da dc) 0 <;> simp only [b3, Bool.cond_false, Bool.cond_true] at h ⊢; rwa [midO_eq hlt] at h
  · cases b3 : beq (Nat.mul da dc) 0 <;> simp only [b3, Bool.cond_false, Bool.cond_true] at h ⊢; rwa [midO_eq hlt] at h
  · rwa [midO_eq hlt] at h
lemma pair_midO {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {d d' : Bool} {l o : ℕ} {a c : W}
    (hlt : thr < (opW d' a c).s) (hp : pair (modeF n e (midO thr f m g e n' z v)) (mkx d l o a) (mkx d l o c) = false) :
    modeF n e (mid f m g e n' z v) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false :=
  modeF_midO hlt (pair_false hp d')
lemma frontR {R0 R1 : ℕ → ℕ} {m T : ℕ} (hR1 : ∀ d a b, (R1 a = 0 ∨ R1 b = 0) → Al R1 d a b) {k t : ℕ} {S : Finset ℕ}
    (hl : Live R0 m T k t S) (hm : NoShort m T k t (C m ({x | R1 x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R1 m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R1 a ≠ 0 ∧ R1 b ≠ 0 ∧ Bi R0 d a b S S1 ∧ Live R0 m T k0 t S1 := by
  induction hl with
  | stop => exact inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.steps.widen fun x hx => ?_
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact inl (inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (inl (inr (by simp [h])))
    have hfR : R1 (a ^^^ m) = 0 := by by_contra h; exact hfr (inl (inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (inl (inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
        rcases hx with rfl | hx
        · exact inl rfl
        · exact inr (inl (inr (by simp [hx])))
      · exact inr (inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z; by_cases hz : z = a ^^^ m
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [mem_insert]; tauto
      · ext z; simp only [mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [insert_comm, insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
    have hb0 : Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R1 a ≠ 0 ∧ R1 b ≠ 0
    · exact inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R1 d0 a b := hR1 _ _ _ (by by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.steps.widen fun x hx => ?_
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact inl (inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (inl (inr (by simp [h])))
    have hfR : R1 (op d0 a b) = 0 := by by_contra h; exact hfr (inl (inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (inl (inr (by simp))) (inl (inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
        rcases hx with rfl | hx
        · exact inl rfl
        · exact inr (inl (inr (by simp [hx])))
      · exact inr (inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z; by_cases hz : z = o
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [insert_comm, ← ho, insert_erase hmV]
        rw [this]; exact hl1
inductive LiveGt (R : ℕ → ℕ) (thr m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveGt R thr m T 0 0 {T}
  | un {k t a : ℕ} {U : Finset ℕ} : LiveGt R thr m T k t (insert (a ^^^ m) U) → LiveGt R thr m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → ((R a = 0 ∨ R b = 0) ∨ thr < op d a b) →
      LiveGt R thr m T k t (insert (op d a b) U) → LiveGt R thr m T (k + 1) t (insert a (insert b U))
lemma LiveGt.toZ0 {R : ℕ → ℕ} {thr m T k t : ℕ} {S : Finset ℕ} (h : LiveGt R thr m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveGt.mono {R : ℕ → ℕ} {t1 t2 m T k t : ℕ} {S : Finset ℕ} (h : LiveGt R t2 m T k t S) (hle : t1 ≤ t2) : LiveGt R t1 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi _ _ d _ _ _ hab hg _ ih => exact .bi (d := d) hab (hg.imp id fun hh => by omega) ih
lemma Live.toGt {R : ℕ → ℕ} (hR : RR R) {thr m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveGt R thr m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi k t d a b U hab hal _ ih =>
    refine .bi hab (inl ?_) ih
    by_contra hc; push Not at hc; exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : NoShort m T k t (C m S)) : LiveGt R 0 m T k t S := by
  induction hl with
  | stop => exact .stop
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    exact .un (ih (hu.min hl hm).2)
  | @bi k t d a b U hab hal hl ih =>
    have hb : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have h0 : op d a b ≠ 0 := fun e => hb.fresh hl hm (by rw [e]; simp [C])
    exact .bi hab (inr (by omega)) (ih (hb.min hl hm).2)
lemma frontGt {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {thr m T : ℕ}
    {k t : ℕ} {S : Finset ℕ} (hl : LiveGt R thr m T k t S)
    (hm : NoShort m T k t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ thr < op d a b ∧
      Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1 := by
  induction hl with
  | stop => exact inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.toZ0.steps.widen fun x hx => ?_
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact inl (inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (inl (inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by by_contra h; exact hfr (inl (inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (inl (inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
        rcases hx with rfl | hx
        · exact inl rfl
        · exact inr (inl (inr (by simp [hx])))
      · exact inr (inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z; by_cases hz : z = a ^^^ m
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hgt,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [mem_insert]; tauto
      · ext z; simp only [mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [insert_comm, insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hgt0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.toZ0.steps.widen fun x hx => ?_
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact inl (inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (inl (inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (inl (inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (inl (inr (by simp))) (inl (inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
        rcases hx with rfl | hx
        · exact inl rfl
        · exact inr (inl (inr (by simp [hx])))
      · exact inr (inr hx)
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · have hlt0 : thr < op d0 a b := hgt0.resolve_left (by push Not; exact hW)
      rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlt0, hb0, h.toGt hR⟩
      · have hne_o : op d x y ≠ op d0 a b := by
          intro e
          have hb1 : Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V) := ⟨hxy, V, e1, rfl, hal'⟩
          exact hb1.fresh hl1.toZ0 (hm'.mono (C_mono Set.subset_union_right)) (sub_C _ _ (by rw [e]; simp))
        rcases lt_or_gt_of_ne hne_o with hlt | hgt
        · set o := op d0 a b with ho
          have nx : x ≠ o := fun e => hx (e ▸ hfR)
          have ny : y ≠ o := fun e => hy (e ▸ hfR)
          have hmV : o ∈ V := by
            have : o ∈ insert x (insert y V) := by rw [← e1]; simp
            simp at this; rcases this with h | h | h
            · exact absurd h.symm nx
            · exact absurd h.symm ny
            · exact h
          have eU : U = insert x (insert y (V.erase o)) := by
            ext z; by_cases hz : z = o
            · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
            · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
              simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
              exact this
          refine inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1,
            ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
          · rw [eU]; ext z; simp only [mem_insert]
            constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
          · ext z; simp only [mem_insert]
            constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
          · refine .bi (d := d0) hab (inr hlt) ?_
            have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
              rw [insert_comm, ← ho, insert_erase hmV]
            rw [this]; exact hl1
        · refine inr ⟨k0 + 1, d0, a, b, insert (op d0 a b) U, rfl, hW.1, hW.2, hlt0, hb0, ?_⟩
          rw [e1]
          exact .bi (d := d) hxy (inr hgt) (hl1.mono (le_of_lt hgt))
    · have hW' : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
      have hal : Al R d0 a b := hR2 _ _ _ hW'
      rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact inl (.bi hab hal h)
      · set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this; rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z; by_cases hz : z = o
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
        · rw [eU]; ext z; simp only [mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi (d := d0) hab (inl hW') ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [insert_comm, ← ho, insert_erase hmV]
          rw [this]; exact hl1
lemma StOk.frz {k z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) : StOk P T l k z (frz v) S := by
  obtain ⟨b, h1, h2, h3⟩ := hs.bud
  refine ⟨frz_rep hs.rep, frz_wok hs.wok, frz_good hs.good, b, h1, h2, ?_⟩
  rw [h3]; exact pk_congr fun j _ => by rw [frz_cnt]
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 (bif pos' s then v else frz v) (bif pos' s then v else frz v) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v' v')
      (Bool.rec (motive := fun _ => List W) (frz v) v (pos s)))) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    dsimp only [prd] at h
    cases hp : pos' s <;> simp only [hp, cond_true, cond_false] at h ⊢ <;> exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_90511.Source.X → PEqualNP.Outside.L_meta_90511.Source.X → Bool) → List PEqualNP.Outside.L_meta_90511.Source.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma gate_soundO {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hlt : thr < (opW d' a c).s)
    (hp : pair (modeF n e (midO thr f m g e (pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_midO hlt hp
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu; unfold dfc
    generalize land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢; apply eq_of_testBit_eq; intro i; have := hu i; rw [testBit_xor, testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢; apply eq_of_testBit_eq; intro i; have := hu i; rw [testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := card_le_card this; rwa [card_pair hb.1] at h2
  have hpr : pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3; have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4; have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2; have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3; have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1; have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma nodeO_bi {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_90511.Source.X → PEqualNP.Outside.L_meta_90511.Source.X → Bool) → List PEqualNP.Outside.L_meta_90511.Source.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO thr f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s, op_comm]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound {R : ℕ → ℕ} (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ {R' : ℕ → ℕ}, RR R' → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R' v → ∀ k' ≤ k, ¬ Min R' m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {R' : ℕ → ℕ} {v r : List W} {o : ℕ}, Cod R' v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact inl h
    · exact hv w h
  have codU : ∀ {R' : ℕ → ℕ} {v r : List W} {a : W}, Cod R' v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with h | h
    · exact inl (by rw [h]; rfl)
    · exact hv w h
  have hnoBi : ∀ {k0 : ℕ} {d : Bool} {a b : ℕ} {S1 : Finset ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → False := by
    intro k0 d a b S1 hk' hb hl
    subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (mem_map_of_mem ha) (mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg PEqualNP.Outside.L_meta_90511.Source.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · exact hnoBi rfl hb hl
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    cases t0 with
    | zero =>
      classical
      let R1 : ℕ → ℕ := fun x => if x ∈ S then 3 else 0
      have hR1 : RR R1 := by
        intro d' x y hx hy hal
        have hx' : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hy' : y ∈ S := by by_contra h'; simp [R1, h'] at hy
        simp only [Al, R1, if_pos hx', if_pos hy'] at hal
        cases d' <;> simp at hal
      have hR1_2 : ∀ d' x y, (R1 x = 0 ∨ R1 y = 0) → Al R1 d' x y := by
        intro d' x y hxy; unfold Al; rcases hxy with h | h <;> rw [h] <;> cases d' <;> simp
      have hmW1 : NoShort m T (k0 + 1) 0 (C m ({x | R1 x ≠ 0} ∪ (S1 : Set ℕ))) := by
        intro q u hu' hq hqt hsol
        refine hm.2 (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (sub_C _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
        rintro x ((hx | hx) | hx)
        · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
          exact inr (inl hxS)
        · have hsub := hu.sub.2 hx; simp only [mem_insert] at hsub
          rcases hsub with rfl | hsub
          · exact inl rfl
          · exact inr (inl hsub)
        · exact inr (inr hx)
      rcases frontR hR1_2 hl1 hmW1 with hl1' | ⟨k1, d', x, y, S1', hk1, hx, hy', ⟨hxy, V, e1, rfl, hal'⟩, hl'⟩
      · cases hl1' with
        | @bi _ _ d1 u1 u2 U1 hu12 hal1 hl2' =>
          have hfa : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
          have hor : u1 ∉ S ∨ u2 ∉ S := by
            by_contra hc; push Not at hc
            exact hR1 d1 u1 u2 (by simp [R1, hc.1]) (by simp [R1, hc.2]) hal1
          have hu1_in : u1 ∈ insert (a ^^^ m) S := hu.sub.2 (by simp)
          have hu2_in : u2 ∈ insert (a ^^^ m) S := hu.sub.2 (by simp)
          have hb1_raw : Bi R1 d1 u1 u2 (insert u1 (insert u2 U1)) (insert (op d1 u1 u2) U1) := ⟨hu12, U1, rfl, rfl, hal1⟩
          obtain ⟨c1, hb1⟩ : ∃ c1, Bi R1 d1 (a ^^^ m) c1 (insert u1 (insert u2 U1)) (insert (op d1 u1 u2) U1) := by
            rcases hor with h1 | h2
            · have eu : u1 = a ^^^ m := by simp [h1] at hu1_in; exact hu1_in
              exact ⟨u2, eu ▸ hb1_raw⟩
            · have eu : u2 = a ^^^ m := by simp [h2] at hu2_in; exact hu2_in
              exact ⟨u1, eu ▸ hb1_raw.symm⟩
          have hsF := hs.frz
          obtain ⟨wa, hwa, rfl⟩ := hsF.rep.mem.1 hu.sub.1
          have h2 := hN 0 rfl
          simp only [pos', Bool.cond_false] at h2
          obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hsF hm (by omega) (frz_len v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
          have hm1 : Min R1 m T (k0 + 1) 0 (insert u1 (insert u2 U1)) := ⟨hb1.live hl2', (hu.min hl1 hm.2).2⟩
          have hf1 := cv_ok X hst1 (hb1.live hl2') hf1
          obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
          have hf1 := (hF1 _).symm.trans hf1
          beta_reduce at hf1
          rw [cond_eq_ite] at hf1
          split_ifs at hf1 with hf2
          rw [not_eq_true] at hf2
          have hcodF : Cod R1 (frz v) := by
            intro w hw; right; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
            have hws : w0.s ∈ S := hs.rep.mem.2 ⟨w0, hw0, rfl⟩
            simp [R1, hws]
          obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl2' hy1) hb1 hl2' (fun h xs hp a c ha hc hax hcy hxs => by
            subst hxs
            exact inl (pairsP_false hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (fun e => hb1.1 (by rw [← hcy, ← e]; rfl)))) hf2
          exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl2' hm1.2)
      · have hfS : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
        obtain ⟨U, eS, eS1⟩ := hu
        have hfU : a ^^^ m ∉ U := fun h => hfS (by rw [eS]; simp [h])
        have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
        have nx : x ≠ a ^^^ m := fun e => hfS (e ▸ hxS)
        have ny : y ≠ a ^^^ m := fun e => hfS (e ▸ hyS)
        have hmV : a ^^^ m ∈ V := by
          have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1, eS1]; simp
          simp at this; rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
          ext z; by_cases hz : z = a ^^^ m
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [← eS1, e1]
            simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        have hbC : Bi R d' x y S (insert a (insert (op d' x y) (V.erase (a ^^^ m)))) := by
          refine ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal'⟩
          · rw [eS, eU]; ext z; simp only [mem_insert]; tauto
          · ext z; simp only [mem_insert]; tauto
        have hlC : Live R m T (k1 + 1) 1 (insert a (insert (op d' x y) (V.erase (a ^^^ m)))) := by
          refine .un ?_
          have : insert (a ^^^ m) (insert (op d' x y) (V.erase (a ^^^ m))) = insert (op d' x y) V := by
            rw [insert_comm, insert_erase hmV]
          rw [this]; exact hl'
        exact hnoBi (by omega) hbC hlC
    | succ t0' =>
      obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
      have h2 := hN (t0' + 1) rfl
      simp only [pos', Nat.succ_pos, decide_true, Bool.cond_true] at h2
      obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
      have hm1 := hu.min hl1 hm.2
      have hf1 := cv_ok X hst1 hl1 hf1
      obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
      have hf1 := (hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      rw [not_eq_true] at hf2
      obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
        subst hxs
        exact inl (pairsP_false hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
      exact hF hR _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    simp only [pos', Nat.succ_pos, decide_true, Bool.cond_true] at h2
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact inl (pairsQ_false hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) hcy)) hf3
    exact hF hR _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound : ∀ (fuel : ℕ) {R : ℕ → ℕ}, RR R → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro R _ k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro R hR k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR (fun hR' => ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveGt R (max0 v) m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ), k' = k0 + 1 → R a ≠ 0 → R b ≠ 0 → max0 v < op d a b →
      Bi Z0 d a b S S1 → Live Z0 m T k0 t S1 →
      ∃ z' r, f (k - 1) t z' r = false ∧ StOk P T l (k - 1) z' r S1 ∧ ∀ w ∈ r, (w.s = op d a b ∧ w.r = 0) ∨ w ∈ v) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
  rcases frontGt hR hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlt, hb, hl1⟩
  · exact mv_sound X hR (fun hR' => look_sound X K hR') hs (fun w hw => inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact inl (inl hne)
      · exact inl (inr hx')
    have hmaxr : max0 r ≤ op d a b := max0_le fun w hw hr0 => by
      rcases hmem w hw with ⟨e1, _⟩ | hwv
      · omega
      · have hle : w.s ≤ max0 v := max0_mem_le hwv hr0
        omega
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu' hq hqt hs'
      refine hmW (q + 1) u hu' (by omega) (by omega) (.bi (d := d) (a := a) (b := b) (inl (inr hb.sub.1)) (inl (inr hb.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact inl rfl
        · exact inr (inl (inr hx'))
      · exact inr (inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1 => ?_
      subst hk'
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hcard := hs.rep.card
      exact nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs => by
        subst hxs
        have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
        have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
        exact pairs_any hp (fs_mem (mem_map_of_mem hwa) har) (fs_mem (mem_map_of_mem hwc) hcr) (fun e => hb.1 (by rw [← hax, ← hcy]; exact congrArg PEqualNP.Outside.L_meta_90511.Source.X.s e))) hy1
end sound
def rawP : List ℕ := [0x1fff81c00000001fff8383fff1c1b800001300600ce0480ce4086014e0811220478812e4094012e026c00000000000000003ad875b1d6d16b65ada7d6c2e69d91a7676ec5c4ebd8e2dcd6c0001075fff86dfffa0001fff8400037ffedfffa0001fffbfffaaaaaaaaaaaaaaaa, 0xfff80001fff00000c1fff0fffc0000803fff41c380000ad0608932218a34053b0ab660aa262a910ad645670ac815b4000000000000000046698cd7334299ab6688735629d68673a8c744495aea0e5d3341ffc70400030c0002fffdfffb000030000dfffafffc0003fffcccccccccccccccc, 0x7ffe0000fffc0001fffa000000fffdfffa03800001d800019560ae12984c14984acd15182953c054c195600ab915722ad80000000000000000853aca7229c4d4e2538569d40163a25ae4b5d01c147a2ec429dc0007700003600002fffc00035fff80000c0002fffdfffbffff0f0f0f0f0f0f0f0, 0x1fff00000000fffdfff4000001fff60000000003bfff5c000002a69200232269a72613122624426c669b182684534e269c4d200000000000000000e9b313644d86e6cb9b298d804a7b349cc939909d6772e4814d9dffd00000036dfff8000000035fffb7ffe00002fffdfff8000ff00ff00ff00ff00, 0x1fff7ffefffa00000000000001fff6fffdfffab800000000000338e2eabc3c0038381c1c38386b8f84e3e1b8f81c7038e071c00000000000000000f1c3e3878e17070c1c0e0e008c7c371f0e3e15d1878040098e1dffd775fff8000000000000035fffb7ffedfff800000000000ffff0000ffff0000, 0x1fff7ffefffafffdfff5fffadc00000000000000000000000003bf02ccbfc06d3fc05fe03fc003f000fc003f001f803f007e000000000000000000fe03fc07f017f80fe02ff016ef8007e00fc00101f8008811f01dffd775fffb6dfffafffdfff80000000000000000000000000ffffffff00000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0xfffbfff7ffd7ffefffafffd6efffb7ffefffd5ddfffaeeddffddffd775fffb6dfffafffdfffb5fffb7ffedfffafffdfffbffffeeaeac8fa88e080
def kmGroup0 : Array Nat := #[0x0, 0x3ad875b1d6d16b65adafffc2e69d91a76fffc5c5fff8e2dcd6c0099075fff86dfffa0431fff8408937ffedfffa04a1fffbfffaaaaaaaaaaaaaaaa, 0x46698cd7ffc299afff8873562fff87ffe8c74449fffa0e5d3341ffc70449930c51a2fffdfffb055131548dfffafffc5643fffcccccccccccccccc, 0x0, 0x853bfff229c7ffe2538fffd40163a7ffefffd01c147a2ec429dcab077094c360a4c2fffca8c35fff82a60cab02fffdfffbffff0f0f0f0f0f0f0f0, 0x0, 0xc77bfff7ffc7ffefff8fffd62fffa7ffefffd45dfffa2edd3bddffc774ddd36cf5e2fffdfffb5fffb3f68dfffafffdfffbffffcfcfcfcfcfcfcfc, 0x0, 0xfffb13644d87ffefffa98d804fffb49cc939909dfffae4814d9dffd00119136dfff8989131235fffb7ffe13422fffdfffa690ff00ff00ff00ff00, 0x0, 0x0, 0x0, 0xfffbfff66dc7ffefffafffd44fffb7ffefffd09dfffaeec56dddffd7719dd36dfffafffdb9e35fffb7ffedbf22fffdfffbffffff0fff0fff0fff0, 0x0, 0x0]
def kmGroup1 : Array Nat := #[0x0, 0xfffbfff7ffd7070c1c0e0e008fffb7ffefffd5d1878040098e1dffd775fff801c1c0e0e1c1c35fffb7ffedfff8e381c7038e0ffff0000ffff0000, 0x117fffffffff91ff47fdfffffffffffffffffffffffffffffffeacfeffffffcb6c7fffffffffffffffffffffffffffffffffff00ff00ffffffffff, 0x13ffffffffff97ff5ffffffffffffffffffffffffffffffffffeacffffffffcfffffffffffffffffffffffffffffffffffffffaaffaaffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffbfff7ffd7ffefffaf8f80cfffb7ffefffd5ddfffae489cf9dffd775fffb6dfff8f8f1f1e35fffb7ffedfffafffdfffbef0ffffff00ffffff00, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup2 : Array Nat := #[0x0, 0x0, 0xfffbfff7ffd7ffefffafffd6ef8007e00fc00101f8008811f01dffd775fffb6dfffafffdfff81f8007e001f800fc01f803f00ffffffff00000000, 0x0, 0xfffbfff7ffd7ffefffafffd6efff87ffefc74549fffa8e5df35dffd775fffb6dfffafffdfffb1fd137f48dfffafffdfe43fffffffffffcccccccc, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x10e3c1c7871effffffffffffff383c8e0f1c1ea3fffffffffffe638e8aa1e1ffffffffffffffca383d8e0f2383ffffffffffff0000ffff0000ffff, 0x13efc7df9f7fffffffffffffff79fd9e7ffffefffffffffffffe639f8fffffffffffffffffffce38bfffffffffffffffffffffaaaaffffaaaaffff, 0x14e7d9cffffefffffffffffffffffcffff9c7ee7fffffffffffe7ffefae5f9fffffffffffffffa7d3f9f4fffffffffffffffffccccffffccccffff, 0x0]
def kmGroup3 : Array Nat := #[0x18f3ffffa79effffffffffffff3e3effffffffa3ffffffffffffebbeffa9edfffffffffffffffffffdae6febb3fffffffffffff0f0fffff0f0ffff, 0x0, 0x1fffffffffffffff4fdfffffff7adfffffffffffebd9dffffffffeb7ffffffef3fffffffffffdffffcffffffffdf5cffffffff33ff33ff33ff33ff, 0xfffbfff7ffd7ffefffafffd6efffb7ffefffd5d1ff80c819fe1dffd775fffb6dfffafffdfffb5fffb7ffedfff8ff81ff03fe0ffffffffffff0000, 0x1ffff1f7c7deffffffffffffffffffcfcf9f9fabffffffffffffffff8ab1f1ffffffffffffffffffffffff33c3ffffffffffffff00ffffff00ffff, 0x0, 0x1fffffffffffffff6fffffffff7effffffffffffebdffffffffffeb7ffffffff3ffffffffffffffffcfffffffffffffffffffff3fff3fff3fff3ff, 0x0, 0x1fffd358ffffb2b1ffffa962ffffffda51b4a2fe3fffff13ffff3fffa8ffffd9ffffda997fffeb561fffff3ffffaa37546ea930f0f0f0f0f0f0f0f, 0x1fffd75bffffb6b7fffffffeffffffda77fffefe7fffff3fffff3fffafffffdffffffadb7fffef5e9ffffffffffaeb7fffffffafafafafafafafaf, 0x1fffdbddffffbbbbffffaf77ffffffffffbcf6febffffff7ffff3ffff8fffff9fffffffffffffb571ffffffffffffff566ffffcfcfcfcfcfcfcfcf, 0x1fffffffffffffffffff8293f1ffffffff8913e3f14271f23ffffffffcff98fdbf98dfffff58fbfffefdc3bf68dfffff68fec95555555555555555, 0x0, 0x1fffffffffffffffffff87b7f3ffffffff8d77e7fffff1f7fffffffffcff99fdff9afffffffffbfffffdcbffffffffff6cffffdddddddddddddddd, 0x0]
def kmGroup4 : Array Nat := #[0x1ffffffffffffffffffffffff1ffffffffffffe3f147f3fe7fffffffffffdcffbfdcffffffdcfffffeffe3fff8fffffffffffff5f5f5f5f5f5f5f5, 0x1ffff37effffffffffffb9faffffffdbddb7bbffffffff5bffffffffa8ffffffffffdb997fffffffffffff3fffffffffffee93ff0fff0fff0fff0f, 0x1ffffffffffffffffffffffff3ffffffffffffe7fffff3ffffffffffffffddffffdeffffffffffffffffebfffffffffffffffffdfdfdfdfdfdfdfd, 0x0, 0x1fffffffffffffffffff9adbf5ffffffff9b9bebfffffffa3ffffffffcff99ffffffdfffff5affffffffffbf6afffffffffed9ff55ff55ff55ff55, 0x0, 0x0, 0x0, 0x1ffffffffffffffffffffffff5ffffffffffffebfffffffe7fffffffffffddffffffffffffdefffffffffffffafffffffffffffff5fff5fff5fff5, 0x1ffffffffffff2f1ffffe9e2ffffffffffffffff3fffff13ffffffffffffffd9ffffde9f7ffffffffffffffffffebb7d76faf3ffff0f0fffff0f0f, 0x0, 0x0, 0x0, 0x1ffffffffffffffffffffffffff83cfe0ffc1eb3ffffffffffffffffffffffffffffffffffffcbf83dfe0f3f83ffffffffffffffffffff0000ffff, 0x0]
def kmGroup5 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x101fc03f80fe807f01fd00fe91fffffffffffffffffffffffffe207e99a01fc9601fd00fe01fffffffffffffffffffffffffff00000000ffffffff, 0x13bfc77f9dff96ff5bfffffebffffffffffffffffffffffffffe20ff9fffffcffffff04fffffffffffffffffffffffffffffffaaaaaaaaffffffff, 0x147fd8fffffea9fffffd87fff3fffffffffffffffffffffffffe3ffef9e49ff9e51fffffffffffffffffffffffffffffffffffccccccccffffffff, 0x1ffffffffffffffffffffffffffffffe51fca2fe3fffff93ffffffffffffffffffffffffffffebfe1fffff3fffffe37fc6ff93ffffffff0f0f0f0f, 0x185fffffa2feffff25fdffffd1ffffffffffffffffffffffffffeafeffa95fff6a5fffffea9ffffffffffffffffffffffffffff0f0f0f0ffffffff, 0x0, 0x0, 0x0]
def kmGroup6 : Array Nat := #[0x1ffff13fc4feffffffff98fe95ffffffffffffffffffffffffffffff99b19fffffffd98ff31fffffffffffffffffffffffffffff00ff00ffffffff, 0x0, 0x0, 0x0, 0x1fffd3dfffffffffffffffffffffffde5fbcbeffffffffffffff7fffaaffffffffffffffffffeb7e3fffff3fffffffffffffff0f0fffff0f0fffff, 0x0, 0x0, 0x0, 0x1ffffffffffff07fc1fde0fe99ffffffffffffffffffffffffffffffffffffc97c1fde0ffc1fffffffffffffffffffffffffffffff0000ffffffff, 0x0, 0x0, 0x1fffffffffffffffffffffffffffffffffffffff3fffff93fffffffffffffffffffffffffffffffffffffffffffffb7ff6fff3ffffffffffff0f0f, 0x1ffff3ffffffffffffffffffffffffdfdfbfbfffffffffffffffffffaaffffffffffffffffffffffffffff3fffffffffffffffff0fffffff0fffff, 0x0, 0x0]
def kmGroup7 : Array Nat := #[0x0, 0x1164ffffffff9193464dffffff584cfffffffffe2988d1fffffeacb6ffffffcb2c6cffffffffdec9ccb273ffffd658ecb1ffff00ff00ff00ff00ff, 0x13edffffffff97b75edfffffff79ddfffffffffe7fffdffffffeacbfffffffcfffffffffffffdec9dffffffffff65affffffffaaffaaffaaffaaff, 0x1566ffffffffb99bfffdfffffffffcfffffffffebffff1fffffebffefffffffbed7efffffffffedddfb77bffffffffedf5ffffccffccffccffccff, 0x0, 0x1977ffffffffffff677dffffff5e7effffffffffe9cff3ffffffeeb6ffffffff2e6cfffffffffffffcba73fffffffffffffffff0fff0fff0fff0ff, 0x0, 0x1fffffff8ccbffff4997ffff9f629798c5ffffbfea515f1e3ffffa97cfbfffef3ffffd627aa4cffffcffff7a94dd4c7ffff5253333333333333333, 0x1fffffff9defffff5bdfffffbf6bdf9af7ffffffffffdf3ffffffa9fcfffffeffffffd637fffcffffffffffffffd4e7fffffffbbbbbbbbbbbbbbbb, 0x0, 0x0, 0x1fffffffaedfffff6dbfffffdf76bfffffffffbfeb57fffe7ffffab7ffbfffff3ffffffffaacfffffcfffffab4fffffffffffff3f3f3f3f3f3f3f3, 0x0, 0x0, 0x0]
def kmGroup8 : Array Nat := #[0x1fffffffccdbffffffffffff9fffffd9cdffffbfffffff5e3fffffffcfbffffffffffdeb7bb6ffffffffff7bd6fffffffff7b5ff33ff33ff33ff33, 0x0, 0x1ffffffffffff1f3c7cdffffffffffffffffffff39f8d5ffffffffffffffffcb3c7cffffffffffffffffffffffde78fcf1ffffffff00ffffff00ff, 0x10ffc1ff87fefffffffffffffffffffffffffffffffffffffffe63fe9ba1ffffffffffffffffffffffffffffffffffffffffff0000ffffffffffff, 0x13ffc7ff9ffffffffffffffffffffffffffffffffffffffffffe63ff9fffffffffffffffffffffffffffffffffffffffffffffaaaaffffffffffff, 0x0, 0x0, 0x0, 0x1fffffffffffffffc9d7ffff9ffffffffffffffffa795f1ebfffffffffffffef3fffff6e7ebcffffffffffffffdf7c7ffffde5ffff3333ffff3333, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup9 : Array Nat := #[0x1fffd37fffffb2ffffffa9feffffffffffffffffffffffffffff3fffb9ffffd9ffffda9fffffffffffffffffffffffffffffff0f0f0f0fffffffff, 0x1fffffffffffffffffffffff9fffffffffffffffffffff5ebfffffffffffffffffffffef7fbefffffffffffffffffffffffff5ffffff33ffffff33, 0x1fffdbffffffbbffffffafffffffffffffffffffffffffffffff3ffff9fffff9ffffffffffffffffffffffffffffffffffffffcfcfcfcfffffffff, 0x1ffffffffffffffffffffffffff84cfffffffffe3f88d9ffffffffffffffffffffffffffffffdff9ccfe73ffffdfd8ffb1ffffffffffff00ff00ff, 0x0, 0x1ffffffffffffffffffffffffffffcfffffffffebffff9fffffffffffffffffffffffffffffffffddfff7bfffffffffff5ffffffffffffccffccff, 0x0, 0x0, 0x0, 0x1ffffffffffffffffffffffffffa97fec5ffffbfffd15f9f3fffffffffffffffffffffffffffcffffcffff7f94dfcc7fffff25ffffffff33333333, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup10 : Array Nat := #[0x0, 0x0, 0x0, 0x1fffffff8fdfffffffffffffff7abf9ecfffffbffffffffffffffb9fcfbfffffffffffffffffcffffdffff7b97ffffffffffff3333ffff3333ffff, 0x1fffffff9fffffffffffffffff7bff9efffffffffffffffffffffb9fcfffffffffffffffffffcfffffffffffffffffffffffffbbbbffffbbbbffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup11 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmAll : Array (Array Nat) := #[kmGroup0, kmGroup1, kmGroup2, kmGroup3, kmGroup4, kmGroup5, kmGroup6, kmGroup7, kmGroup8, kmGroup9, kmGroup10, kmGroup11]
def kz (Z : Nat) : Nat := let h := (Z % 64 + 56*(Z / 64)) % 171; (kmAll[h/15]?.getD #[])[h%15]?.getD 0
def lz (Z : ℕ) : ℕ := land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := lor (lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, testBit_and, and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, testBit_or, Nat.shiftLeft_eq, or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, testBit_and, hT, m1]; rfl
  · simp only [tz, nl, testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := all_eq_true.1 raw_good w hw
  simp only [and_eq_true, all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [testBit_and, testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [testBit_and, testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (beq (land s n) 0)), pL (P.map fun n => bit01 (beq (land s n) n)),
  lor (pL (P.map fun n => bit01 (beq (land s n) 0))) (pL (P.map fun n => bit01 (beq (land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem hj] at h
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => beq (land s n) 0); rwa [length_map] at this
  · have := pL_isPk (h01 fun n => beq (land s n) n); rwa [length_map] at this
  · exact eq_of_beq_eq_true (bt (fun n => beq (land s n) 0) j hj h)
  · exact eq_of_beq_eq_true (bt (fun n => beq (land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (beq o.s w.s)) (ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (land w m)) ih) ih (beq (land w m) m)) ih (beq (land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (beq (lor c (cov d l t)) l)) true
    (st (lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => add w.c ih) v
def MM : ℕ := 33
def hb (H x : ℕ) : Bool := beq (land (shiftRight H (Nat.mod x MM)) 1) 1
def pairS (H : ℕ) (h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h a c (land u q') (land u' q) (lor s s') (land a.a c.a) (lor a.b c.b))
        (hb (shiftRight H MM) (add s s')))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h a c (Nat.xor (land u s') u) (Nat.xor (land u' s) u') (land s s') (lor a.a c.a) (land a.b c.b))
        (hb H (add s s')))) c) a
def nodeS (H : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairS H (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairS H (f1 h)) xs) (go (pairS H (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (pred n) z v)
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (beq ph 1)) true
      (nodeS H (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairs h (fs xs))))) true (ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (beq w.s p)) v) true (beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (beq (lor c (cov d l v)) l)) true
      (st (lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : beq (lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply eq_of_testBit_eq; intro i
          rw [no, testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [not_eq_false, or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, testBit_or, or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, testBit_or, or_eq_true]
          rcases hcov i hi with h | h
          · exact inl (inl h)
          · change (lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, testBit_or, or_eq_true] at h
            rcases h with h | h
            · exact inl (inr h)
            · exact inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif ble w.s o.s then (bif beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (beq o.s w.s)) (ble w.s o.s) = _
  cases ble w.s o.s <;> cases beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : beq o.s x.s with
      | true => exact ⟨hv, fun w hw => inr hw, ⟨x, by simp, (eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, beq_refl] at h2; simp at h2
        refine ⟨pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif beq (land y m) 0 then avl P m L else bif beq (land y m) m then avl P m L else addS (mkW P (land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (land y m)) (avl P m L)) (avl P m L) (beq (land y m) m)) (avl P m L) (beq (land y m) 0) = _
      cases beq (land y m) 0 <;> cases beq (land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : beq (land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : beq (land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma nodeS_eq (H : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeS H f d l m g e n z v go = go (pairS H (modeF n e (mid f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeS modeF
  cases ble n e <;> cases ble (Nat.succ n) e <;> rfl
lemma pairS_false {H : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pairS H h (mkx d l o a) (mkx d l o c) = false) (d' : Bool)
    (hH : hb (if d' then shiftRight H MM else H) (add a.s c.s) = true) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairS, mkx, bR] at hp
  cases d' with
  | false =>
    change hb H (add a.s c.s) = true at hH
    rw [hH, Bool.cond_true, cond_eq_ite] at hp
    split_ifs at hp with h1
    · rw [not_eq_true] at h1; exact h1
  | true =>
    change hb (shiftRight H MM) (add a.s c.s) = true at hH
    rw [hH, Bool.cond_true, cond_eq_ite] at hp
    split_ifs at hp with h1
    · exact hp
def mFull (M : List (ℕ × ℕ)) : Bool := (range MM).all (fun r => M.any (fun p => hb p.1 r) && M.any (fun p => hb (shiftRight p.1 MM) r)) && M.any (fun p => beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change beq ((H >>> (x % MM)) &&& 1) 1 = beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
lemma mFull_choice {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    {m T k t : ℕ} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (hl : Live Z0 m T k t S)
    (hmW : NoShort m T k t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    (Live R m T k t S ∧ ∃ p0 ∈ M, p0.2 = 1) ∨
    (∃ k0 d a b S1 p, p ∈ M ∧ k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ 0 < op d a b ∧
      Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1 ∧
      hb (if d then shiftRight p.1 MM else p.1) (add a b) = true) := by
  simp only [mFull, and_eq_true, all_eq_true, mem_range, any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have hp0' : p0.2 = 1 := eq_of_beq_eq_true hp1
  have hlgt : LiveGt R 0 m T k t S := hl.toGt0 (hmW.mono (C_mono Set.subset_union_right))
  rcases frontGt hR hR2 hlgt hmW with hlR | ⟨k0, d, a, b, S1, hk', ha, hb', hlt0, hbi, hl1⟩
  · exact inl ⟨hlR, p0, hp0, hp0'⟩
  · obtain ⟨hMa, hMo⟩ := hM1 ((a + b) % MM) (Nat.mod_lt _ (by decide))
    cases d with
    | false =>
      obtain ⟨p, hpM, hpb⟩ := hMa; rw [← hb_mod] at hpb
      exact inr ⟨k0, false, a, b, S1, p, hpM, hk', ha, hb', hlt0, hbi, hl1, hpb⟩
    | true =>
      obtain ⟨p, hpM, hpb⟩ := hMo; rw [← hb_mod] at hpb
      exact inr ⟨k0, true, a, b, S1, p, hpM, hk', ha, hb', hlt0, hbi, hl1, hpb⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nodeS_bi {H : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_90511.Source.X → PEqualNP.Outside.L_meta_90511.Source.X → Bool) → List PEqualNP.Outside.L_meta_90511.Source.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hbi : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hH : hb (if d' then shiftRight H MM else H) (add x y) = true)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeS H f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeS_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X hs hm hk hd hn hSe hbi hl ha hc (pairS_false h d' hH)
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hH' : hb (if d' then shiftRight H MM else H) (add c.s a.s) = true := by
      change hb (if d' then shiftRight H MM else H) (c.s + a.s) = true
      rw [Nat.add_comm]; exact hH
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X hs hm hk hd hn hSe hbi.symm hl hc ha (pairS_false h d' hH')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma topC_sound_direct (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hmax0 : max0 v = 0)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hchoice :
      (Live R m T k' t S ∧ ∃ p0 ∈ M, p0.2 = 1) ∨
      (∃ k0 d a b S1 p, p ∈ M ∧ k' = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ 0 < op d a b ∧
        Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1 ∧
        hb (if d then shiftRight p.1 MM else p.1) (add a b) = true)) : False := by
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
      (nodeS p.1 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairs h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
      (nodeS p.1 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairs h (fs xs))))) true (ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  rcases hchoice with ⟨hlR, p0, hp0, hp1⟩ | ⟨k0, d, a, b, S1, p, hpM, hk', ha, hb', hlt0, hbi, hl1, hH⟩
  · have hmv := (or_false' X (un2 p0 hp0)).2
    have hbeq : beq p0.2 1 = true := by rw [hp1]; rfl
    rw [bR, hbeq, cond_true] at hmv
    exact mv_sound X hR (fun hR' => look_sound X K hR') hs (fun w hw => inr (hcod w hw)) (un p0 hp0).1 hmv k' hk ⟨hlR, hmin.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcard := hs.rep.card
    have hnd := (or_false' X (un2 p hpM)).1
    obtain ⟨z', r, hf, hst, hmem⟩ := nodeS_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1.toZ0 hyk) hbi hl1.toZ0 hH (fun h xs hp wa wc hwa hwc hax hcy hxs => by
      subst hxs
      have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
      have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
      exact pairs_any hp (fs_mem (mem_map_of_mem hwa) har) (fs_mem (mem_map_of_mem hwc) hcr)
        (fun e => hbi.1 (by rw [← hax, ← hcy]; exact congrArg PEqualNP.Outside.L_meta_90511.Source.X.s e))) hnd
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx => ?_)
      have hx' := hbi.sub.2.2 hx
      simp only [mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact inl (inl hne)
      · exact inl (inr hx')
    have hmaxr : max0 r ≤ op d a b := max0_le fun w hw hr0 => by
      rcases hmem w hw with ⟨e1, _⟩ | hwv
      · omega
      · have hle : w.s ≤ max0 v := max0_mem_le hwv hr0
        omega
    refine look1_sound X hR hR2 (K := K) K _ _ _ _ _ hf hst ?_ k0 (by omega) (hl1.mono hmaxr) ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h'
      · rw [e1, e2, hfr]
      · exact hcod w h'
    · intro q u hu' hq hqt hs'
      refine hmW (q + 1) u hu' (by omega) (by omega) (.bi (d := d) (a := a) (b := b) (inl (inr hbi.sub.1)) (inl (inr hbi.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · have hx' := hbi.sub.2.2 hx
        simp only [mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact inl rfl
        · exact inr (inl (inr hx'))
      · exact inr (inr hx)

lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hmax0 : max0 v = 0)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False :=
  topC_sound_direct X hR hR2 h hs hcod hmax0 hk hl hmW (mFull_choice hR hR2 hM hl hmW)
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !beq (tz Z) 0 && !beq (tz Z) (mz Z) && Q.all (fun e => beq (land (mz e.1) (mz Z)) (mz e.1) &&
  !beq (tz e.1) 0 && !beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, length_map, length_map]
  refine pk_congr fun j hj => ?_
  simp only [getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (beq w'.s w.s)) v : Bool) true (beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [mem_cons] at hw
        rcases hw with rfl | hw
        · rw [beq_refl]; rfl
        · rw [ih hw]; cases beq x.s w.s <;> rfl
    rw [this]; cases beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, mem_append, mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact inl h
  · exact inr ⟨e, hE e he, rfl⟩
theorem imp_of_live_direct {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (M : List (ℕ × ℕ)) (hchk : ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false)
    (hchoice : (Live (RZ E Z) (mz Z) (tz Z) k t S ∧ ∃ p0 ∈ M, p0.2 = 1) ∨
      (∃ k0 d a b S1 p, p ∈ M ∧ k = k0 + 1 ∧ RZ E Z a ≠ 0 ∧ RZ E Z b ≠ 0 ∧ 0 < op d a b ∧
        Bi Z0 d a b S S1 ∧ LiveGt (RZ E Z) (op d a b) (mz Z) (tz Z) k0 t S1 ∧
        hb (if d then shiftRight p.1 MM else p.1) (add a b) = true)) : False := by
  simp only [pOk, and_eq_true, not_eq_true', all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, beq x y = false → x ≠ y := fun h e => by rw [e, beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, (NoShort.of_sol hmin).mono hCS⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, mem_append, map_cons, map_nil, mem_singleton] at hw
      rcases hw with hw | rfl
      · exact inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [mem_toFinset, mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  have hmax0 : max0 v = 0 := max0_zero fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); simp [mkW]
  refine topC_sound_direct X (RZ_R E Z) (RZ_R2 E Z) all hst hcod hmax0 (by omega) hl ?_ hchoice
  intro q u _ hq _ hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.sol.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact inl hx
  · exact inl (hSW hx)
  · exact inr hx
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  have hp' := hp
  simp only [pOk, and_eq_true, not_eq_true', all_eq_true] at hp'
  have nb : ∀ {x y : ℕ}, beq x y = false → x ≠ y := fun h e => by rw [e, beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by rintro x (hx | hx); exact hS hx; exact inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, (NoShort.of_sol hmin).mono hCS⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp'.1.1) (nb hp'.1.2) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx; rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl; exact absurd hx h0; exact absurd hx h1
  rcases hb with ⟨e, he, hle⟩ | ⟨M, hMf, hchk⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hp'.2 e he
    have h3 : mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := ⟨eq_of_beq_eq_true a, nb b, nb c⟩
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    rw [tz_sub h3.1] at hs'
    exact hI e he q' (by omega) (hs'.mono le_rfl (C_mono (Im_WZ h3.1 hSW)))
  · refine imp_of_live_direct hE hp hL hI hk hS hl hmin M hchk (mFull_choice (RZ_R E Z) (RZ_R2 E Z) hMf hl ?_)
    intro q u _ hq _ hs; rw [RZ_set] at hs
    refine hmin q hq (hs.sol.mono le_rfl ?_)
    rintro x ((hx | hx) | hx); exact inl hx; exact inl (hSW hx); exact inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  classical
  intro q hq hsol
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hkeq : k = find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, (NoShort.of_sol fun q' hq' => Nat.find_min hex (by omega)).mono (by rintro x (hx | hx); exact hS hx; exact inr hx)⟩
  exact imp_of_live hE hp hL hI (by omega) hS hl (fun q' hq' => Nat.find_min hex (by omega))
    (hb.imp id fun h => h t (lt_of_le_of_lt hm.size.2 (by omega)))
def FF : ℕ := 2 ^ (2 * MM) - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && ble e.2 15 && (Q.any (fun x => ble e.2 x.2) || okT E Q e.1 e.2 (range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, and_eq_true, or_eq_true, any_eq_true, all_eq_true, mem_range, not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => beq (land Z e.1) Z && !beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (inl rfl) (all_eq_true.1 h e he) (fun e' h' => hT e' (mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => beq p.1 t)).map Prod.snd
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
def cut0 : List (ℕ × ℕ) := []
lemma bounds0 : ∀ e ∈ cut0, Imp [] e.1 e.2 := by simp [cut0]
def face1part0 : List (ℕ × ℕ) := [(70,4), (76,4), (152,4), (304,4), (546,4), (644,4), (1153,4), (1288,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part0Test : face1part0.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part0Bound : ∀ e ∈ face1part0, Imp [] e.1 e.2 := okAll face1part0Test bounds0
def face1part1 : List (ℕ × ℕ) := [(2306,4), (2561,4), (3073,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part1Test : face1part1.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part1Bound : ∀ e ∈ face1part1, Imp [] e.1 e.2 := okAll face1part1Test bounds0
def cut1 := (face1part0 ++ (face1part1)) ++ cut0
lemma bounds1 : ∀ e ∈ cut1, Imp [] e.1 e.2 := apI (apI face1part0Bound (face1part1Bound)) bounds0
def face2part0 : List (ℕ × ℕ) := [(6,5), (12,5), (24,5), (34,5), (48,5), (66,5), (68,5), (72,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part0Test : face2part0.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part0Bound : ∀ e ∈ face2part0, Imp [] e.1 e.2 := okAll face2part0Test bounds1
def face2part1 : List (ℕ × ℕ) := [(129,5), (132,5), (136,5), (144,5), (160,4), (257,4), (258,5), (264,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part1Test : face2part1.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part1Bound : ∀ e ∈ face2part1, Imp [] e.1 e.2 := okAll face2part1Test bounds1
def face2part2 : List (ℕ × ℕ) := [(272,5), (288,5), (513,5), (514,5), (516,5), (528,4), (544,5), (640,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part2Test : face2part2.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part2Bound : ∀ e ∈ face2part2, Imp [] e.1 e.2 := okAll face2part2Test bounds1
def face2part3 : List (ℕ × ℕ) := [(1025,5), (1026,4), (1028,6), (1032,5), (1056,4), (1152,5), (1280,5), (2049,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part3Test : face2part3.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part3Bound : ∀ e ∈ face2part3, Imp [] e.1 e.2 := okAll face2part3Test bounds1
def face2part4 : List (ℕ × ℕ) := [(2050,5), (2052,6), (2056,4), (2064,4), (2304,5), (2560,5), (3072,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part4Test : face2part4.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part4Bound : ∀ e ∈ face2part4, Imp [] e.1 e.2 := okAll face2part4Test bounds1
def cut2 := (face2part0 ++ (face2part1 ++ (face2part2 ++ (face2part3 ++ (face2part4))))) ++ cut1
lemma bounds2 : ∀ e ∈ cut2, Imp [] e.1 e.2 := apI (apI face2part0Bound (apI face2part1Bound (apI face2part2Bound (apI face2part3Bound (face2part4Bound))))) bounds1
def face3part0 : List (ℕ × ℕ) := [(1024,9), (2048,9), (4,9), (2,8), (8,8), (128,8), (256,8), (512,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part0Test : face3part0.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part0Bound : ∀ e ∈ face3part0, Imp [] e.1 e.2 := okAll face3part0Test bounds2
def face3part1 : List (ℕ × ℕ) := [(16,8), (32,8), (1,7), (64,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part1Test : face3part1.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part1Bound : ∀ e ∈ face3part1, Imp [] e.1 e.2 := okAll face3part1Test bounds2
def cut3 := (face3part0 ++ (face3part1)) ++ cut2
lemma bounds3 : ∀ e ∈ cut3, Imp [] e.1 e.2 := apI (apI face3part0Bound (face3part1Bound)) bounds2
lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (ble n e)))))))))) (false) (beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v' v') (Bool.rec (motive := fun _ => List W) (frz v) v (pos s)))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (filter_sublist.map _))]
    apply card_le_card
    intro x hx
    simp only [mem_toFinset, mem_map, mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    beq (land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, mem_insert]
    constructor
    · rintro (h | h)
      · exact inl h
      · refine inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact inl h
      · rw [e1] at h; simp only [mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, mem_insert] at this; rw [h]; exact this
        · exact inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, testBit_and, sp_bit, and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨ua, pa, efa, hua⟩ := flag2_pol hr.rep ha
  obtain ⟨ub, pb, efb, hub⟩ := flag2_pol hr.rep hb
  rw [efa, efb] at h
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hAa : ∀ i, ua.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hua i hi).1).2
  have hAb : ∀ i, ub.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hub i hi).1).2
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok hAa hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok hAb hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok hAa hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok hAb hs2 y2
  obtain ⟨l1, u1, p1⟩ := hua i1 a3
  obtain ⟨l2, u2, p2⟩ := hub i2 b3
  obtain ⟨l3, u3, p3⟩ := hua j1 c3
  obtain ⟨l4, u4, p4⟩ := hub j2 d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk (pos' t) l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag2 (pos' t) l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact inr h
      · exact inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (inr rfl))
    rw [card_insert_of_notMem hf] at h1
    rw [eS, card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, insert_eq_of_mem hbU, insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [card_insert_of_notMem hf, card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (inl rfl)
    rw [card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif beq (v.length + 1) (k + 1 - t) then (bif bip (pos' t) l (wst (pos' t) l v) v [] then false else
        (bif flk (pos' t) l (wst (pos' t) l v) v star then F 0 else F 1)) else
      (bif beq (v.length + 2) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq4 then false else F 0) else
      (bif beq (v.length + 3) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq5 then false else F 0) else
      (bif beq (v.length + 4) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq6 then false else F 0) else F 0)))) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (F 0)
              (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq6))
              (beq (v.length + 4) (k + 1 - t)))
            (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq5))
            (beq (v.length + 3) (k + 1 - t)))
          (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq4))
          (beq (v.length + 2) (k + 1 - t)))
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk (pos' t) l (wst (pos' t) l v) v star)) false
          (bip (pos' t) l (wst (pos' t) l v) v [])) (beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR, bR, bR, bR, bR]
  have hchr : ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k' + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      v.Pairwise (fun a b => hit (flag2 (pos' t) l (wst (pos' t) l v) a) (flag2 (pos' t) l (wst (pos' t) l v) b) = true → f a.s ≠ f b.s) := by
    obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
      rcases Nat.eq_zero_or_pos t with h | h
      · exact inr h
      · exact inl (by simp [pos', h]))
    have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := pairwise_map.1 hs.rep.1
    exact ⟨x, f, q1, q2, hnd.imp_of_mem fun {a b} ha hb hab hh =>
      q3 a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) hab (hit_ht X hs ha hb hh)⟩
  cases h1 : beq v.length (k + 1 - t) with
  | true =>
    have h1' := eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, inl rfl⟩
  | false =>
    cases h2 : beq (v.length + 1) (k + 1 - t) with
    | true =>
      have h2' := eq_of_beq_eq_true h2
      have hbip : bip (pos' t) l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact inr h
          · exact inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk (pos' t) l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
    | false =>
      cases h3 : beq (v.length + 2) (k + 1 - t) with
      | true =>
        have h3' := eq_of_beq_eq_true h3
        obtain ⟨x, f, q1, q2, q3⟩ := hchr
        have hcl : flk (pos' t) l (wst (pos' t) l v) v clq4 = false := by
          rw [flk_eq]
          exact clq4_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
        exact ⟨0, fun F => by rw [e, h1, h2, h3, hcl]; rfl, inl rfl⟩
      | false =>
        cases h4 : beq (v.length + 3) (k + 1 - t) with
        | true =>
          have h4' := eq_of_beq_eq_true h4
          obtain ⟨x, f, q1, q2, q3⟩ := hchr
          have hcl : flk (pos' t) l (wst (pos' t) l v) v clq5 = false := by
            rw [flk_eq]
            exact clq5_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
          exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, hcl]; rfl, inl rfl⟩
        | false =>
          cases h5 : beq (v.length + 4) (k + 1 - t) with
          | true =>
            have h5' := eq_of_beq_eq_true h5
            obtain ⟨x, f, q1, q2, q3⟩ := hchr
            have hcl : flk (pos' t) l (wst (pos' t) l v) v clq6 = false := by
              rw [flk_eq]
              exact clq6_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
            exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5, hcl]; rfl, inl rfl⟩
          | false => exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5]; rfl, inl rfl⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound_mid {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply eq_of_testBit_eq; intro i
      have := hu i
      rw [testBit_xor, testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply eq_of_testBit_eq; intro i
      have := hu i
      rw [testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := card_le_card this
    rwa [card_pair hb.1] at h2
  have hpr : pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
  gate_sound_mid X hs hm hk hd hn hSe hb hl ha hc (pair_false hp d')
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [map_cons, nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, mem_insert]
    constructor
    · rintro (h | h)
      · exact inl h
      · refine inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact inl h
      · rw [e1] at h; simp only [mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, mem_insert] at this; rw [h]; exact this
        · exact inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [map_cons, nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [map_cons, mem_cons] at hx
      rw [mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (inr h1) with e | e
        · exact inl e
        · exact inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact Perm.subset hsh (by simp [hw])
      · exact Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [testBit_xor, testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [testBit_xor, testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (ble n e)))))) false (beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [mem_cons] at ha
    rcases ha with rfl | ha
    · rw [eq_false_iff.2 fun h => hq (eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : ble (v.length + 1) e = true := ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(beq w.s a.s || beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [length_cons] at hlen
    have hb1 : ble v.length e = true := ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (mem_of_mem_filter hw)⟩
end sound
lemma StOk.frz {k t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) : StOk P T l k t z (frz v) S := by
  obtain ⟨b, h1, h2, h3⟩ := hs.bud
  refine ⟨frz_rep hs.rep, frz_wok hs.wok, frz_good hs.good, b, h1, h2, ?_⟩
  rw [h3]; exact pk_congr fun j _ => by rw [frz_cnt]
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 (bif pos' s then v else frz v) (bif pos' s then v else frz v) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v' v')
      (Bool.rec (motive := fun _ => List W) (frz v) v (pos s)))) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    dsimp only [prd] at h
    cases hp : pos' s <;> simp only [hp, cond_true, cond_false] at h ⊢ <;> exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_90511.Source.X → PEqualNP.Outside.L_meta_90511.Source.X → Bool) → List PEqualNP.Outside.L_meta_90511.Source.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma gate_soundO {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hlt : thr < (opW d' a c).s)
    (hp : pair (modeF n e (midO thr f m g e (pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_midO hlt hp
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu; unfold dfc
    generalize land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢; apply eq_of_testBit_eq; intro i; have := hu i; rw [testBit_xor, testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢; apply eq_of_testBit_eq; intro i; have := hu i; rw [testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := card_le_card this; rwa [card_pair hb.1] at h2
  have hpr : pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3; have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : beq (land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4; have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2; have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3; have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1; have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma nodeO_bi {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_90511.Source.X → PEqualNP.Outside.L_meta_90511.Source.X → Bool) → List PEqualNP.Outside.L_meta_90511.Source.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO thr f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s, op_comm]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound {R : ℕ → ℕ} (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ {R' : ℕ → ℕ}, RR R' → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R' v → ∀ k' ≤ k, ¬ Min R' m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {R' : ℕ → ℕ} {v r : List W} {o : ℕ}, Cod R' v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact inl h
    · exact hv w h
  have codU : ∀ {R' : ℕ → ℕ} {v r : List W} {a : W}, Cod R' v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with h | h
    · exact inl (by rw [h]; rfl)
    · exact hv w h
  have hnoBi : ∀ {k0 : ℕ} {d : Bool} {a b : ℕ} {S1 : Finset ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → False := by
    intro k0 d a b S1 hk' hb hl
    subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (mem_map_of_mem ha) (mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg PEqualNP.Outside.L_meta_90511.Source.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · exact hnoBi rfl hb hl
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    cases t0 with
    | zero =>
      classical
      let R1 : ℕ → ℕ := fun x => if x ∈ S then 3 else 0
      have hR1 : RR R1 := by
        intro d' x y hx hy hal
        have hx' : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hy' : y ∈ S := by by_contra h'; simp [R1, h'] at hy
        simp only [Al, R1, if_pos hx', if_pos hy'] at hal
        cases d' <;> simp at hal
      have hR1_2 : ∀ d' x y, (R1 x = 0 ∨ R1 y = 0) → Al R1 d' x y := by
        intro d' x y hxy; unfold Al; rcases hxy with h | h <;> rw [h] <;> cases d' <;> simp
      have hmW1 : NoShort m T (k0 + 1) 0 (C m ({x | R1 x ≠ 0} ∪ (S1 : Set ℕ))) := by
        intro q u hu' hq hqt hsol
        refine hm.2 (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (sub_C _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
        rintro x ((hx | hx) | hx)
        · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
          exact inr (inl hxS)
        · have hsub := hu.sub.2 hx; simp only [mem_insert] at hsub
          rcases hsub with rfl | hsub
          · exact inl rfl
          · exact inr (inl hsub)
        · exact inr (inr hx)
      rcases frontR hR1_2 hl1 hmW1 with hl1' | ⟨k1, d', x, y, S1', hk1, hx, hy', ⟨hxy, V, e1, rfl, hal'⟩, hl'⟩
      · cases hl1' with
        | @bi _ _ d1 u1 u2 U1 hu12 hal1 hl2' =>
          have hfa : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
          have hor : u1 ∉ S ∨ u2 ∉ S := by
            by_contra hc; push Not at hc
            exact hR1 d1 u1 u2 (by simp [R1, hc.1]) (by simp [R1, hc.2]) hal1
          have hu1_in : u1 ∈ insert (a ^^^ m) S := hu.sub.2 (by simp)
          have hu2_in : u2 ∈ insert (a ^^^ m) S := hu.sub.2 (by simp)
          have hb1_raw : Bi R1 d1 u1 u2 (insert u1 (insert u2 U1)) (insert (op d1 u1 u2) U1) := ⟨hu12, U1, rfl, rfl, hal1⟩
          obtain ⟨c1, hb1⟩ : ∃ c1, Bi R1 d1 (a ^^^ m) c1 (insert u1 (insert u2 U1)) (insert (op d1 u1 u2) U1) := by
            rcases hor with h1 | h2
            · have eu : u1 = a ^^^ m := by simp [h1] at hu1_in; exact hu1_in
              exact ⟨u2, eu ▸ hb1_raw⟩
            · have eu : u2 = a ^^^ m := by simp [h2] at hu2_in; exact hu2_in
              exact ⟨u1, eu ▸ hb1_raw.symm⟩
          have hsF := hs.frz
          obtain ⟨wa, hwa, rfl⟩ := hsF.rep.mem.1 hu.sub.1
          have h2 := hN 0 rfl
          simp only [pos', Bool.cond_false] at h2
          obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hsF hm (by omega) (frz_len v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
          have hm1 : Min R1 m T (k0 + 1) 0 (insert u1 (insert u2 U1)) := ⟨hb1.live hl2', (hu.min hl1 hm.2).2⟩
          have hf1 := cv_ok X hst1 (hb1.live hl2') hf1
          obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
          have hf1 := (hF1 _).symm.trans hf1
          beta_reduce at hf1
          rw [cond_eq_ite] at hf1
          split_ifs at hf1 with hf2
          rw [not_eq_true] at hf2
          have hcodF : Cod R1 (frz v) := by
            intro w hw; right; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
            have hws : w0.s ∈ S := hs.rep.mem.2 ⟨w0, hw0, rfl⟩
            simp [R1, hws]
          obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl2' hy1) hb1 hl2' (fun h xs hp a c ha hc hax hcy hxs => by
            subst hxs
            exact inl (pairsP_false hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (fun e => hb1.1 (by rw [← hcy, ← e]; rfl)))) hf2
          exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl2' hm1.2)
      · have hfS : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
        obtain ⟨U, eS, eS1⟩ := hu
        have hfU : a ^^^ m ∉ U := fun h => hfS (by rw [eS]; simp [h])
        have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
        have nx : x ≠ a ^^^ m := fun e => hfS (e ▸ hxS)
        have ny : y ≠ a ^^^ m := fun e => hfS (e ▸ hyS)
        have hmV : a ^^^ m ∈ V := by
          have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1, eS1]; simp
          simp at this; rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
          ext z; by_cases hz : z = a ^^^ m
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [← eS1, e1]
            simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        have hbC : Bi R d' x y S (insert a (insert (op d' x y) (V.erase (a ^^^ m)))) := by
          refine ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal'⟩
          · rw [eS, eU]; ext z; simp only [mem_insert]; tauto
          · ext z; simp only [mem_insert]; tauto
        have hlC : Live R m T (k1 + 1) 1 (insert a (insert (op d' x y) (V.erase (a ^^^ m)))) := by
          refine .un ?_
          have : insert (a ^^^ m) (insert (op d' x y) (V.erase (a ^^^ m))) = insert (op d' x y) V := by
            rw [insert_comm, insert_erase hmV]
          rw [this]; exact hl'
        exact hnoBi (by omega) hbC hlC
    | succ t0' =>
      obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
      have h2 := hN (t0' + 1) rfl
      simp only [pos', Nat.succ_pos, decide_true, Bool.cond_true] at h2
      obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
      have hm1 := hu.min hl1 hm.2
      have hf1 := cv_ok X hst1 hl1 hf1
      obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
      have hf1 := (hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      rw [not_eq_true] at hf2
      obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
        subst hxs
        exact inl (pairsP_false hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
      exact hF hR _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    simp only [pos', Nat.succ_pos, decide_true, Bool.cond_true] at h2
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact inl (pairsQ_false hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) hcy)) hf3
    exact hF hR _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound : ∀ (fuel : ℕ) {R : ℕ → ℕ}, RR R → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro R _ k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro R hR k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR (fun hR' => ih hR') hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveGt R (max0 v) m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ), k' = k0 + 1 → R a ≠ 0 → R b ≠ 0 → max0 v < op d a b →
      Bi Z0 d a b S S1 → Live Z0 m T k0 t S1 →
      ∃ z' r, f (k - 1) t z' r = false ∧ StOk P T l (k - 1) t z' r S1 ∧ ∀ w ∈ r, (w.s = op d a b ∧ w.r = 0) ∨ w ∈ v) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
  rcases frontGt hR hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlt, hb, hl1⟩
  · exact mv_sound X hR (fun hR' => look_sound X K hR') hs (fun w hw => inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact inl (inl hne)
      · exact inl (inr hx')
    have hmaxr : max0 r ≤ op d a b := max0_le fun w hw hr0 => by
      rcases hmem w hw with ⟨e1, _⟩ | hwv
      · omega
      · have hle : w.s ≤ max0 v := max0_mem_le hwv hr0
        omega
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu' hq hqt hs'
      refine hmW (q + 1) u hu' (by omega) (by omega) (.bi (d := d) (a := a) (b := b) (inl (inr hb.sub.1)) (inl (inr hb.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact inl rfl
        · exact inr (inl (inr hx'))
      · exact inr (inr hx)
theorem look1_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1 => ?_
      subst hk'
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hcard := hs.rep.card
      exact nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs => by
        subst hxs
        have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
        have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
        exact pairs_any hp (fs_mem (mem_map_of_mem hwa) har) (fs_mem (mem_map_of_mem hwc) hcr) (fun e => hb.1 (by rw [← hax, ← hcy]; exact congrArg PEqualNP.Outside.L_meta_90511.Source.X.s e))) hy1
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (beq ph 1)) true
      (nodeS H (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairs h (fs xs))))) true (ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nodeS_bi {H : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_90511.Source.X → PEqualNP.Outside.L_meta_90511.Source.X → Bool) → List PEqualNP.Outside.L_meta_90511.Source.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hbi : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hH : hb (if d' then shiftRight H MM else H) (add x y) = true)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeS H f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeS_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X hs hm hk hd hn hSe hbi hl ha hc (pairS_false h d' hH)
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hH' : hb (if d' then shiftRight H MM else H) (add c.s a.s) = true := by
      change hb (if d' then shiftRight H MM else H) (c.s + a.s) = true
      rw [Nat.add_comm]; exact hH
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_mid X hs hm hk hd hn hSe hbi.symm hl hc ha (pairS_false h d' hH')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma topC_sound_direct (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hmax0 : max0 v = 0)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hchoice :
      (Live R m T k' t S ∧ ∃ p0 ∈ M, p0.2 = 1) ∨
      (∃ k0 d a b S1 p, p ∈ M ∧ k' = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ 0 < op d a b ∧
        Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1 ∧
        hb (if d then shiftRight p.1 MM else p.1) (add a b) = true)) : False := by
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
      (nodeS p.1 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairs h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
      (nodeS p.1 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairs h (fs xs))))) true (ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  rcases hchoice with ⟨hlR, p0, hp0, hp1⟩ | ⟨k0, d, a, b, S1, p, hpM, hk', ha, hb', hlt0, hbi, hl1, hH⟩
  · have hmv := (or_false' X (un2 p0 hp0)).2
    have hbeq : beq p0.2 1 = true := by rw [hp1]; rfl
    rw [bR, hbeq, cond_true] at hmv
    exact mv_sound X hR (fun hR' => look_sound X K hR') hs (fun w hw => inr (hcod w hw)) (un p0 hp0).1 hmv k' hk ⟨hlR, hmin.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcard := hs.rep.card
    have hnd := (or_false' X (un2 p hpM)).1
    obtain ⟨z', r, hf, hst, hmem⟩ := nodeS_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1.toZ0 hyk) hbi hl1.toZ0 hH (fun h xs hp wa wc hwa hwc hax hcy hxs => by
      subst hxs
      have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
      have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
      exact pairs_any hp (fs_mem (mem_map_of_mem hwa) har) (fs_mem (mem_map_of_mem hwc) hcr)
        (fun e => hbi.1 (by rw [← hax, ← hcy]; exact congrArg PEqualNP.Outside.L_meta_90511.Source.X.s e))) hnd
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx => ?_)
      have hx' := hbi.sub.2.2 hx
      simp only [mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact inl (inl hne)
      · exact inl (inr hx')
    have hmaxr : max0 r ≤ op d a b := max0_le fun w hw hr0 => by
      rcases hmem w hw with ⟨e1, _⟩ | hwv
      · omega
      · have hle : w.s ≤ max0 v := max0_mem_le hwv hr0
        omega
    refine look1_sound X hR hR2 (K := K) K _ _ _ _ _ hf hst ?_ k0 (by omega) (hl1.mono hmaxr) ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h'
      · rw [e1, e2, hfr]
      · exact hcod w h'
    · intro q u hu' hq hqt hs'
      refine hmW (q + 1) u hu' (by omega) (by omega) (.bi (d := d) (a := a) (b := b) (inl (inr hbi.sub.1)) (inl (inr hbi.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact inr (inl (inl hx))
      · have hx' := hbi.sub.2.2 hx
        simp only [mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact inl rfl
        · exact inr (inl (inr hx'))
      · exact inr (inr hx)

lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (hmax0 : max0 v = 0)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False :=
  topC_sound_direct X hR hR2 h hs hcod hmax0 hk hl hmW (mFull_choice hR hR2 hM hl hmW)
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumS_direct {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ))
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false)
    (hchoice : (Live (RZ [] Z) (mz Z) (tz Z) k t S ∧ ∃ p0 ∈ M, p0.2 = 1) ∨
      (∃ k0 d a b S1 p, p ∈ M ∧ k = k0 + 1 ∧ RZ [] Z a ≠ 0 ∧ RZ [] Z b ≠ 0 ∧ 0 < op d a b ∧
        Bi Z0 d a b S S1 ∧ LiveGt (RZ [] Z) (op d a b) (mz Z) (tz Z) k0 t S1 ∧
        hb (if d then shiftRight p.1 MM else p.1) (add a b) = true)) : False := by
  classical
  simp only [pOk, and_eq_true, not_eq_true', all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, beq x y = false → x ≠ y := fun h e => by rw [e, beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, lower.mono (C_mono hSW)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [mem_toFinset, mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [getD_eq_getElem?_getD,getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  have hmax0 : max0 v = 0 := max0_zero fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); simp [mkW]
  refine topC_sound_direct X (RZ_R [] Z) (RZ_R2 [] Z) all hst hcod hmax0 (by omega) hl ?_ hchoice
  intro q u hu hq hqt hs
  rw [RZ_set] at hs
  refine lower q u hu hq hqt (hs.widen ?_)
  rintro x ((hx | hx) | hx)
  · exact inl hx
  · exact inl (hSW hx)
  · exact inr hx

lemma rejectMinimumS {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  refine rejectMinimumS_direct hp hL hk hI hSW hl lower M hchk (mFull_choice (RZ_R [] Z) (RZ_R2 [] Z) hMf hl ?_)
  intro q u hu hq hqt hs; rw [RZ_set] at hs
  refine lower q u hu hq hqt (hs.widen ?_)
  rintro x ((hx | hx) | hx); exact inl hx; exact inl (hSW hx); exact inr hx
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False :=
  rejectMinimumS hp hL hk hI hSW hl (NoShort.of_sol lower) M hMf hchk

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S :=
      ⟨hl, (NoShort.of_sol fun j hj => floor j hj).mono (by rintro x (hx | hx); exact hS hx; exact inr hx)⟩
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 15) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 15) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [and_eq_true,decide_eq_true_eq,or_eq_true,not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, beq x y = false → x ≠ y := fun h e => by rw [e,beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl, (NoShort.of_sol fun j hj => floor j hj).mono (C_mono sw)⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.1 (mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [mem_singleton] at hp
      subst p
      simpa using chk

lemma addGrades {t : ℕ} {before group : List (ℕ × ℕ)}
    (lower : ∀ e ∈ group, Imp [] e.1 e.2)
    (prior : ∀ e ∈ before, HasGrade t (gradedRow t e))
    (checks : group.all (gradeTest t before) = true) :
    ∀ e ∈ group, HasGrade t (gradedRow t e) :=
  fun e he => checkedGrade (lower e he) prior (all_eq_true.1 checks e he)

lemma joinGrades {t : ℕ} {a b : List (ℕ × ℕ)}
    (h1 : ∀ e ∈ a, HasGrade t (gradedRow t e))
    (h2 : ∀ e ∈ b, HasGrade t (gradedRow t e)) :
    ∀ e ∈ a ++ b, HasGrade t (gradedRow t e) :=
  fun e he => (mem_append.1 he).elim (h1 e) (h2 e)

lemma gradeStep {z b t : ℕ} (ht : 1 ≤ t) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (hb : HasGrade t (z, b)) (hprev : HasGrade (t - 1) (z, b + 1))
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) (b + t) t S → False) :
    HasGrade t (z, b + 1) := by
  intro q u hu hq steps
  change q < b + 1 + u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  by_cases hu' : u ≤ t - 1
  · exact hprev q u hu' hq steps
  · have eu : u = t := by omega
    subst u
    by_cases hqb : q < b + t
    · exact hb q t le_rfl hqb steps
    · have eq : q = b + t := by omega
      subst q
      obtain ⟨k, v, S, hk, hv, hc, hS, hl⟩ := steps.liveCount
      by_cases hv' : v ≤ t - 1
      · exact hprev k v hv' (by omega) (hl.steps.widen hS)
      · have ev : v = t := by omega
        subst v
        by_cases hkb : k < b + t
        · exact hb k t le_rfl hkb (hl.steps.widen hS)
        · have ek : k = b + t := by omega
          subst k
          have hns : NoShort (mz z) (tz z) (b + t) t (C (mz z) (WZ [] z)) := by
            intro q' u' hu1 hq1 hqt hs'
            by_cases hlt : u' ≤ t - 1
            · exact hprev q' u' hlt (by omega) hs'
            · have : u' = t := by omega
              subst u'
              exact hb q' t le_rfl hq1 hs'
          have hm : Min Z0 (mz z) (tz z) (b + t) t S :=
            ⟨hl, hns.mono (by rintro x (hx | hx); exact hS hx; exact inr hx)⟩
          have hbd : ∀ x ∈ S, x &&& mz z = x := by
            intro x hx
            rcases hS hx with ⟨w, _, rfl⟩ | c
            · rw [Nat.and_assoc, Nat.and_self]
            · simp at c; rcases c with rfl | rfl <;> simp
          obtain ⟨ha, hb0⟩ := hm.proper (by simp only [tz, nl, Nat.and_assoc, Nat.and_self]) h0 h1 hbd
          refine no S (fun x hx => ?_) hl
          rcases hS hx with h | c
          · exact h
          · simp at c; rcases c with rfl | rfl
            · exact absurd hx ha
            · exact absurd hx hb0

noncomputable def gradeUpTest (t : ℕ) (cur : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr cur e.1
  pOk e.1 Q && (e.2 + t + 1 ≤ 15) && !BinarySearch.chk [] Q e.1 (e.2 + t) t FF 1

lemma checkedGradeUp {t : ℕ} {cur : List (ℕ × ℕ)} {e : ℕ × ℕ} (ht : 1 ≤ t)
    (hb : HasGrade t e) (hprev : HasGrade (t - 1) (e.1, e.2 + 1))
    (hcur : ∀ x ∈ cur, HasGrade t x)
    (tested : gradeUpTest t cur e = true) : HasGrade t (e.1, e.2 + 1) := by
  rcases e with ⟨z, b⟩
  let Q := pr cur z
  change pOk z Q && decide (b + t + 1 ≤ 15) && !BinarySearch.chk [] Q z (b + t) t FF 1 = true at tested
  simp only [and_eq_true, decide_eq_true_eq, not_eq_true'] at tested
  obtain ⟨⟨hp, hlim⟩, chk⟩ := tested
  have pn := hp
  simp only [pOk, and_eq_true, not_eq_true', all_eq_true] at pn
  obtain ⟨⟨p0, p1⟩, _⟩ := pn
  have nb : ∀ {x y : ℕ}, beq x y = false → x ≠ y := fun h e => by rw [e, beq_refl] at h; simp at h
  apply gradeStep ht (nb p0) (nb p1) hb hprev
  intro S sw hl
  have hns : NoShort (mz z) (tz z) (b + t) t (C (mz z) (WZ [] z)) := by
    intro q' u' hu1 hq1 hqt hs'
    by_cases hlt : u' ≤ t - 1
    · exact hprev q' u' hlt (by omega) hs'
    · have : u' = t := by omega
      subst u'
      exact hb q' t le_rfl hq1 hs'
  refine BinarySearch.rejectMinimumS (Q := Q) (L := b + t + 1) hp hlim (by omega) ?_ sw hl hns [(FF, 1)] ffull ?_
  · intro x hx
    exact hcur x (mem_of_mem_filter hx)
  · intro p hp
    simp only [mem_singleton] at hp
    subst p
    simpa using chk

lemma addGradeUp {t : ℕ} {cur group : List (ℕ × ℕ)} (ht : 1 ≤ t)
    (hb : ∀ e ∈ group, HasGrade t e)
    (hprev : ∀ e ∈ group, HasGrade (t - 1) (e.1, e.2 + 1))
    (hcur : ∀ x ∈ cur, HasGrade t x)
    (checks : group.all (gradeUpTest t cur) = true) :
    ∀ e ∈ group.map (fun x => (x.1, x.2 + 1)), HasGrade t e := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_map.1 he
  exact checkedGradeUp ht (hb x hx) (hprev x hx) hcur (all_eq_true.1 checks x hx)

lemma joinGradesRaw {t : ℕ} {a b : List (ℕ × ℕ)}
    (h1 : ∀ e ∈ a, HasGrade t e) (h2 : ∀ e ∈ b, HasGrade t e) :
    ∀ e ∈ a ++ b, HasGrade t e :=
  fun e he => (mem_append.1 he).elim (h1 e) (h2 e)

lemma subGrades {t : ℕ} {sub sup : List (ℕ × ℕ)}
    (hsup : ∀ e ∈ sup, HasGrade t e)
    (hsub : sub.all (fun e => sup.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true) :
    ∀ e ∈ sub, HasGrade t e := by
  intro e he
  have h1 := all_eq_true.1 hsub e he
  rw [any_eq_true] at h1
  obtain ⟨x, hx, h2⟩ := h1
  simp only [and_eq_true] at h2
  have e1 : x.1 = e.1 := eq_of_beq_eq_true h2.1
  have e2 : x.2 = e.2 := eq_of_beq_eq_true h2.2
  have : x = e := Prod.ext e1 e2
  exact this ▸ hsup x hx

lemma subGradesUp {t : ℕ} {sub sup : List (ℕ × ℕ)}
    (hsup : ∀ e ∈ sup, HasGrade t e)
    (hsub : sub.all (fun e => sup.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true) :
    ∀ e ∈ sub, HasGrade t (e.1, e.2 + 1) := by
  intro e he
  have h1 := all_eq_true.1 hsub e he
  rw [any_eq_true] at h1
  obtain ⟨x, hx, h2⟩ := h1
  simp only [and_eq_true] at h2
  have e1 : x.1 = e.1 := eq_of_beq_eq_true h2.1
  have e2 : e.2 + 1 ≤ x.2 := Nat.le_of_ble_eq_true h2.2
  intro q u hu hq st
  exact hsup x hx q u hu (by change q < x.2 + u; change q < e.2 + 1 + u at hq; omega) (by rwa [e1])
def symIdx (p : List ℕ) (i : ℕ) : ℕ :=
  if i < NN then p.getD i 0 else if i < 2 * NN then p.getD (i - NN) 0 + NN else i

def mapHalf (x off : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: t => lor (Nat.shiftLeft (mapHalf x off t) 1) (if x.testBit (i + off) then 1 else 0)

lemma mapHalf_testBit (x off : ℕ) (p : List ℕ) (k : ℕ) :
    (mapHalf x off p).testBit k = (decide (k < p.length) && x.testBit (p.getD k 0 + off)) := by
  induction p generalizing k with
  | nil => simp [mapHalf]
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [mapHalf, no, testBit_or, Nat.testBit_shiftLeft, length_cons, List.getD_cons_zero, Nat.zero_lt_succ, decide_true, Bool.true_and]
      cases x.testBit (a + off) <;> simp
    | succ k =>
      simp only [mapHalf, no, testBit_or, Nat.testBit_shiftLeft, length_cons, List.getD_cons_succ, Nat.succ_lt_succ_iff]
      have h1 : 1 ≤ k + 1 := by omega
      cases x.testBit (a + off) with
      | false => simp [h1, ih]
      | true =>
        have h1b : (1 : ℕ).testBit (k + 1) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1))
        simp [h1, h1b, ih]

def mapBits (p : List ℕ) (x : ℕ) : ℕ :=
  lor (mapHalf x 0 p) (Nat.shiftLeft (mapHalf x NN p) NN)

lemma mapBits_testBit {p : List ℕ} (hp : p.length = NN) (x i : ℕ) :
    (mapBits p x).testBit i = (decide (i < 2 * NN) && x.testBit (symIdx p i)) := by
  unfold mapBits
  rw [no, testBit_or, show Nat.shiftLeft (mapHalf x NN p) NN = (mapHalf x NN p) <<< NN from rfl,
    Nat.testBit_shiftLeft, mapHalf_testBit, mapHalf_testBit, hp]
  by_cases h1 : i < NN
  · have h2 : i < 2 * NN := by omega
    have h3 : ¬ (NN ≤ i) := by omega
    simp [symIdx, h1, h2, h3]
  · by_cases h2 : i < 2 * NN
    · have h3 : NN ≤ i := by omega
      have h4 : i - NN < NN := by omega
      simp [symIdx, h1, h2, h3, h4]
    · have h4 : ¬ (i - NN < NN) := by omega
      simp [h1, h2, h4]

lemma mapBits_and {p : List ℕ} (hp : p.length = NN) (x y : ℕ) : mapBits p (x &&& y) = mapBits p x &&& mapBits p y := by
  apply eq_of_testBit_eq; intro i; simp only [testBit_and, mapBits_testBit hp]; cases decide (i < 2 * NN) <;> simp

lemma mapBits_or {p : List ℕ} (hp : p.length = NN) (x y : ℕ) : mapBits p (x ||| y) = mapBits p x ||| mapBits p y := by
  apply eq_of_testBit_eq; intro i; simp only [testBit_or, mapBits_testBit hp]; cases decide (i < 2 * NN) <;> simp

lemma mapBits_op {p : List ℕ} (hp : p.length = NN) (d : Bool) (x y : ℕ) : mapBits p (op d x y) = op d (mapBits p x) (mapBits p y) := by
  cases d with
  | false => exact mapBits_and hp x y
  | true => exact mapBits_or hp x y

lemma mapBits_xor {p : List ℕ} (hp : p.length = NN) (x y : ℕ) : mapBits p (x ^^^ y) = mapBits p x ^^^ mapBits p y := by
  apply eq_of_testBit_eq; intro i; simp only [testBit_xor, mapBits_testBit hp]; cases decide (i < 2 * NN) <;> simp

def symBijOk (p q : List ℕ) : Bool :=
  beq p.length NN && beq q.length NN &&
  (range NN).all (fun i =>
    let pi := p.getD i 0
    let qi := q.getD i 0
    decide (pi < NN) && decide (qi < NN) &&
    beq (q.getD pi 0) i && beq (p.getD qi 0) i)

def rawW : List ℕ := rawP.map (fun w => w &&& mz 0)

def symOk (p q : List ℕ) : Bool :=
  decide (mz 0 < 2 ^ (2 * NN)) &&
  symBijOk p q &&
  beq (mapBits p (mz 0)) (mz 0) &&
  beq (mapBits p (tz 0)) (tz 0) &&
  rawW.all (fun a => let ma := mapBits p a; rawW.any (fun b => beq ma b))

lemma symBijOk_inv {p q : List ℕ} (h : symBijOk p q = true) {i : ℕ} (hi : i < 2 * NN) :
    symIdx p i < 2 * NN ∧ symIdx q (symIdx p i) = i := by
  simp only [symBijOk, and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at h
  obtain ⟨⟨_, _⟩, hall⟩ := h
  by_cases h1 : i < NN
  · obtain ⟨⟨⟨hp, _⟩, hqp⟩, _⟩ := hall i h1
    have eq1 : q.getD (p.getD i 0) 0 = i := eq_of_beq_eq_true hqp
    simp only [symIdx, h1, ite_true, hp]
    exact ⟨by omega, eq1⟩
  · have h2 : i - NN < NN := by omega
    obtain ⟨⟨⟨hp, _⟩, hqp⟩, _⟩ := hall (i - NN) h2
    have eq1 : q.getD (p.getD (i - NN) 0) 0 = i - NN := eq_of_beq_eq_true hqp
    have hn1 : ¬ (p.getD (i - NN) 0 + NN < NN) := by omega
    have hlt2 : p.getD (i - NN) 0 + NN < 2 * NN := by omega
    have h1p : symIdx p i = p.getD (i - NN) 0 + NN := by simp [symIdx, h1, hi]
    rw [h1p]
    refine ⟨hlt2, ?_⟩
    simp only [symIdx, hn1, ite_false, hlt2, ite_true]
    rw [show p.getD (i - NN) 0 + NN - NN = p.getD (i - NN) 0 by omega, eq1]
    omega

lemma symOk_spec {p q : List ℕ} (h : symOk p q = true) :
    p.length = NN ∧ q.length = NN ∧
    mz 0 < 2 ^ (2 * NN) ∧
    (∀ x, x &&& mz 0 = x → mapBits q (mapBits p x) = x) ∧
    mapBits p (mz 0) = mz 0 ∧
    mapBits p (tz 0) = tz 0 ∧
    (∀ x ∈ WZ [] 0, mapBits p x ∈ WZ [] 0) := by
  simp only [symOk, and_eq_true, decide_eq_true_eq, all_eq_true, any_eq_true] at h
  obtain ⟨⟨⟨⟨hlt, hbij⟩, hmz⟩, htz⟩, hraw⟩ := h
  have hbij' := hbij
  simp only [symBijOk, and_eq_true] at hbij'
  have hpL : p.length = NN := eq_of_beq_eq_true hbij'.1.1
  have hqL : q.length = NN := eq_of_beq_eq_true hbij'.1.2
  refine ⟨hpL, hqL, hlt, ?_, eq_of_beq_eq_true hmz, eq_of_beq_eq_true htz, ?_⟩
  · intro x hx
    have hxlt : x < 2 ^ (2 * NN) := lt_of_le_of_lt (hx ▸ Nat.and_le_right) hlt
    apply eq_of_testBit_eq; intro i; rw [mapBits_testBit hqL]
    by_cases hi : i < 2 * NN
    · simp only [hi, decide_true, Bool.true_and]
      have hsym_q : symBijOk q p = true := by
        simp only [symBijOk, and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at hbij ⊢
        obtain ⟨⟨hp, hq⟩, hall⟩ := hbij
        refine ⟨⟨hq, hp⟩, fun j hj => ?_⟩
        obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hall j hj
        exact ⟨⟨⟨b, a⟩, d⟩, c⟩
      obtain ⟨hqi, hpq⟩ := symBijOk_inv hsym_q hi
      rw [mapBits_testBit hpL, decide_eq_true hqi, Bool.true_and, hpq]
    · have hxf : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, hxf]
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [rawL, map_nil, List.append_nil] at hw
    have haW : w &&& mz 0 ∈ rawW := mem_map.2 ⟨w, hw, rfl⟩
    obtain ⟨b, hbW, heq⟩ := hraw (w &&& mz 0) haW
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hbW
    exact ⟨w', by simp [rawL, hw'], eq_of_beq_eq_true heq⟩

lemma Live.mapBits_ok {p q : List ℕ} (h : symOk p q = true) {k t : ℕ} {S : Finset ℕ}
    (hbd : ∀ x ∈ S, x &&& mz 0 = x) (hl : Live Z0 (mz 0) (tz 0) k t S) :
    Live Z0 (mz 0) (tz 0) k t (S.image (mapBits p)) := by
  obtain ⟨hpL, _, _, hinj, hmz, htz, _⟩ := symOk_spec h
  induction hl with
  | stop => rw [Finset.image_singleton, htz]; exact .stop
  | @un k t a U hl ih =>
    have ha : a &&& mz 0 = a := hbd a (by simp)
    have hbd' : ∀ x ∈ insert (a ^^^ mz 0) U, x &&& mz 0 = x := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | hx
      · apply eq_of_testBit_eq; intro i
        have ea := congrArg (fun n => n.testBit i) ha
        simp only [testBit_and, testBit_xor] at ea ⊢
        cases h1 : a.testBit i <;> cases h2 : (mz 0).testBit i <;> simp_all
      · exact hbd x (by simp [hx])
    rw [image_insert]
    refine .un ?_
    have e := ih hbd'
    rw [image_insert, mapBits_xor hpL, hmz] at e; exact e
  | @bi k t d a b U hab _ hl ih =>
    have ha : a &&& mz 0 = a := hbd a (by simp)
    have hb : b &&& mz 0 = b := hbd b (by simp)
    have hab' : mapBits p a ≠ mapBits p b := fun e => hab (by rw [← hinj a ha, ← hinj b hb, e])
    have hbd' : ∀ x ∈ insert (op d a b) U, x &&& mz 0 = x := by
      intro x hx; simp only [mem_insert] at hx
      rcases hx with rfl | hx
      · cases d <;> (apply eq_of_testBit_eq; intro i; have ea := congrArg (fun n => n.testBit i) ha; have eb := congrArg (fun n => n.testBit i) hb; simp only [op, testBit_and, testBit_or] at ea eb ⊢; cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> cases h3 : (mz 0).testBit i <;> simp_all)
      · exact hbd x (by simp [hx])
    rw [image_insert, image_insert]
    refine .bi (d := d) hab' (al0 _ _ _) ?_
    have e := ih hbd'
    rw [image_insert, mapBits_op hpL] at e; exact e

def HasOrig (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) (g : ℕ) : Prop :=
  ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ 0 < op d a b ∧ op d a b = g ∧
    Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1

lemma hasOrig_of_bi {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    {m T k0 t : ℕ} {d0 : Bool} {a b : ℕ} {S S1 : Finset ℕ}
    (ha : R a ≠ 0) (hb : R b ≠ 0) (hbi : Bi Z0 d0 a b S S1) (hl1 : Live Z0 m T k0 t S1)
    (hm : NoShort m T (k0 + 1) t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    ∃ g' ≤ op d0 a b, HasOrig R m T (k0 + 1) t S g' := by
  obtain ⟨hab, U, rfl, rfl, _⟩ := hbi
  have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
  have hfr : op d0 a b ∉ C m ({x | R x ≠ 0} ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
    intro hg; apply hm k0 t le_rfl (by omega) (by omega)
    refine hl1.steps.widen fun x hx => ?_
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
    rcases hx with rfl | hx; exact hg; exact inl (inr (by simp [hx]))
  have hpos : 0 < op d0 a b := by
    by_contra h0; have e0 : op d0 a b = 0 := by omega
    exact hfr (by rw [e0]; simp [C])
  have hfU : op d0 a b ∉ U := fun h => hfr (inl (inr (by simp [h])))
  have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (inl (inl h))
  have hm' : NoShort m T k0 t (C m ({x | R x ≠ 0} ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
    intro q u hu hq hqt hs
    refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (inl (inr (by simp))) (inl (inr (by simp))) (hs.widen ?_))
    rintro x ((hx | hx) | hx)
    · exact inr (inl (inl hx))
    · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx
      rcases hx with rfl | hx; exact inl rfl; exact inr (inl (inr (by simp [hx])))
    · exact inr (inr hx)
  have hl1gt : LiveGt R 0 m T k0 t (insert (op d0 a b) U) := hl1.toGt0 (hm'.mono (C_mono Set.subset_union_right))
  rcases frontGt hR hR2 hl1gt hm' with h | ⟨k1, d, x, y, S2, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl2⟩
  · exact ⟨op d0 a b, le_rfl, k0, d0, a, b, insert (op d0 a b) U, rfl, ha, hb, hpos, rfl, hb0, h.toGt hR⟩
  · have hne_o : op d x y ≠ op d0 a b := by
      intro e
      have hb1 : Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V) := ⟨hxy, V, e1, rfl, hal'⟩
      exact hb1.fresh hl2.toZ0 (hm'.mono (C_mono Set.subset_union_right)) (sub_C _ _ (by rw [e]; simp))
    rcases lt_or_gt_of_ne hne_o with hlt | hgt
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z; by_cases hz : z = o
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [mem_insert, hz, false_or, mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢; exact this
      refine ⟨op d x y, le_of_lt hlt, k1 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1, rfl,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [mem_insert]; constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [mem_insert]; constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi (d := d0) hab (inr hlt) ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by rw [insert_comm, ← ho, insert_erase hmV]
        rw [this]; exact hl2
    · refine ⟨op d0 a b, le_rfl, k1 + 1, d0, a, b, insert (op d0 a b) U, rfl, ha, hb, hpos, rfl, hb0, ?_⟩
      rw [e1]; exact .bi (d := d) hxy (inr hgt) (hl2.mono (le_of_lt hgt))

def isOrbitMin (syms : List (List ℕ × List ℕ)) (g : ℕ) : Bool :=
  syms.all (fun pq => decide (g ≤ mapBits pq.1 g))

def hSymOk (syms : List (List ℕ × List ℕ)) (H : ℕ) : Bool :=
  rawW.all (fun a => rawW.all (fun b =>
    beq a b ||
    ((!isOrbitMin syms (a &&& b) || hb H (a + b)) &&
     (!isOrbitMin syms (a ||| b) || hb (shiftRight H MM) (a + b)))))

def mFullMask (H : ℕ) (M : List (ℕ × ℕ)) : Bool :=
  M.any (fun p => beq p.2 1) &&
  (range MM).all (fun r =>
    (!hb H r || M.any (fun p => hb p.1 r)) &&
    (!hb (shiftRight H MM) r || M.any (fun p => hb (shiftRight p.1 MM) r)))

lemma sym_choose {syms : List (List ℕ × List ℕ)} {H : ℕ} {M : List (ℕ × ℕ)} {k t : ℕ} {S : Finset ℕ}
    (hSyk : syms.all (fun pq => symOk pq.1 pq.2) = true)
    (hH : hSymOk syms H = true)
    (hMs : mFullMask H M = true)
    (hSW : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k t S)
    (lower : NoShort (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0))) :
    ∃ (S' : Finset ℕ), (S' : Set ℕ) ⊆ WZ [] 0 ∧ ∃ (hl' : Live Z0 (mz 0) (tz 0) k t S'),
      (Live (RZ [] 0) (mz 0) (tz 0) k t S' ∧ ∃ p0 ∈ M, p0.2 = 1) ∨
      (∃ k0 d a b S1 p, p ∈ M ∧ k = k0 + 1 ∧ RZ [] 0 a ≠ 0 ∧ RZ [] 0 b ≠ 0 ∧ 0 < op d a b ∧
        Bi Z0 d a b S' S1 ∧ LiveGt (RZ [] 0) (op d a b) (mz 0) (tz 0) k0 t S1 ∧
        hb (if d then shiftRight p.1 MM else p.1) (add a b) = true) := by
  classical
  simp only [mFullMask, and_eq_true, any_eq_true, all_eq_true, mem_range] at hMs
  obtain ⟨⟨p0, hp0M, hp0eq⟩, hMbits⟩ := hMs
  have hp01 : p0.2 = 1 := eq_of_beq_eq_true hp0eq
  simp only [hSymOk, all_eq_true] at hH
  let P : ℕ → Prop := fun g =>
    ∃ S' : Finset ℕ, (S' : Set ℕ) ⊆ WZ [] 0 ∧ Live Z0 (mz 0) (tz 0) k t S' ∧ HasOrig (RZ [] 0) (mz 0) (tz 0) k t S' g
  by_cases hP : ∃ g, P g
  · set gstar := find hP
    obtain ⟨Sstar, hSWs, hls, k0, d, a, b, S1, hk, ha, hb', hpos, hgeq, hbi, hl1⟩ := Nat.find_spec hP
    have hmin_orb : isOrbitMin syms (op d a b) = true := by
      simp only [isOrbitMin, all_eq_true, decide_eq_true_eq]
      intro pq hpq
      have hok : symOk pq.1 pq.2 = true := all_eq_true.1 hSyk pq hpq
      obtain ⟨hpL, _, _, hinj, hmz, _, hWZ⟩ := symOk_spec hok
      have hbd_s : ∀ x ∈ Sstar, x &&& mz 0 = x := by
        intro x hx; obtain ⟨w, _, rfl⟩ := hSWs hx; rw [Nat.and_assoc, Nat.and_self]
      have ha_bd : a &&& mz 0 = a := hbd_s a hbi.sub.1
      have hb_bd : b &&& mz 0 = b := hbd_s b hbi.sub.2.1
      have hbd1 : ∀ x ∈ S1, x &&& mz 0 = x := by
        intro x hx
        have := hbi.sub.2.2 hx; simp only [mem_insert] at this
        rcases this with rfl | hx
        · cases d <;> (apply eq_of_testBit_eq; intro i; have ea := congrArg (fun n => n.testBit i) ha_bd; have eb := congrArg (fun n => n.testBit i) hb_bd; simp only [op, testBit_and, testBit_or] at ea eb ⊢; cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> cases h3 : (mz 0).testBit i <;> simp_all)
        · exact hbd_s x hx
      have hSW' : ((Sstar.image (mapBits pq.1) : Finset ℕ) : Set ℕ) ⊆ WZ [] 0 := by
        intro x hx; simp only [Finset.coe_image, Set.mem_image, mem_coe] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact hWZ y (hSWs hy)
      have ha' : RZ [] 0 (mapBits pq.1 a) ≠ 0 := by rw [RZ, if_pos (hWZ a (hSWs hbi.sub.1))]; decide
      have hb'' : RZ [] 0 (mapBits pq.1 b) ≠ 0 := by rw [RZ, if_pos (hWZ b (hSWs hbi.sub.2.1))]; decide
      have hbi' : Bi Z0 d (mapBits pq.1 a) (mapBits pq.1 b) (Sstar.image (mapBits pq.1)) (S1.image (mapBits pq.1)) := by
        obtain ⟨hab, U, e1, e2, _⟩ := hbi
        refine ⟨fun e => hab (by rw [← hinj a ha_bd, ← hinj b hb_bd, e]), U.image (mapBits pq.1), ?_, ?_, al0 _ _ _⟩
        · rw [e1, image_insert, image_insert]
        · rw [e2, image_insert, mapBits_op hpL]
      have hl1' : Live Z0 (mz 0) (tz 0) k0 t (S1.image (mapBits pq.1)) := hl1.toZ0.mapBits_ok hok hbd1
      have hm' : NoShort (mz 0) (tz 0) (k0 + 1) t (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ ((Sstar.image (mapBits pq.1) : Finset ℕ) : Set ℕ))) := by
        intro q u hu hq hqt hs'
        rw [RZ_set] at hs'
        refine lower q u hu (by omega) (by omega) (hs'.widen ?_)
        rintro x ((hx | hx) | hx); exact inl hx; exact inl (hSW' hx); exact inr hx
      obtain ⟨g', hle', horg'⟩ := hasOrig_of_bi (RZ_R [] 0) (RZ_R2 [] 0) ha' hb'' hbi' hl1' hm'
      have hlive' : Live Z0 (mz 0) (tz 0) k t (Sstar.image (mapBits pq.1)) := by
        subst hk; obtain ⟨hab', U', e1', e2', hal'⟩ := hbi'; rw [e1']; exact .bi hab' hal' (e2' ▸ hl1')
      have hPg' : P g' := ⟨Sstar.image (mapBits pq.1), hSW', hlive', hk ▸ horg'⟩
      have hge : gstar ≤ g' := Nat.find_min' hP hPg'
      rw [← mapBits_op hpL, hgeq] at hle'
      rw [hgeq]
      exact le_trans hge hle'
    have haW : a ∈ rawW := by
      obtain ⟨w, hw, rfl⟩ := hSWs hbi.sub.1; simp only [rawL, map_nil, List.append_nil] at hw; exact mem_map.2 ⟨w, hw, rfl⟩
    have hbW : b ∈ rawW := by
      obtain ⟨w, hw, rfl⟩ := hSWs hbi.sub.2.1; simp only [rawL, map_nil, List.append_nil] at hw; exact mem_map.2 ⟨w, hw, rfl⟩
    have hpair := hH a haW b hbW
    have hne : beq a b = false := eq_false_iff.2 fun e => hbi.1 (eq_of_beq_eq_true e)
    simp only [hne, Bool.false_or, and_eq_true, or_eq_true, not_eq_true'] at hpair
    have hr := hMbits ((a + b) % MM) (Nat.mod_lt _ (by decide))
    simp only [and_eq_true, or_eq_true, not_eq_true', any_eq_true] at hr
    cases d with
    | false =>
      have hmin' : isOrbitMin syms (a &&& b) = true := hmin_orb
      rcases hpair.1 with hfalse | hHb
      · rw [hmin'] at hfalse; simp at hfalse
      · rw [hb_mod] at hHb
        rcases hr.1 with hfalse | ⟨p, hpM, hpb⟩
        · rw [hHb] at hfalse; simp at hfalse
        · rw [← hb_mod] at hpb
          exact ⟨Sstar, hSWs, hls, inr ⟨k0, false, a, b, S1, p, hpM, hk, ha, hb', hpos, hbi, hl1, hpb⟩⟩
    | true =>
      have hmin' : isOrbitMin syms (a ||| b) = true := hmin_orb
      rcases hpair.2 with hfalse | hHb
      · rw [hmin'] at hfalse; simp at hfalse
      · rw [hb_mod] at hHb
        rcases hr.2 with hfalse | ⟨p, hpM, hpb⟩
        · rw [hHb] at hfalse; simp at hfalse
        · rw [← hb_mod] at hpb
          exact ⟨Sstar, hSWs, hls, inr ⟨k0, true, a, b, S1, p, hpM, hk, ha, hb', hpos, hbi, hl1, hpb⟩⟩
  · have hmW : NoShort (mz 0) (tz 0) k t (C (mz 0) ({x | RZ [] 0 x ≠ 0} ∪ (S : Set ℕ))) := by
      intro q u hu hq hqt hs'
      rw [RZ_set] at hs'
      refine lower q u hu hq hqt (hs'.widen ?_)
      rintro x ((hx | hx) | hx); exact inl hx; exact inl (hSW hx); exact inr hx
    have hlgt : LiveGt (RZ [] 0) 0 (mz 0) (tz 0) k t S := hl.toGt0 (hmW.mono (C_mono Set.subset_union_right))
    rcases frontGt (RZ_R [] 0) (RZ_R2 [] 0) hlgt hmW with hlR | ⟨k0, d, a, b, S1, hk, ha, hb', hpos, hbi, hl1⟩
    · exact ⟨S, hSW, hl, inl ⟨hlR, p0, hp0M, hp01⟩⟩
    · exact absurd ⟨op d a b, S, hSW, hl, k0, d, a, b, S1, hk, ha, hb', hpos, rfl, hbi, hl1⟩ hP

theorem imp_of_live_sym {Q : List (ℕ × ℕ)} {L k t : ℕ} {S : Finset ℕ} {syms : List (List ℕ × List ℕ)} {H : ℕ}
    (hp : pOk 0 Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp [] e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0)) (hl : Live Z0 (mz 0) (tz 0) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
    (hSyk : syms.all (fun pq => symOk pq.1 pq.2) = true) (hH : hSymOk syms H = true)
    (M : List (ℕ × ℕ)) (hMs : mFullMask H M = true)
    (hchk : ∀ p ∈ M, chk [] Q 0 (L - 1) t p.1 p.2 = false) : False := by
  have hp' := hp
  simp only [pOk, and_eq_true, not_eq_true', all_eq_true] at hp'
  have nb : ∀ {x y : ℕ}, beq x y = false → x ≠ y := fun h e => by rw [e, beq_refl] at h; simp at h
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hCS : C (mz 0) (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0) := by rintro x (hx | hx); exact hS hx; exact inr hx
  have hm : Min Z0 (mz 0) (tz 0) k t S := ⟨hl, (NoShort.of_sol hmin).mono hCS⟩
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp'.1.1) (nb hp'.1.2) hbd
  have hSW : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx; rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl; exact absurd hx h0; exact absurd hx h1
  obtain ⟨S', hSW', hl', hchoice⟩ := sym_choose hSyk hH hMs hSW hl (NoShort.of_sol hmin)
  exact imp_of_live_direct (E := []) (inl rfl) hp hL hI hk (fun x hx => inl (hSW' hx)) hl' hmin M hchk hchoice

def okPMask (H : ℕ) (T : List (ℕ × ℕ)) (L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool :=
  pOk 0 (pr T 0) && ble L 15 && (range L).all (fun t => mFullMask H (selT M t))

lemma imp_run_sym {syms : List (List ℕ × List ℕ)} {H : ℕ} {T : List (ℕ × ℕ)} {L : ℕ} (M : List (ℕ × ℕ × ℕ))
    (hSyk : syms.all (fun pq => symOk pq.1 pq.2) = true) (hH : hSymOk syms H = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okPMask H T L M = true)
    (h : M.all (okS T 0 (L - 1)) = true) : Imp [] 0 L := by
  classical
  simp only [okPMask, and_eq_true, all_eq_true, mem_range] at hp
  intro q hq hsol
  have hex : ∃ q, Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := ⟨q, hsol⟩
  have hqL : find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hkeq : k = find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz 0) (tz 0) k t S := ⟨hl, (NoShort.of_sol fun q' hq' => Nat.find_min hex (by omega)).mono (by rintro x (hx | hx); exact hS hx; exact inr hx)⟩
  have ht : t < L := lt_of_le_of_lt hm.size.2 (by omega)
  refine imp_of_live_sym hp.1.1 (Nat.le_of_ble_eq_true hp.1.2)
    (fun e he => hT e (mem_of_mem_filter he)) (by omega) hS hl
    (fun q' hq' => Nat.find_min hex (by omega)) hSyk hH (selT M t) (hp.2 t ht) (fun p hq' => ?_)
  simp only [selT, mem_map, mem_filter] at hq'
  obtain ⟨q0, ⟨hq1, hq2⟩, rfl⟩ := hq'
  have h1 := all_eq_true.1 h q0 hq1
  have h2 : q0.1 = t := eq_of_beq_eq_true hq2
  simp only [okS, not_eq_true'] at h1
  rw [← h2]; exact h1

lemma rejectMinimumSym {syms : List (List ℕ × List ℕ)} {H : ℕ} {Q : List (ℕ × ℕ)} {L k t : ℕ} {S : Finset ℕ}
    (hp : pOk 0 Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))
    (hSW : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0)))
    (hSyk : syms.all (fun pq => symOk pq.1 pq.2) = true) (hH : hSymOk syms H = true)
    (M : List (ℕ × ℕ)) (hMs : mFullMask H M = true)
    (hchk : ∀ p ∈ M, BinarySearch.chk [] Q 0 (L - 1) t p.1 p.2 = false) : False := by
  obtain ⟨S', hSW', hl', hchoice⟩ := sym_choose hSyk hH hMs hSW hl (NoShort.of_sol lower)
  exact BinarySearch.rejectMinimumS_direct hp hL hk hI hSW' hl' (NoShort.of_sol lower) M hchk hchoice

abbrev Runner := ℕ → ℕ → ℕ → List W → Bool
def keyW (w : W) : ℕ × ℕ × ℕ × ℕ × ℕ := (w.s,w.a,w.b,w.c,w.r)
def fromW (p : ℕ × ℕ × ℕ × ℕ × ℕ) : W := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
lemma mapKey (v : List W) : (v.map keyW).map fromW = v := by
  induction v with
  | nil => rfl
  | cons w t ih =>
    cases w
    simp only [map_cons, ih] <;> rfl
def cutAt (F : Runner) (K T Z : ℕ) (V : List W) : Runner := fun k t z v =>
  if k = K ∧ t = T ∧ z = Z ∧ v.map keyW = V.map keyW then false else F k t z v
lemma cutAt_eq {F : Runner} {K T Z : ℕ} {V : List W} (h : F K T Z V = false) : cutAt F K T Z V = F := by
  funext k t z v
  unfold cutAt
  split
  · next eqn =>
      obtain ⟨rfl,rfl,rfl,hv⟩ := eqn
      have eqv := congrArg (List.map fromW) hv
      rw [mapKey,mapKey] at eqv
      subst v
      exact h.symm
  · rfl
noncomputable def topCached (p q : Runner) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv p l m g k t z v y) (beq ph 1)) true
      (nodeS H (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairs h (fs xs))))) true (ble v.length 1)
noncomputable def startCached (p0 q0 : Runner) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topCached p0 q0 l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rootCached (p0 q0 : Runner) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startCached p0 q0 l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rootCached_self (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    rootCached (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K)
      (look1 (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K K) E Q Z K t H ph =
      chk E Q Z K t H ph := by
  unfold rootCached chk
  simp only [frc_eq, st_eq] <;> rfl
namespace BinarySearch
noncomputable def topCached (p q : Runner) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv p l m g k t z v y) (beq ph 1)) true
      (nodeS H (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairs h (fs xs))))) true (ble v.length 1)
noncomputable def startCached (p0 q0 : Runner) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topCached p0 q0 l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rootCached (p0 q0 : Runner) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startCached p0 q0 l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rootCached_self (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    rootCached (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K)
      (look1 (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K K) E Q Z K t H ph =
      chk E Q Z K t H ph := by
  unfold rootCached chk
  simp only [frc_eq, st_eq] <;> rfl
end BinarySearch

def csig0 : ℕ := 0x1fff00000000fffdfff4000001fff60000000003bfff5c038002a69200232269a72613122626426c669b182686534e269c4d240000000000000000ebfb17f55fc6efebbfa9dfc26affb4bfe97fd4dd6ffae6dd5fddffd00400036dfffa0001fffb5fffb7ffedfffafffdfffbfffff88ff88ff88ff88
def csig1 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 4 0 &&& mz 0)
def csig2 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 1 0 &&& mz 0)
def csig3 : ℕ := (rawP.getD 2 0 &&& mz 0) ||| (rawP.getD 4 0 &&& mz 0)
def csig4 : ℕ := (rawP.getD 3 0 &&& mz 0) &&& (rawP.getD 5 0 &&& mz 0)
def csig5 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 2 0 &&& mz 0)
def csig6 : ℕ := (rawP.getD 3 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig7 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 1 0 &&& mz 0)
def csig8 : ℕ := (rawP.getD 2 0 &&& mz 0) &&& (rawP.getD 3 0 &&& mz 0)
def csig9 : ℕ := 0x1fff1fff81dfff00001fff8383fff5c1b800003b00601ee2582ee4196036e4839260e7883ae41d603ae076c00000000000000007af975f5d7d3ebefafafd7c2eedf95b7ef6fc5cdebfae6ddd7c1ffd075fffb6dfffa0001fffb400037ffedfffafffdfffbfffeeaaeeaaeeaaeeaa
def csig10 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 3 0 &&& mz 0)
def csig11 : ℕ := (rawP.getD 1 0 &&& mz 0) ||| (rawP.getD 3 0 &&& mz 0)
def csig12 : ℕ := (rawP.getD 0 0 &&& mz 0) ||| (rawP.getD 3 0 &&& mz 0)
def csig13 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& (rawP.getD 4 0 &&& mz 0)
def csig14 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 5 0 &&& mz 0)
def csig15 : ℕ := (rawP.getD 0 0 &&& mz 0) &&& csig0
def csig16 : ℕ := (rawP.getD 0 0 &&& mz 0) ^^^ mz 0
def csig17 : ℕ := (rawP.getD 3 0 &&& mz 0) &&& csig16
def csig18 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& csig16
def csig19 : ℕ := 0x7ffefffa00000001fffadc000000000000000000000000011900cc9cc00418c04ce019c0019000640019000c801900320000000000000000001600ec03b011180460067016a580036006c0010098000810b000000775fff8000002fffdfff8000000000000000000000000000ff00ff00000000
def csig20 : ℕ := csig19 ^^^ mz 0
def csig21 : ℕ := csig17 ^^^ mz 0
def csig22 : ℕ := csig18 ^^^ mz 0
def csig23 : ℕ := 0xfff8fffdfff5fffaddfff0fffc000083bfff5ddbbff88fd8648bf36d8ff747fb8ff760fa763e9d0fd747ef8fdf1fbe00000000000000004e799cf773c2f9ebe7a9f3d66bd786f3e9c7c44d7afaaedd73c1ffc70400036dfffafffdfffb000030000dfffafffdfffbfffccccffffccccffff
def csig24 : ℕ := csig23 ^^^ mz 0
def csig25 : ℕ := 0x1fff7ffe0002fffdfff5fffa1dfff60001fffa3bbfff5c183ffbb7ba8e37ef6db7ef5bd6b76d4b7df6df7cb7ad5bdeb7bf6f6a0000000000000000f9b37364cd97e6cf9b2f8d80ce7b359ccf39919de772e481cd9dffd071fffb6dfff8000000035fffb7ffe00002fffdfff8000ff33ff33ff33ff33
def csig26 : ℕ := 0x1fff000000000001fff4000001fff600000000003fff5c000002229200212221a32611122224422c268b1822845146228c452000000000000000006881110444022209882884004a181484090800816300c0014401ffd00000000dfff800000000000037ffe00000000000000000f000f000f000f00
def csig27 : ℕ := 0x7ffefffa0001fff1fffaddfff0fffdfffab83fff41dbbff91bf8ee9dff259afd4dff9bff69bbb66ef59bff4df79beb37fe00000000000000005669ecd7b35399af668e7356add68773aec74549daea0e5db341ffc775fffb0c0002fffdfffb000030000dfffafffc0003fffccffccffccffccff
def csig28 : ℕ := 0xfff80001fff00000c1fff000000000803fff400380000a90408922218a2405320aa640a8262a100a9645460a881524000000000000000042410485120209092408120228940421084204414a8000191201ffc00400000c00000001fff80000300001fff8000000000000c0c0c0c0c0c0c0c
def csig29 : ℕ := (rawP.getD 1 0 &&& mz 0) &&& (rawP.getD 2 0 &&& mz 0)
def cwire30 : W := ⟨(rawP.getD 5 0 &&& mz 0), (0x840000000000000000100000004000002000001000000000108000000200000000000), (0x21080000000000421084210800000000000000000000000000000000000000000000000000020), (0x21080000840000421084210800100000004000002000001000000000108000000200000000020), (0x3)⟩
def cwire31 : W := ⟨(rawP.getD 4 0 &&& mz 0), (0x42000000080000000000000000200000100000080000000100400000010000000000), (0x20004200000000400000000042108421000000000000000000000000000000000000000000001), (0x20004200042000400080000042108421000200000100000080000000100400000010000000001), (0x3)⟩
def cwire32 : W := ⟨csig0, (0x0), (packed0), (packed0), (0x0)⟩
def cwire33 : W := ⟨(rawP.getD 3 0 &&& mz 0), (0x4000002100000004000000008000000000000008000004000800000420000000000100000), (packed0), (0x1004010802100020004000000008000084210840008000004000800000420000000800100000), (0x3)⟩
def cwire34 : W := ⟨(rawP.getD 2 0 &&& mz 0), (0x10000108000000200000000400000010000000000000200040000021000000000000400), (0x84000040000001000000040000000000000002108420000000000000000000000040000000), (0x84010040108001000200040000400000010002108420000200040000021000000040000400), (0x3)⟩
def cwire35 : W := ⟨(rawP.getD 1 0 &&& mz 0), (0x80000800008000000010000000020000000800000400000000002008001000000000008000), (0x210002000000000000002000000080000000000001084210000000000000000002000000), (0x80210802008000000010002000020080000800000401084210002008001000000002008000), (0x3)⟩
def cwire36 : W := ⟨(rawP.getD 0 0 &&& mz 0), (packed1), (packed2), (packed3), (0x3)⟩
def cwire37 : W := ⟨csig1, (0x0), (packed4), (packed4), (0x0)⟩
def cwire38 : W := ⟨csig2, (packed5), (0x0), (packed5), (0x0)⟩
def cwire39 : W := ⟨csig3, (0x0), (packed6), (packed6), (0x0)⟩
def cwire40 : W := ⟨csig4, (0x4000842100000004000000108000004000002008001004000800108420000200000100000), (0x1000000000000020000000000000000000000000000000000000000000000000000000000000), (0x1004000842100020004000000108000004000002008001004000800108420000200000100000), (0x0)⟩
def cwire41 : W := ⟨csig5, (0x0), (packed7), (packed7), (0x0)⟩
def cwire42 : W := ⟨csig6, (packed8), (0x0), (packed8), (0x0)⟩
def cwire43 : W := ⟨csig7, (0x0), (packed9), (packed9), (0x0)⟩
def cwire44 : W := ⟨csig8, (packed10), (0x0), (packed10), (0x0)⟩
def cwire45 : W := ⟨csig9, (0x0), (packed11), (packed11), (0x0)⟩
def cwire46 : W := ⟨csig10, (0x84000802108000004010000008020000000800008400004000802008421000000000108000), (0x10000000000000000000000000080000000000000000000000000000000000000000000), (0x84010802108000004010000008020080000800008400004000802008421000000000108000), (0x0)⟩
def cwire47 : W := ⟨csig11, (0x0), (packed12), (packed12), (0x0)⟩
def cwire48 : W := ⟨csig12, (0x0), (packed13), (packed13), (0x0)⟩
def cwire49 : W := ⟨csig13, (packed14), (0x0), (packed14), (0x0)⟩
def cwire50 : W := ⟨csig14, (packed15), (0x0), (packed15), (0x0)⟩
def cwire51 : W := ⟨csig15, (packed1), (0x0), (packed1), (0x0)⟩
def cwire52 : W := ⟨csig16, (packed2), (packed1), (packed3), (0x0)⟩
def cwire53 : W := ⟨csig17, (packed16), (packed17), (packed18), (0x0)⟩
def cwire54 : W := ⟨csig18, (packed19), (packed20), (packed21), (0x0)⟩
def cwire55 : W := ⟨csig19, (packed22), (packed23), (packed24), (0x0)⟩
def cwire56 : W := ⟨csig20, (packed23), (packed22), (packed24), (0x0)⟩
def cwire57 : W := ⟨csig21, (packed17), (packed16), (packed18), (0x0)⟩
def cwire58 : W := ⟨csig22, (packed20), (packed19), (packed21), (0x0)⟩
def cwire59 : W := ⟨csig23, (packed25), (packed26), (packed27), (0x0)⟩
def cwire60 : W := ⟨csig24, (packed26), (packed25), (packed27), (0x0)⟩
def cwire61 : W := ⟨csig25, (0x2000000000000000000000000000000000000004000000000000000000000000000), (0x1080010800008020000010000000020084210840000400000000002008001000000800008000), (0x1080010802008020000010000000020084210840000400004000002008001000000800008000), (0x0)⟩
def cwire62 : W := ⟨csig26, (0x84000042100001004000040008000000000002108420004000800000420000000040100000), (0x10000000000000000000000000000010000000000000000000000000000000000000000), (0x84010042100001004000040008000000010002108420004000800000420000000040100000), (0x0)⟩
def cwire63 : W := ⟨csig27, (0x800000000000000000000000000000800000000000000000000000000000000000000), (0x4210002100000004000002008000080000000008001084210800000420000000002100000), (0x4210802100000004000002008000080000800008001084210800000420000000002100000), (0x0)⟩
def cwire64 : W := ⟨csig28, (0x84000840008001000010040000020000000802108420000000002008001000000040008000), (0x10000000000000000000000000000000000000000000200000000000000000000000000), (0x84010840008001000010040000020000000802108420000200002008001000000040008000), (0x0)⟩
def cwire65 : W := ⟨(rawP.getD 5 0 &&& mz 0), (0x108000000000000000020000000800000400000200000000021000000040000000), (0x1004210000000000084210842100000000000000000000000000000000000000000000000000), (0x1004210000108000084210842100020000000800000400000200000000021000000040000000), (0x3)⟩
def cwire66 : W := ⟨(rawP.getD 4 0 &&& mz 0), (0x8400000010000000000000000040000020000010000000020080000002000000), (0x84000840000000080000000008421084200000000000000000000000000000000000000000), (0x84000840008400080010000008421084200040000020000010000000020080000002000000), (0x3)⟩
def cwire67 : W := ⟨(rawP.getD 3 0 &&& mz 0), (0x800000420000000800000001000000000000001000000800100000084000000000020), (0x200002100000004000000000000000010842108000000000000000000000000000100000), (0x200802100420004000800000001000010842108001000000800100000084000000100020), (0x3)⟩
def cwire68 : W := ⟨(rawP.getD 2 0 &&& mz 0), (0x20000000002000021000000040000000080000002000000000000040008000004200000000000), (0x10800008000000200000008000000000000000421084000000000000000000000008000), (0x20000010802008021000200040008000080000002000421084000040008000004200000008000), (0x3)⟩
def cwire69 : W := ⟨(rawP.getD 1 0 &&& mz 0), (0x10000100001000000002000000004000000100000080000000000401000200000000001), (0x42000400000000000000400000010000000000000210842000000000000000000400), (0x10042100401000000002000400004010000100000080210842000401000200000000401), (0x3)⟩
def cwire70 : W := ⟨(rawP.getD 0 0 &&& mz 0), (0x4200040000000000000000100000000200000008000004000002000000000000800000000), (0x21000000000000000000000000000000000000000108400000010000000000), (0x4200040000021000000000100000000200000008000004000002108400000010800000000), (0x3)⟩
def cwire71 : W := ⟨csig2, (packed28), (0x0), (packed28), (0x0)⟩
def cwire72 : W := ⟨csig7, (0x0), (packed29), (packed29), (0x0)⟩
def cwire73 : W := ⟨csig10, (0x10800100421000000802000001004000000100001080000800100401084200000000021), (0x2000000000000000000000000010000000000000000000000000000000000000000), (0x10802100421000000802000001004010000100001080000800100401084200000000021), (0x0)⟩
def cwire74 : W := ⟨csig5, (0x0), (packed30), (packed30), (0x0)⟩
def cwire75 : W := ⟨csig14, (packed31), (0x0), (packed31), (0x0)⟩
def cwire76 : W := ⟨csig29, (packed32), (0x0), (packed32), (0x0)⟩
def cwire77 : W := ⟨(rawP.getD 5 0 &&& mz 0), (0x200000000000084000000000000000010000000400000200000100000000010800000000), (0x2108000000000042108421080000000000000000000000000000000000000000020), (0x200002108000084000042108421080010000000400000200000100000000010800000020), (0x3)⟩
def cwire78 : W := ⟨(rawP.getD 4 0 &&& mz 0), (0x10000000000004200000008000000000000000020000010000008000000010040000000), (0x2000420000000040000000004210842100000000000000000000000000000000001), (0x10002000420004200040008000004210842100020000010000008000000010040000001), (0x3)⟩
def cwire79 : W := ⟨(rawP.getD 3 0 &&& mz 0), (0x800000400000210000000400000000800000000000000800000400080000042000000), (0x1000000000100001080000002000000000000000008421084000000000000000000000000000), (0x1000000800100401080210002000400000000800008421084000800000400080000042000000), (0x3)⟩
def cwire80 : W := ⟨(rawP.getD 2 0 &&& mz 0), (0x20000000000000001000010800000020000000040000001000000000000020004000002100000), (0x80000000008400004000000100000004000000000000000210842000000000000000000000), (0x20080000000008401004010800100020004000040000001000210842000020004000002100000), (0x3)⟩
def cwire81 : W := ⟨(rawP.getD 1 0 &&& mz 0), (0x40008000080000800000001000000002000000080000040000000000200800100000), (0x4000000000021000200000000000000200000008000000000000108421000000000000000), (0x4000040008021080200800000001000200002008000080000040108421000200800100000), (0x3)⟩
def cwire82 : W := ⟨(rawP.getD 0 0 &&& mz 0), (0x2100020000000000000000080000000100000004000002000001000000000000400), (0x10800000000000000000000000000000000000000084200000008000), (0x2100020000010800000000080000000100000004000002000001084200000008400), (0x3)⟩
def cwire83 : W := ⟨csig2, (packed33), (0x0), (packed33), (0x0)⟩

def symP0 : List ℕ := [0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,32,33,40,41,36,37,44,45,34,35,42,43,38,39,46,47,16,17,24,25,20,21,28,29,18,19,26,27,22,23,30,31,48,49,56,57,52,53,60,61,50,51,58,59,54,55,62,63,79,81,80,83,82,87,89,88,84,86,85,92,91,90,78,64,66,65,68,67,72,74,73,69,71,70,77,76,75,93,94,98,96,97,95,102,104,103,99,101,100,107,106,105,108,109,110,199,200,201,205,207,206,209,208,202,204,203,212,211,210,125,217,218,128,167,168,169,173,175,177,174,176,170,172,171,180,179,178,143,214,215,146,182,184,183,189,190,192,188,191,185,187,186,195,194,193,161,197,163,221,220,166,129,130,131,137,139,138,132,135,133,136,134,142,141,140,181,147,149,148,155,157,156,153,150,151,154,152,160,159,158,196,162,198,111,112,113,119,121,120,114,116,115,118,117,124,123,122,213,144,145,216,126,127,219,165,164,222,223,224,229,230,232,231,225,226,228,227,233,236,235,234,237,248,239,241,240,242,243,262,264,263,247,238,249,250,251,255,257,256,252,254,253,260,259,258,261,244,246,245,265,267,266,268,274,272,273,270,271,269,275,276,277,289,291,290,281,283,282,284,310,311,312,288,278,280,279,292,293,294,296,295,297,298,305,303,306,304,300,302,299,301,307,308,309,285,286,287,313,370,369,371,317,393,319,376,321,379,378,380,387,388,384,385,386,382,383,381,389,390,391,336,410,409,411,417,418,415,416,419,413,414,412,420,422,421,351,373,374,354,396,395,397,403,401,404,402,405,399,400,398,406,407,368,315,314,316,372,352,353,375,320,377,323,322,324,332,330,331,327,328,329,325,326,333,334,335,392,318,394,356,355,357,365,363,364,359,361,358,360,362,366,367,408,338,337,339,347,345,346,342,343,340,341,344,348,350,349,423,424,425,456,455,457,463,461,462,459,460,458,464,465,467,466,439,441,440,442,448,446,447,444,445,443,449,450,453,452,451,454,427,426,428,434,432,433,430,431,429,435,436,438,437,468]
def syms : List (List ℕ × List ℕ) := [(symP0, symP0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma symsOk : syms.all (fun pq => symOk pq.1 pq.2) = true := by decide +kernel
def HSym : ℕ := packed34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSymValid : hSymOk syms HSym = true := by decide +kernel
def floorPiece0 : List (ℕ × ℕ × ℕ) := [(0,0x4000000020800,0), (3,packed34,1), (4,packed34,1), (5,packed34,1), (6,packed34,1), (7,packed34,1), (8,packed34,1), (9,packed34,1), (10,packed34,1), (11,packed34,1), (12,packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorPiece0Ok : floorPiece0.all (okS cut3 0 12) = true := by decide +kernel
def floorPiece1 : List (ℕ × ℕ × ℕ) := [(0,0x1000200000000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorPiece1Ok : floorPiece1.all (okS cut3 0 12) = true := by decide +kernel
def floorPiece2 : List (ℕ × ℕ × ℕ) := [(0,0x8001000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorPiece2Ok : floorPiece2.all (okS cut3 0 12) = true := by decide +kernel
def floorPiece3 : List (ℕ × ℕ × ℕ) := [(0,0x20000000104000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorPiece3Ok : floorPiece3.all (okS cut3 0 12) = true := by decide +kernel
def floorPiece4 : List (ℕ × ℕ × ℕ) := [(1,packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorPiece4Ok : floorPiece4.all (okS cut3 0 12) = true := by decide +kernel
def floorPiece5 : List (ℕ × ℕ × ℕ) := [(0,0x412100400090002,1), (2,packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floorPiece5Ok : floorPiece5.all (okS cut3 0 12) = true := by decide +kernel
def floorPieces := floorPiece0 ++ (floorPiece1 ++ (floorPiece2 ++ (floorPiece3 ++ (floorPiece4 ++ (floorPiece5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iroot : Imp [] 0 13 := imp_run_sym floorPieces symsOk hSymValid bounds3 (by decide +kernel) (appS floorPiece0Ok (appS floorPiece1Ok (appS floorPiece2Ok (appS floorPiece3Ok (appS floorPiece4Ok (floorPiece5Ok))))))
lemma sg1cut0 : ∀ e ∈ cut0, HasGrade 1 (gradedRow 1 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part0Test : face1part0.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part0 : ∀ e ∈ face1part0, HasGrade 1 (gradedRow 1 e) := addGrades face1part0Bound sg1cut0 sg1face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part1Test : face1part1.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part1 : ∀ e ∈ face1part1, HasGrade 1 (gradedRow 1 e) := addGrades face1part1Bound sg1cut0 sg1face1part1Test
lemma sg1cut1 : ∀ e ∈ cut1, HasGrade 1 (gradedRow 1 e) := joinGrades (joinGrades sg1face1part0 (sg1face1part1)) sg1cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part0Test : face2part0.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part0 : ∀ e ∈ face2part0, HasGrade 1 (gradedRow 1 e) := addGrades face2part0Bound sg1cut1 sg1face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part1Test : face2part1.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part1 : ∀ e ∈ face2part1, HasGrade 1 (gradedRow 1 e) := addGrades face2part1Bound sg1cut1 sg1face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part2Test : face2part2.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part2 : ∀ e ∈ face2part2, HasGrade 1 (gradedRow 1 e) := addGrades face2part2Bound sg1cut1 sg1face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part3Test : face2part3.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part3 : ∀ e ∈ face2part3, HasGrade 1 (gradedRow 1 e) := addGrades face2part3Bound sg1cut1 sg1face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part4Test : face2part4.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part4 : ∀ e ∈ face2part4, HasGrade 1 (gradedRow 1 e) := addGrades face2part4Bound sg1cut1 sg1face2part4Test
lemma sg1cut2 : ∀ e ∈ cut2, HasGrade 1 (gradedRow 1 e) := joinGrades (joinGrades sg1face2part0 (joinGrades sg1face2part1 (joinGrades sg1face2part2 (joinGrades sg1face2part3 (sg1face2part4))))) sg1cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face3part0Test : face3part0.all (gradeTest 1 cut2) = true := by decide +kernel
lemma sg1face3part0 : ∀ e ∈ face3part0, HasGrade 1 (gradedRow 1 e) := addGrades face3part0Bound sg1cut2 sg1face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face3part1Test : face3part1.all (gradeTest 1 cut2) = true := by decide +kernel
lemma sg1face3part1 : ∀ e ∈ face3part1, HasGrade 1 (gradedRow 1 e) := addGrades face3part1Bound sg1cut2 sg1face3part1Test
lemma sg1cut3 : ∀ e ∈ cut3, HasGrade 1 (gradedRow 1 e) := joinGrades (joinGrades sg1face3part0 (sg1face3part1)) sg1cut2
def baseTab1 := cut3.map (gradedRow 1)
lemma baseGrd1 : ∀ e ∈ baseTab1, HasGrade 1 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_map.mp he
  exact sg1cut3 v hv
def table1 := pr baseTab1 0
lemma theGrades1 : ∀ e ∈ table1, HasGrade 1 e := by
  intro e he
  simp only [table1, pr] at he
  exact baseGrd1 e (mem_of_mem_filter he)
namespace BinarySearch
def rootGuard_bs1 : ℕ := pL (table1.map fun _ => 16)
noncomputable def nextFirst_bs1 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv p (lz 0) (mz 0) rootGuard_bs1 k t z v y) true
        (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rootGuard_bs1 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
    true (ble v.length 1)
noncomputable def bs1plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_bs1 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf0 : bs1plain13f13 11 1 (packed35) [cwire30, cwire31, cwire32, cwire33, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf1 : bs1plain13f13 11 1 (packed36) [cwire30, cwire31, cwire32, cwire34, cwire35, cwire36] = false := by
  decide +kernel
noncomputable def bs1first13f12 : Runner := look1 (lz 0) (mz 0) rootGuard_bs1 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf2 : bs1first13f12 11 1 (packed37) [cwire30, cwire37, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf3 : bs1first13f12 11 1 (packed38) [cwire30, cwire39, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf4 : bs1first13f12 11 1 (packed39) [cwire30, cwire31, cwire33, cwire40, cwire34, cwire35, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf5 : bs1first13f12 11 1 (packed40) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf6 : bs1first13f12 11 1 (packed41) [cwire30, cwire31, cwire33, cwire42, cwire34, cwire35, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf7 : bs1first13f12 11 1 (packed42) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf8 : bs1first13f12 11 1 (packed43) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire44, cwire36, cwire38] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf9 : bs1first13f12 11 1 (packed44) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire38] = false := by
  decide +kernel
noncomputable def bs1first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_bs1 13 13
noncomputable def bs1cuts0 : Runner := (cutAt (cutAt bs1plain13f13 11 1 (packed35) [cwire30, cwire31, cwire32, cwire33, cwire34, cwire35, cwire36]) 11 1 (packed36) [cwire30, cwire31, cwire32, cwire34, cwire35, cwire36])
lemma bs1cuts0_eq : bs1cuts0 = bs1plain13f13 := by
  simp only [bs1cuts0, cutAt_eq bs1leaf0, cutAt_eq bs1leaf1]
noncomputable def bs1cuts1 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt bs1first13f12 11 1 (packed37) [cwire30, cwire37, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38]) 11 1 (packed38) [cwire30, cwire39, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38]) 11 1 (packed39) [cwire30, cwire31, cwire33, cwire40, cwire34, cwire35, cwire36, cwire38]) 11 1 (packed40) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire36, cwire38]) 11 1 (packed41) [cwire30, cwire31, cwire33, cwire42, cwire34, cwire35, cwire36, cwire38]) 11 1 (packed42) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire36, cwire38]) 11 1 (packed43) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire44, cwire36, cwire38]) 11 1 (packed44) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire38])
lemma bs1cuts1_eq : bs1cuts1 = bs1first13f12 := by
  simp only [bs1cuts1, cutAt_eq bs1leaf2, cutAt_eq bs1leaf3, cutAt_eq bs1leaf4, cutAt_eq bs1leaf5, cutAt_eq bs1leaf6, cutAt_eq bs1leaf7, cutAt_eq bs1leaf8, cutAt_eq bs1leaf9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf10 : bs1first13f13 12 1 (packed45) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed45) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38] = false
  rewrite [← bs1cuts0_eq, ← bs1cuts1_eq]
  decide +kernel
noncomputable def bs1cuts2 : Runner := (cutAt bs1first13f13 12 1 (packed45) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire38])
lemma bs1cuts2_eq : bs1cuts2 = bs1first13f13 := by
  simp only [bs1cuts2, cutAt_eq bs1leaf10]
noncomputable def bs1c0run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts2 [] table1 0 13 1 H ph
lemma bs1c0run_eq (H ph : ℕ) : bs1c0run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c0run
  rewrite [bs1cuts2_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf11 : bs1plain13f13 11 1 (packed46) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire45, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf12 : bs1first13f12 11 1 (packed47) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire46, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf13 : bs1first13f12 11 1 (packed48) [cwire30, cwire31, cwire47, cwire34, cwire46, cwire36] = false := by
  decide +kernel
noncomputable def bs1cuts3 : Runner := (cutAt bs1plain13f13 11 1 (packed46) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire45, cwire36])
lemma bs1cuts3_eq : bs1cuts3 = bs1plain13f13 := by
  simp only [bs1cuts3, cutAt_eq bs1leaf11]
noncomputable def bs1cuts4 : Runner := (cutAt (cutAt bs1first13f12 11 1 (packed47) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire46, cwire36]) 11 1 (packed48) [cwire30, cwire31, cwire47, cwire34, cwire46, cwire36])
lemma bs1cuts4_eq : bs1cuts4 = bs1first13f12 := by
  simp only [bs1cuts4, cutAt_eq bs1leaf12, cutAt_eq bs1leaf13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf14 : bs1first13f13 12 1 (packed49) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire46, cwire36] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed49) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire46, cwire36] = false
  rewrite [← bs1cuts3_eq, ← bs1cuts4_eq]
  decide +kernel
noncomputable def bs1cuts5 : Runner := (cutAt bs1first13f13 12 1 (packed49) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire46, cwire36])
lemma bs1cuts5_eq : bs1cuts5 = bs1first13f13 := by
  simp only [bs1cuts5, cutAt_eq bs1leaf14]
noncomputable def bs1c1run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts5 [] table1 0 13 1 H ph
lemma bs1c1run_eq (H ph : ℕ) : bs1c1run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c1run
  rewrite [bs1cuts5_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf15 : bs1first13f12 11 1 (packed50) [cwire30, cwire31, cwire48, cwire33, cwire34, cwire35, cwire36, cwire49] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf16 : bs1first13f12 11 1 (packed51) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire50, cwire36, cwire49] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf17 : bs1first13f12 11 1 (packed52) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire35, cwire36, cwire49] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf18 : bs1first13f12 11 1 (packed53) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire35, cwire36, cwire49] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf19 : bs1first13f12 11 1 (packed54) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire46, cwire36, cwire49] = false := by
  decide +kernel
noncomputable def bs1cuts6 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt bs1first13f12 11 1 (packed50) [cwire30, cwire31, cwire48, cwire33, cwire34, cwire35, cwire36, cwire49]) 11 1 (packed51) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire50, cwire36, cwire49]) 11 1 (packed52) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire35, cwire36, cwire49]) 11 1 (packed53) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire35, cwire36, cwire49]) 11 1 (packed54) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire46, cwire36, cwire49])
lemma bs1cuts6_eq : bs1cuts6 = bs1first13f12 := by
  simp only [bs1cuts6, cutAt_eq bs1leaf15, cutAt_eq bs1leaf16, cutAt_eq bs1leaf17, cutAt_eq bs1leaf18, cutAt_eq bs1leaf19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf20 : bs1first13f13 12 1 (packed55) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire49] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed55) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire49] = false
  rewrite [← bs1cuts6_eq]
  decide +kernel
noncomputable def bs1cuts7 : Runner := (cutAt bs1first13f13 12 1 (packed55) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire49])
lemma bs1cuts7_eq : bs1cuts7 = bs1first13f13 := by
  simp only [bs1cuts7, cutAt_eq bs1leaf20]
noncomputable def bs1c2run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts7 [] table1 0 13 1 H ph
lemma bs1c2run_eq (H ph : ℕ) : bs1c2run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c2run
  rewrite [bs1cuts7_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf21 : bs1first13f12 11 1 (packed56) [cwire30, cwire31, cwire48, cwire33, cwire34, cwire43, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf22 : bs1first13f12 11 1 (packed57) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire43, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf23 : bs1first13f12 11 1 (packed58) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire43, cwire36] = false := by
  decide +kernel
noncomputable def bs1cuts8 : Runner := (cutAt (cutAt (cutAt bs1first13f12 11 1 (packed56) [cwire30, cwire31, cwire48, cwire33, cwire34, cwire43, cwire35, cwire36]) 11 1 (packed57) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire43, cwire35, cwire36]) 11 1 (packed58) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire43, cwire36])
lemma bs1cuts8_eq : bs1cuts8 = bs1first13f12 := by
  simp only [bs1cuts8, cutAt_eq bs1leaf21, cutAt_eq bs1leaf22, cutAt_eq bs1leaf23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf24 : bs1first13f13 12 1 (packed59) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire35, cwire36] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed59) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire35, cwire36] = false
  rewrite [← bs1cuts8_eq]
  decide +kernel
noncomputable def bs1cuts9 : Runner := (cutAt bs1first13f13 12 1 (packed59) [cwire30, cwire31, cwire33, cwire34, cwire43, cwire35, cwire36])
lemma bs1cuts9_eq : bs1cuts9 = bs1first13f13 := by
  simp only [bs1cuts9, cutAt_eq bs1leaf24]
noncomputable def bs1c3run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts9 [] table1 0 13 1 H ph
lemma bs1c3run_eq (H ph : ℕ) : bs1c3run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c3run
  rewrite [bs1cuts9_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf25 : bs1plain13f13 11 1 (packed60) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire51] = false := by
  decide +kernel
noncomputable def bs1cuts10 : Runner := (cutAt bs1plain13f13 11 1 (packed60) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire36, cwire51])
lemma bs1cuts10_eq : bs1cuts10 = bs1plain13f13 := by
  simp only [bs1cuts10, cutAt_eq bs1leaf25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf26 : bs1first13f13 12 1 (packed61) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire35, cwire36] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed61) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire35, cwire36] = false
  rewrite [← bs1cuts10_eq]
  decide +kernel
noncomputable def bs1cuts11 : Runner := (cutAt bs1first13f13 12 1 (packed61) [cwire30, cwire31, cwire47, cwire33, cwire34, cwire35, cwire36])
lemma bs1cuts11_eq : bs1cuts11 = bs1first13f13 := by
  simp only [bs1cuts11, cutAt_eq bs1leaf26]
noncomputable def bs1c4run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts11 [] table1 0 13 1 H ph
lemma bs1c4run_eq (H ph : ℕ) : bs1c4run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c4run
  rewrite [bs1cuts11_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf27 : bs1first13f12 11 1 (packed62) [cwire30, cwire31, cwire47, cwire33, cwire41, cwire34, cwire35, cwire36] = false := by
  decide +kernel
noncomputable def bs1cuts12 : Runner := (cutAt bs1first13f12 11 1 (packed62) [cwire30, cwire31, cwire47, cwire33, cwire41, cwire34, cwire35, cwire36])
lemma bs1cuts12_eq : bs1cuts12 = bs1first13f12 := by
  simp only [bs1cuts12, cutAt_eq bs1leaf27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf28 : bs1first13f13 12 1 (packed63) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire36] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed63) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire36] = false
  rewrite [← bs1cuts12_eq]
  decide +kernel
noncomputable def bs1cuts13 : Runner := (cutAt bs1first13f13 12 1 (packed63) [cwire30, cwire31, cwire33, cwire41, cwire34, cwire35, cwire36])
lemma bs1cuts13_eq : bs1cuts13 = bs1first13f13 := by
  simp only [bs1cuts13, cutAt_eq bs1leaf28]
noncomputable def bs1c5run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts13 [] table1 0 13 1 H ph
lemma bs1c5run_eq (H ph : ℕ) : bs1c5run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c5run
  rewrite [bs1cuts13_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf29 : bs1first13f12 11 1 (packed64) [cwire30, cwire31, cwire33, cwire42, cwire34, cwire35, cwire50, cwire36] = false := by
  decide +kernel
noncomputable def bs1cuts14 : Runner := (cutAt bs1first13f12 11 1 (packed64) [cwire30, cwire31, cwire33, cwire42, cwire34, cwire35, cwire50, cwire36])
lemma bs1cuts14_eq : bs1cuts14 = bs1first13f12 := by
  simp only [bs1cuts14, cutAt_eq bs1leaf29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf30 : bs1first13f13 12 1 (packed65) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire50, cwire36] = false := by
  change nextFirst_bs1 bs1plain13f13 bs1first13f12 12 1 (packed65) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire50, cwire36] = false
  rewrite [← bs1cuts14_eq]
  decide +kernel
noncomputable def bs1cuts15 : Runner := (cutAt bs1first13f13 12 1 (packed65) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire50, cwire36])
lemma bs1cuts15_eq : bs1cuts15 = bs1first13f13 := by
  simp only [bs1cuts15, cutAt_eq bs1leaf30]
noncomputable def bs1c6run (H ph : ℕ) : Bool := rootCached bs1plain13f13 bs1cuts15 [] table1 0 13 1 H ph
lemma bs1c6run_eq (H ph : ℕ) : bs1c6run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c6run
  rewrite [bs1cuts15_eq]
  exact rootCached_self [] table1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf31 : bs1plain13f13 11 0 (packed66) [cwire30, cwire52, cwire31, cwire33, cwire53, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf32 : bs1plain13f13 11 0 (packed67) [cwire30, cwire52, cwire31, cwire33, cwire34, cwire35, cwire54, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf33 : bs1plain13f13 11 0 (packed68) [cwire30, cwire31, cwire33, cwire55, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf34 : bs1plain13f13 11 0 (packed68) [cwire30, cwire31, cwire56, cwire33, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf35 : bs1plain13f13 11 0 (packed69) [cwire30, cwire31, cwire33, cwire57, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf36 : bs1plain13f13 11 0 (packed69) [cwire30, cwire31, cwire33, cwire53, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf37 : bs1plain13f13 11 0 (packed70) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire54, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf38 : bs1plain13f13 11 0 (packed70) [cwire30, cwire31, cwire58, cwire33, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf39 : bs1plain13f13 11 0 (packed71) [cwire30, cwire31, cwire33, cwire34, cwire59, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf40 : bs1plain13f13 11 0 (packed71) [cwire30, cwire31, cwire60, cwire33, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf41 : bs1plain13f13 11 0 (packed72) [cwire30, cwire31, cwire61, cwire33, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf42 : bs1plain13f13 11 0 (packed73) [cwire30, cwire31, cwire33, cwire62, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf43 : bs1plain13f13 11 0 (packed74) [cwire30, cwire31, cwire33, cwire63, cwire34, cwire35, cwire36] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs1leaf44 : bs1plain13f13 11 0 (packed75) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire64, cwire36] = false := by
  decide +kernel
noncomputable def bs1cuts16 : Runner := (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt bs1plain13f13 11 0 (packed66) [cwire30, cwire52, cwire31, cwire33, cwire53, cwire34, cwire35, cwire36]) 11 0 (packed67) [cwire30, cwire52, cwire31, cwire33, cwire34, cwire35, cwire54, cwire36]) 11 0 (packed68) [cwire30, cwire31, cwire33, cwire55, cwire34, cwire35, cwire36]) 11 0 (packed68) [cwire30, cwire31, cwire56, cwire33, cwire34, cwire35, cwire36]) 11 0 (packed69) [cwire30, cwire31, cwire33, cwire57, cwire34, cwire35, cwire36]) 11 0 (packed69) [cwire30, cwire31, cwire33, cwire53, cwire34, cwire35, cwire36]) 11 0 (packed70) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire54, cwire36]) 11 0 (packed70) [cwire30, cwire31, cwire58, cwire33, cwire34, cwire35, cwire36]) 11 0 (packed71) [cwire30, cwire31, cwire33, cwire34, cwire59, cwire35, cwire36]) 11 0 (packed71) [cwire30, cwire31, cwire60, cwire33, cwire34, cwire35, cwire36]) 11 0 (packed72) [cwire30, cwire31, cwire61, cwire33, cwire34, cwire35, cwire36]) 11 0 (packed73) [cwire30, cwire31, cwire33, cwire62, cwire34, cwire35, cwire36]) 11 0 (packed74) [cwire30, cwire31, cwire33, cwire63, cwire34, cwire35, cwire36]) 11 0 (packed75) [cwire30, cwire31, cwire33, cwire34, cwire35, cwire64, cwire36])
lemma bs1cuts16_eq : bs1cuts16 = bs1plain13f13 := by
  simp only [bs1cuts16, cutAt_eq bs1leaf31, cutAt_eq bs1leaf32, cutAt_eq bs1leaf33, cutAt_eq bs1leaf34, cutAt_eq bs1leaf35, cutAt_eq bs1leaf36, cutAt_eq bs1leaf37, cutAt_eq bs1leaf38, cutAt_eq bs1leaf39, cutAt_eq bs1leaf40, cutAt_eq bs1leaf41, cutAt_eq bs1leaf42, cutAt_eq bs1leaf43, cutAt_eq bs1leaf44]
noncomputable def bs1c8run (H ph : ℕ) : Bool := rootCached bs1cuts16 bs1first13f13 [] table1 0 13 1 H ph
lemma bs1c8run_eq (H ph : ℕ) : bs1c8run H ph = chk [] table1 0 13 1 H ph := by
  unfold bs1c8run
  rewrite [bs1cuts16_eq]
  exact rootCached_self [] table1 0 13 1 H ph
end BinarySearch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0 : BinarySearch.chk [] table1 0 13 1 0x1000 0 = false := (BinarySearch.bs1c0run_eq 0x1000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1 : BinarySearch.chk [] table1 0 13 1 0x100000 0 = false := (BinarySearch.bs1c1run_eq 0x100000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2 : BinarySearch.chk [] table1 0 13 1 0x20000 0 = false := (BinarySearch.bs1c2run_eq 0x20000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3 : BinarySearch.chk [] table1 0 13 1 0x200000000002 0 = false := (BinarySearch.bs1c3run_eq 0x200000000002 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4 : BinarySearch.chk [] table1 0 13 1 0x20000000000800 0 = false := (BinarySearch.bs1c4run_eq 0x20000000000800 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5 : BinarySearch.chk [] table1 0 13 1 0x1000000008010000 0 = false := (BinarySearch.bs1c5run_eq 0x1000000008010000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6 : BinarySearch.chk [] table1 0 13 1 0x10100000084000 0 = false := (BinarySearch.bs1c6run_eq 0x10100000084000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7 : BinarySearch.chk [] table1 0 13 1 0x406000400000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8 : BinarySearch.chk [] table1 0 13 1 0x0 1 = false := (BinarySearch.bs1c8run_eq 0x0 1).symm.trans (by decide +kernel)
def gm1 : List (ℕ × ℕ) := [(0x1000,0), (0x100000,0), (0x20000,0), (0x200000000002,0), (0x20000000000800,0), (0x1000000008010000,0), (0x10100000084000,0), (0x406000400000000,0), (0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm1covers : mFullMask HSym gm1 = true := by decide +kernel
lemma checked1 : ∀ p ∈ gm1, BinarySearch.chk [] table1 0 13 1 p.1 p.2 = false := by
  intro p hp
  simp only [gm1, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h
  · subst h; exact gcheck1p0
  · subst h; exact gcheck1p1
  · subst h; exact gcheck1p2
  · subst h; exact gcheck1p3
  · subst h; exact gcheck1p4
  · subst h; exact gcheck1p5
  · subst h; exact gcheck1p6
  · subst h; exact gcheck1p7
  · subst h; exact gcheck1p8
lemma invalid1 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 1 S) : False := by
  exact rejectMinimumSym (syms := syms) (H := HSym) (Q := table1) (L := 14) (by decide +kernel) (by decide) (by decide) theGrades1 sw hl iroot symsOk hSymValid gm1 gm1covers checked1
lemma sg2cut0 : ∀ e ∈ cut0, HasGrade 2 (gradedRow 2 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part0Test : face1part0.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part0 : ∀ e ∈ face1part0, HasGrade 2 (gradedRow 2 e) := addGrades face1part0Bound sg2cut0 sg2face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part1Test : face1part1.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part1 : ∀ e ∈ face1part1, HasGrade 2 (gradedRow 2 e) := addGrades face1part1Bound sg2cut0 sg2face1part1Test
lemma sg2cut1 : ∀ e ∈ cut1, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face1part0 (sg2face1part1)) sg2cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part0Test : face2part0.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part0 : ∀ e ∈ face2part0, HasGrade 2 (gradedRow 2 e) := addGrades face2part0Bound sg2cut1 sg2face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part1Test : face2part1.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part1 : ∀ e ∈ face2part1, HasGrade 2 (gradedRow 2 e) := addGrades face2part1Bound sg2cut1 sg2face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part2Test : face2part2.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part2 : ∀ e ∈ face2part2, HasGrade 2 (gradedRow 2 e) := addGrades face2part2Bound sg2cut1 sg2face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part3Test : face2part3.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part3 : ∀ e ∈ face2part3, HasGrade 2 (gradedRow 2 e) := addGrades face2part3Bound sg2cut1 sg2face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part4Test : face2part4.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part4 : ∀ e ∈ face2part4, HasGrade 2 (gradedRow 2 e) := addGrades face2part4Bound sg2cut1 sg2face2part4Test
lemma sg2cut2 : ∀ e ∈ cut2, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face2part0 (joinGrades sg2face2part1 (joinGrades sg2face2part2 (joinGrades sg2face2part3 (sg2face2part4))))) sg2cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part0Test : face3part0.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part0 : ∀ e ∈ face3part0, HasGrade 2 (gradedRow 2 e) := addGrades face3part0Bound sg2cut2 sg2face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part1Test : face3part1.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part1 : ∀ e ∈ face3part1, HasGrade 2 (gradedRow 2 e) := addGrades face3part1Bound sg2cut2 sg2face3part1Test
lemma sg2cut3 : ∀ e ∈ cut3, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face3part0 (sg2face3part1)) sg2cut2
def baseTab2 := cut3.map (gradedRow 2)
lemma baseGrd2 : ∀ e ∈ baseTab2, HasGrade 2 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_map.mp he
  exact sg2cut3 v hv
def up2s1d3p0 : List (ℕ × ℕ) := [(70,3), (76,3), (152,3), (304,3), (546,3), (644,3), (1153,3), (1288,3), (2306,3), (2561,3), (3073,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d3p0InBase : up2s1d3p0.all (fun e => baseTab2.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d3p0InPrev : up2s1d3p0.all (fun e => baseTab1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d3p0Test : up2s1d3p0.all (gradeUpTest 2 baseTab2) = true := by decide +kernel
lemma up2s1d3p0Grade : ∀ e ∈ up2s1d3p0.map (fun x => (x.1, x.2 + 1)), HasGrade 2 e :=
  addGradeUp (by decide) (subGrades baseGrd2 up2s1d3p0InBase) (subGradesUp baseGrd1 up2s1d3p0InPrev) baseGrd2 up2s1d3p0Test
def up2s1d3All : List (ℕ × ℕ) := (up2s1d3p0.map (fun x => (x.1, x.2 + 1)))
lemma up2s1d3AllGrade : ∀ e ∈ up2s1d3All, HasGrade 2 e := up2s1d3p0Grade
def tab2s1d3 : List (ℕ × ℕ) := up2s1d3All ++ baseTab2.filter (fun x => !up2s1d3All.any (fun y => beq x.1 y.1))
lemma grd2s1d3 : ∀ e ∈ tab2s1d3, HasGrade 2 e :=
  joinGradesRaw up2s1d3AllGrade (fun e he => baseGrd2 e (mem_of_mem_filter he))
def up2s1d2p0 : List (ℕ × ℕ) := [(6,4), (12,4), (24,4), (34,4), (48,4), (66,4), (68,4), (72,4), (129,4), (132,4), (136,4), (144,4), (160,3), (257,3), (258,4), (264,4), (272,4), (288,4), (513,4), (514,4), (516,4), (528,3), (544,4), (640,4), (1025,4), (1026,3), (1028,5), (1032,4), (1056,3), (1152,4), (1280,4), (2049,4), (2050,4), (2052,5), (2056,3), (2064,3), (2304,4), (2560,4), (3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d2p0InBase : up2s1d2p0.all (fun e => tab2s1d3.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d2p0InPrev : up2s1d2p0.all (fun e => baseTab1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d2p0Test : up2s1d2p0.all (gradeUpTest 2 tab2s1d3) = true := by decide +kernel
lemma up2s1d2p0Grade : ∀ e ∈ up2s1d2p0.map (fun x => (x.1, x.2 + 1)), HasGrade 2 e :=
  addGradeUp (by decide) (subGrades grd2s1d3 up2s1d2p0InBase) (subGradesUp baseGrd1 up2s1d2p0InPrev) grd2s1d3 up2s1d2p0Test
def up2s1d2All : List (ℕ × ℕ) := (up2s1d2p0.map (fun x => (x.1, x.2 + 1)))
lemma up2s1d2AllGrade : ∀ e ∈ up2s1d2All, HasGrade 2 e := up2s1d2p0Grade
def tab2s1d2 : List (ℕ × ℕ) := up2s1d2All ++ tab2s1d3.filter (fun x => !up2s1d2All.any (fun y => beq x.1 y.1))
lemma grd2s1d2 : ∀ e ∈ tab2s1d2, HasGrade 2 e :=
  joinGradesRaw up2s1d2AllGrade (fun e he => grd2s1d3 e (mem_of_mem_filter he))
def up2s1d1p0 : List (ℕ × ℕ) := [(2,7), (8,7), (128,7), (256,7), (512,7), (16,7), (32,7), (1,6), (64,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d1p0InBase : up2s1d1p0.all (fun e => tab2s1d2.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d1p0InPrev : up2s1d1p0.all (fun e => baseTab1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up2s1d1p0Test : up2s1d1p0.all (gradeUpTest 2 tab2s1d2) = true := by decide +kernel
lemma up2s1d1p0Grade : ∀ e ∈ up2s1d1p0.map (fun x => (x.1, x.2 + 1)), HasGrade 2 e :=
  addGradeUp (by decide) (subGrades grd2s1d2 up2s1d1p0InBase) (subGradesUp baseGrd1 up2s1d1p0InPrev) grd2s1d2 up2s1d1p0Test
def up2s1d1All : List (ℕ × ℕ) := (up2s1d1p0.map (fun x => (x.1, x.2 + 1)))
lemma up2s1d1AllGrade : ∀ e ∈ up2s1d1All, HasGrade 2 e := up2s1d1p0Grade
def tab2s1d1 : List (ℕ × ℕ) := up2s1d1All ++ tab2s1d2.filter (fun x => !up2s1d1All.any (fun y => beq x.1 y.1))
lemma grd2s1d1 : ∀ e ∈ tab2s1d1, HasGrade 2 e :=
  joinGradesRaw up2s1d1AllGrade (fun e he => grd2s1d2 e (mem_of_mem_filter he))
def table2 := pr tab2s1d1 0
lemma theGrades2 : ∀ e ∈ table2, HasGrade 2 e := by
  intro e he
  simp only [table2, pr] at he
  exact grd2s1d1 e (mem_of_mem_filter he)
namespace BinarySearch
def rootGuard_bs2 : ℕ := pL (table2.map fun _ => 16)
noncomputable def bs2first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_bs2 13 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs2leaf0 : bs2first13f13 12 2 (packed76) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire70, cwire71] = false := by
  decide +kernel
noncomputable def bs2plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_bs2 13
noncomputable def bs2cuts0 : Runner := (cutAt bs2first13f13 12 2 (packed76) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire70, cwire71])
lemma bs2cuts0_eq : bs2cuts0 = bs2first13f13 := by
  simp only [bs2cuts0, cutAt_eq bs2leaf0]
noncomputable def bs2c0run (H ph : ℕ) : Bool := rootCached bs2plain13f13 bs2cuts0 [] table2 0 13 2 H ph
lemma bs2c0run_eq (H ph : ℕ) : bs2c0run H ph = chk [] table2 0 13 2 H ph := by
  unfold bs2c0run
  rewrite [bs2cuts0_eq]
  exact rootCached_self [] table2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs2leaf1 : bs2first13f13 12 2 (packed77) [cwire65, cwire66, cwire67, cwire68, cwire72, cwire69, cwire70] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs2leaf2 : bs2first13f13 12 2 (packed78) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire73, cwire70] = false := by
  decide +kernel
noncomputable def bs2cuts1 : Runner := (cutAt (cutAt bs2first13f13 12 2 (packed77) [cwire65, cwire66, cwire67, cwire68, cwire72, cwire69, cwire70]) 12 2 (packed78) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire73, cwire70])
lemma bs2cuts1_eq : bs2cuts1 = bs2first13f13 := by
  simp only [bs2cuts1, cutAt_eq bs2leaf1, cutAt_eq bs2leaf2]
noncomputable def bs2c1run (H ph : ℕ) : Bool := rootCached bs2plain13f13 bs2cuts1 [] table2 0 13 2 H ph
lemma bs2c1run_eq (H ph : ℕ) : bs2c1run H ph = chk [] table2 0 13 2 H ph := by
  unfold bs2c1run
  rewrite [bs2cuts1_eq]
  exact rootCached_self [] table2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs2leaf3 : bs2first13f13 12 2 (packed79) [cwire65, cwire66, cwire67, cwire74, cwire68, cwire69, cwire70] = false := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs2leaf4 : bs2first13f13 12 2 (packed80) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire75, cwire70] = false := by
  decide +kernel
noncomputable def bs2cuts2 : Runner := (cutAt (cutAt bs2first13f13 12 2 (packed79) [cwire65, cwire66, cwire67, cwire74, cwire68, cwire69, cwire70]) 12 2 (packed80) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire75, cwire70])
lemma bs2cuts2_eq : bs2cuts2 = bs2first13f13 := by
  simp only [bs2cuts2, cutAt_eq bs2leaf3, cutAt_eq bs2leaf4]
noncomputable def bs2c2run (H ph : ℕ) : Bool := rootCached bs2plain13f13 bs2cuts2 [] table2 0 13 2 H ph
lemma bs2c2run_eq (H ph : ℕ) : bs2c2run H ph = chk [] table2 0 13 2 H ph := by
  unfold bs2c2run
  rewrite [bs2cuts2_eq]
  exact rootCached_self [] table2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs2leaf5 : bs2first13f13 12 2 (packed81) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire70, cwire76] = false := by
  decide +kernel
noncomputable def bs2cuts3 : Runner := (cutAt bs2first13f13 12 2 (packed81) [cwire65, cwire66, cwire67, cwire68, cwire69, cwire70, cwire76])
lemma bs2cuts3_eq : bs2cuts3 = bs2first13f13 := by
  simp only [bs2cuts3, cutAt_eq bs2leaf5]
noncomputable def bs2c3run (H ph : ℕ) : Bool := rootCached bs2plain13f13 bs2cuts3 [] table2 0 13 2 H ph
lemma bs2c3run_eq (H ph : ℕ) : bs2c3run H ph = chk [] table2 0 13 2 H ph := by
  unfold bs2c3run
  rewrite [bs2cuts3_eq]
  exact rootCached_self [] table2 0 13 2 H ph
end BinarySearch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0 : BinarySearch.chk [] table2 0 13 2 0x10000000021002 0 = false := (BinarySearch.bs2c0run_eq 0x10000000021002 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1 : BinarySearch.chk [] table2 0 13 2 0x20200000110000 0 = false := (BinarySearch.bs2c1run_eq 0x20200000110000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2 : BinarySearch.chk [] table2 0 13 2 0x1006100008084000 0 = false := (BinarySearch.bs2c2run_eq 0x1006100008084000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3 : BinarySearch.chk [] table2 0 13 2 0x400000400000800 1 = false := (BinarySearch.bs2c3run_eq 0x400000400000800 1).symm.trans (by decide +kernel)
def gm2 : List (ℕ × ℕ) := [(0x10000000021002,0), (0x20200000110000,0), (0x1006100008084000,0), (0x400000400000800,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm2covers : mFullMask HSym gm2 = true := by decide +kernel
lemma checked2 : ∀ p ∈ gm2, BinarySearch.chk [] table2 0 13 2 p.1 p.2 = false := by
  intro p hp
  simp only [gm2, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h
  · subst h; exact gcheck2p0
  · subst h; exact gcheck2p1
  · subst h; exact gcheck2p2
  · subst h; exact gcheck2p3
lemma invalid2 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 2 S) : False := by
  exact rejectMinimumSym (syms := syms) (H := HSym) (Q := table2) (L := 14) (by decide +kernel) (by decide) (by decide) theGrades2 sw hl iroot symsOk hSymValid gm2 gm2covers checked2
lemma sg3cut0 : ∀ e ∈ cut0, HasGrade 3 (gradedRow 3 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part0Test : face1part0.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part0 : ∀ e ∈ face1part0, HasGrade 3 (gradedRow 3 e) := addGrades face1part0Bound sg3cut0 sg3face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part1Test : face1part1.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part1 : ∀ e ∈ face1part1, HasGrade 3 (gradedRow 3 e) := addGrades face1part1Bound sg3cut0 sg3face1part1Test
lemma sg3cut1 : ∀ e ∈ cut1, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face1part0 (sg3face1part1)) sg3cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part0Test : face2part0.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part0 : ∀ e ∈ face2part0, HasGrade 3 (gradedRow 3 e) := addGrades face2part0Bound sg3cut1 sg3face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part1Test : face2part1.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part1 : ∀ e ∈ face2part1, HasGrade 3 (gradedRow 3 e) := addGrades face2part1Bound sg3cut1 sg3face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part2Test : face2part2.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part2 : ∀ e ∈ face2part2, HasGrade 3 (gradedRow 3 e) := addGrades face2part2Bound sg3cut1 sg3face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part3Test : face2part3.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part3 : ∀ e ∈ face2part3, HasGrade 3 (gradedRow 3 e) := addGrades face2part3Bound sg3cut1 sg3face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part4Test : face2part4.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part4 : ∀ e ∈ face2part4, HasGrade 3 (gradedRow 3 e) := addGrades face2part4Bound sg3cut1 sg3face2part4Test
lemma sg3cut2 : ∀ e ∈ cut2, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face2part0 (joinGrades sg3face2part1 (joinGrades sg3face2part2 (joinGrades sg3face2part3 (sg3face2part4))))) sg3cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part0Test : face3part0.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part0 : ∀ e ∈ face3part0, HasGrade 3 (gradedRow 3 e) := addGrades face3part0Bound sg3cut2 sg3face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part1Test : face3part1.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part1 : ∀ e ∈ face3part1, HasGrade 3 (gradedRow 3 e) := addGrades face3part1Bound sg3cut2 sg3face3part1Test
lemma sg3cut3 : ∀ e ∈ cut3, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face3part0 (sg3face3part1)) sg3cut2
def baseTab3 := cut3.map (gradedRow 3)
lemma baseGrd3 : ∀ e ∈ baseTab3, HasGrade 3 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_map.mp he
  exact sg3cut3 v hv
def up3s1d3p0 : List (ℕ × ℕ) := [(70,2), (76,2), (152,2), (304,2), (546,2), (644,2), (1153,2), (1288,2), (2306,2), (2561,2), (3073,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d3p0InBase : up3s1d3p0.all (fun e => baseTab3.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d3p0InPrev : up3s1d3p0.all (fun e => tab2s1d1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d3p0Test : up3s1d3p0.all (gradeUpTest 3 baseTab3) = true := by decide +kernel
lemma up3s1d3p0Grade : ∀ e ∈ up3s1d3p0.map (fun x => (x.1, x.2 + 1)), HasGrade 3 e :=
  addGradeUp (by decide) (subGrades baseGrd3 up3s1d3p0InBase) (subGradesUp grd2s1d1 up3s1d3p0InPrev) baseGrd3 up3s1d3p0Test
def up3s1d3All : List (ℕ × ℕ) := (up3s1d3p0.map (fun x => (x.1, x.2 + 1)))
lemma up3s1d3AllGrade : ∀ e ∈ up3s1d3All, HasGrade 3 e := up3s1d3p0Grade
def tab3s1d3 : List (ℕ × ℕ) := up3s1d3All ++ baseTab3.filter (fun x => !up3s1d3All.any (fun y => beq x.1 y.1))
lemma grd3s1d3 : ∀ e ∈ tab3s1d3, HasGrade 3 e :=
  joinGradesRaw up3s1d3AllGrade (fun e he => baseGrd3 e (mem_of_mem_filter he))
def up3s1d2p0 : List (ℕ × ℕ) := [(6,3), (12,3), (24,3), (34,3), (48,3), (66,3), (68,3), (72,3), (129,3), (132,3), (136,3), (144,3), (160,2), (257,2), (258,3), (264,3), (272,3), (288,3), (513,3), (514,3), (516,3), (528,2), (544,3), (640,3), (1025,3), (1026,2), (1028,4), (1032,3), (1056,2), (1152,3), (1280,3), (2049,3), (2050,3), (2052,4), (2056,2), (2064,2), (2304,3), (2560,3), (3072,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d2p0InBase : up3s1d2p0.all (fun e => tab3s1d3.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d2p0InPrev : up3s1d2p0.all (fun e => tab2s1d1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d2p0Test : up3s1d2p0.all (gradeUpTest 3 tab3s1d3) = true := by decide +kernel
lemma up3s1d2p0Grade : ∀ e ∈ up3s1d2p0.map (fun x => (x.1, x.2 + 1)), HasGrade 3 e :=
  addGradeUp (by decide) (subGrades grd3s1d3 up3s1d2p0InBase) (subGradesUp grd2s1d1 up3s1d2p0InPrev) grd3s1d3 up3s1d2p0Test
def up3s1d2All : List (ℕ × ℕ) := (up3s1d2p0.map (fun x => (x.1, x.2 + 1)))
lemma up3s1d2AllGrade : ∀ e ∈ up3s1d2All, HasGrade 3 e := up3s1d2p0Grade
def tab3s1d2 : List (ℕ × ℕ) := up3s1d2All ++ tab3s1d3.filter (fun x => !up3s1d2All.any (fun y => beq x.1 y.1))
lemma grd3s1d2 : ∀ e ∈ tab3s1d2, HasGrade 3 e :=
  joinGradesRaw up3s1d2AllGrade (fun e he => grd3s1d3 e (mem_of_mem_filter he))
def up3s1d1p0 : List (ℕ × ℕ) := [(2,6), (8,6), (16,6), (32,6), (128,6), (256,6), (512,6), (1,5), (4,7), (64,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d1p0InBase : up3s1d1p0.all (fun e => tab3s1d2.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d1p0InPrev : up3s1d1p0.all (fun e => tab2s1d1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s1d1p0Test : up3s1d1p0.all (gradeUpTest 3 tab3s1d2) = true := by decide +kernel
lemma up3s1d1p0Grade : ∀ e ∈ up3s1d1p0.map (fun x => (x.1, x.2 + 1)), HasGrade 3 e :=
  addGradeUp (by decide) (subGrades grd3s1d2 up3s1d1p0InBase) (subGradesUp grd2s1d1 up3s1d1p0InPrev) grd3s1d2 up3s1d1p0Test
def up3s1d1All : List (ℕ × ℕ) := (up3s1d1p0.map (fun x => (x.1, x.2 + 1)))
lemma up3s1d1AllGrade : ∀ e ∈ up3s1d1All, HasGrade 3 e := up3s1d1p0Grade
def tab3s1d1 : List (ℕ × ℕ) := up3s1d1All ++ tab3s1d2.filter (fun x => !up3s1d1All.any (fun y => beq x.1 y.1))
lemma grd3s1d1 : ∀ e ∈ tab3s1d1, HasGrade 3 e :=
  joinGradesRaw up3s1d1AllGrade (fun e he => grd3s1d2 e (mem_of_mem_filter he))
def up3s2d3p0 : List (ℕ × ℕ) := [(70,3), (76,3), (152,3), (304,3), (546,3), (644,3), (1153,3), (1288,3), (2306,3), (2561,3), (3073,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d3p0InBase : up3s2d3p0.all (fun e => tab3s1d1.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d3p0InPrev : up3s2d3p0.all (fun e => tab2s1d1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d3p0Test : up3s2d3p0.all (gradeUpTest 3 tab3s1d1) = true := by decide +kernel
lemma up3s2d3p0Grade : ∀ e ∈ up3s2d3p0.map (fun x => (x.1, x.2 + 1)), HasGrade 3 e :=
  addGradeUp (by decide) (subGrades grd3s1d1 up3s2d3p0InBase) (subGradesUp grd2s1d1 up3s2d3p0InPrev) grd3s1d1 up3s2d3p0Test
def up3s2d3All : List (ℕ × ℕ) := (up3s2d3p0.map (fun x => (x.1, x.2 + 1)))
lemma up3s2d3AllGrade : ∀ e ∈ up3s2d3All, HasGrade 3 e := up3s2d3p0Grade
def tab3s2d3 : List (ℕ × ℕ) := up3s2d3All ++ tab3s1d1.filter (fun x => !up3s2d3All.any (fun y => beq x.1 y.1))
lemma grd3s2d3 : ∀ e ∈ tab3s2d3, HasGrade 3 e :=
  joinGradesRaw up3s2d3AllGrade (fun e he => grd3s1d1 e (mem_of_mem_filter he))
def up3s2d2p0 : List (ℕ × ℕ) := [(6,4), (12,4), (24,4), (34,4), (48,4), (66,4), (68,4), (72,4), (129,4), (132,4), (136,4), (144,4), (160,3), (257,3), (258,4), (264,4), (272,4), (288,4), (513,4), (514,4), (516,4), (528,3), (544,4), (640,4), (1025,4), (1026,3), (1028,5), (1032,4), (1056,3), (1152,4), (1280,4), (2049,4), (2050,4), (2052,5), (2056,3), (2064,3), (2304,4), (2560,4), (3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d2p0InBase : up3s2d2p0.all (fun e => tab3s2d3.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d2p0InPrev : up3s2d2p0.all (fun e => tab2s1d1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d2p0Test : up3s2d2p0.all (gradeUpTest 3 tab3s2d3) = true := by decide +kernel
lemma up3s2d2p0Grade : ∀ e ∈ up3s2d2p0.map (fun x => (x.1, x.2 + 1)), HasGrade 3 e :=
  addGradeUp (by decide) (subGrades grd3s2d3 up3s2d2p0InBase) (subGradesUp grd2s1d1 up3s2d2p0InPrev) grd3s2d3 up3s2d2p0Test
def up3s2d2All : List (ℕ × ℕ) := (up3s2d2p0.map (fun x => (x.1, x.2 + 1)))
lemma up3s2d2AllGrade : ∀ e ∈ up3s2d2All, HasGrade 3 e := up3s2d2p0Grade
def tab3s2d2 : List (ℕ × ℕ) := up3s2d2All ++ tab3s2d3.filter (fun x => !up3s2d2All.any (fun y => beq x.1 y.1))
lemma grd3s2d2 : ∀ e ∈ tab3s2d2, HasGrade 3 e :=
  joinGradesRaw up3s2d2AllGrade (fun e he => grd3s2d3 e (mem_of_mem_filter he))
def up3s2d1p0 : List (ℕ × ℕ) := [(1024,7), (2048,7), (1,6), (64,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d1p0InBase : up3s2d1p0.all (fun e => tab3s2d2.any (fun x => beq x.1 e.1 && beq x.2 e.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d1p0InPrev : up3s2d1p0.all (fun e => tab2s1d1.any (fun x => beq x.1 e.1 && ble (e.2 + 1) x.2)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up3s2d1p0Test : up3s2d1p0.all (gradeUpTest 3 tab3s2d2) = true := by decide +kernel
lemma up3s2d1p0Grade : ∀ e ∈ up3s2d1p0.map (fun x => (x.1, x.2 + 1)), HasGrade 3 e :=
  addGradeUp (by decide) (subGrades grd3s2d2 up3s2d1p0InBase) (subGradesUp grd2s1d1 up3s2d1p0InPrev) grd3s2d2 up3s2d1p0Test
def up3s2d1All : List (ℕ × ℕ) := (up3s2d1p0.map (fun x => (x.1, x.2 + 1)))
lemma up3s2d1AllGrade : ∀ e ∈ up3s2d1All, HasGrade 3 e := up3s2d1p0Grade
def tab3s2d1 : List (ℕ × ℕ) := up3s2d1All ++ tab3s2d2.filter (fun x => !up3s2d1All.any (fun y => beq x.1 y.1))
lemma grd3s2d1 : ∀ e ∈ tab3s2d1, HasGrade 3 e :=
  joinGradesRaw up3s2d1AllGrade (fun e he => grd3s2d2 e (mem_of_mem_filter he))
def table3 := pr tab3s2d1 0
lemma theGrades3 : ∀ e ∈ table3, HasGrade 3 e := by
  intro e he
  simp only [table3, pr] at he
  exact grd3s2d1 e (mem_of_mem_filter he)
namespace BinarySearch
def rootGuard_bs3 : ℕ := pL (table3.map fun _ => 16)
noncomputable def bs3first13f13 : Runner := look1 (lz 0) (mz 0) rootGuard_bs3 13 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bs3leaf0 : bs3first13f13 12 3 (packed82) [cwire77, cwire78, cwire79, cwire80, cwire81, cwire82, cwire83] = false := by
  decide +kernel
noncomputable def bs3plain13f13 : Runner := look (lz 0) (mz 0) rootGuard_bs3 13
noncomputable def bs3cuts0 : Runner := (cutAt bs3first13f13 12 3 (packed82) [cwire77, cwire78, cwire79, cwire80, cwire81, cwire82, cwire83])
lemma bs3cuts0_eq : bs3cuts0 = bs3first13f13 := by
  simp only [bs3cuts0, cutAt_eq bs3leaf0]
noncomputable def bs3c0run (H ph : ℕ) : Bool := rootCached bs3plain13f13 bs3cuts0 [] table3 0 13 3 H ph
lemma bs3c0run_eq (H ph : ℕ) : bs3c0run H ph = chk [] table3 0 13 3 H ph := by
  unfold bs3c0run
  rewrite [bs3cuts0_eq]
  exact rootCached_self [] table3 0 13 3 H ph
end BinarySearch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0 : BinarySearch.chk [] table3 0 13 3 packed34 0 = false := (BinarySearch.bs3c0run_eq packed34 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p1 : BinarySearch.chk [] table3 0 13 3 0x0 1 = false := by decide +kernel
def gm3 : List (ℕ × ℕ) := [(packed34,0), (0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm3covers : mFullMask HSym gm3 = true := by decide +kernel
lemma checked3 : ∀ p ∈ gm3, BinarySearch.chk [] table3 0 13 3 p.1 p.2 = false := by
  intro p hp
  simp only [gm3, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst h; exact gcheck3p0
  · subst h; exact gcheck3p1
lemma invalid3 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 3 S) : False := by
  exact rejectMinimumSym (syms := syms) (H := HSym) (Q := table3) (L := 14) (by decide +kernel) (by decide) (by decide) theGrades3 sw hl iroot symsOk hSymValid gm3 gm3covers checked3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0 : chk [] (pr cut3 0) 0 13 4 packed34 1 = false := by decide +kernel
def gm4 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm4covers : mFullMask HSym gm4 = true := by decide +kernel
lemma checked4 : ∀ p ∈ gm4, chk [] (pr cut3 0) 0 13 4 p.1 p.2 = false := by
  intro p hp
  simp only [gm4, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck4p0
lemma invalid4 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 4 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm4 gm4covers checked4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck5p0 : chk [] (pr cut3 0) 0 13 5 packed34 1 = false := by decide +kernel
def gm5 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm5covers : mFullMask HSym gm5 = true := by decide +kernel
lemma checked5 : ∀ p ∈ gm5, chk [] (pr cut3 0) 0 13 5 p.1 p.2 = false := by
  intro p hp
  simp only [gm5, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck5p0
lemma invalid5 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 5 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm5 gm5covers checked5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck6p0 : chk [] (pr cut3 0) 0 13 6 packed34 1 = false := by decide +kernel
def gm6 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm6covers : mFullMask HSym gm6 = true := by decide +kernel
lemma checked6 : ∀ p ∈ gm6, chk [] (pr cut3 0) 0 13 6 p.1 p.2 = false := by
  intro p hp
  simp only [gm6, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck6p0
lemma invalid6 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 6 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm6 gm6covers checked6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck7p0 : chk [] (pr cut3 0) 0 13 7 packed34 1 = false := by decide +kernel
def gm7 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm7covers : mFullMask HSym gm7 = true := by decide +kernel
lemma checked7 : ∀ p ∈ gm7, chk [] (pr cut3 0) 0 13 7 p.1 p.2 = false := by
  intro p hp
  simp only [gm7, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck7p0
lemma invalid7 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 7 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm7 gm7covers checked7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck8p0 : chk [] (pr cut3 0) 0 13 8 packed34 1 = false := by decide +kernel
def gm8 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm8covers : mFullMask HSym gm8 = true := by decide +kernel
lemma checked8 : ∀ p ∈ gm8, chk [] (pr cut3 0) 0 13 8 p.1 p.2 = false := by
  intro p hp
  simp only [gm8, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck8p0
lemma invalid8 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 8 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm8 gm8covers checked8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck9p0 : chk [] (pr cut3 0) 0 13 9 packed34 1 = false := by decide +kernel
def gm9 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm9covers : mFullMask HSym gm9 = true := by decide +kernel
lemma checked9 : ∀ p ∈ gm9, chk [] (pr cut3 0) 0 13 9 p.1 p.2 = false := by
  intro p hp
  simp only [gm9, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck9p0
lemma invalid9 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 9 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm9 gm9covers checked9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck10p0 : chk [] (pr cut3 0) 0 13 10 packed34 1 = false := by decide +kernel
def gm10 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm10covers : mFullMask HSym gm10 = true := by decide +kernel
lemma checked10 : ∀ p ∈ gm10, chk [] (pr cut3 0) 0 13 10 p.1 p.2 = false := by
  intro p hp
  simp only [gm10, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck10p0
lemma invalid10 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 10 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm10 gm10covers checked10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck11p0 : chk [] (pr cut3 0) 0 13 11 packed34 1 = false := by decide +kernel
def gm11 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm11covers : mFullMask HSym gm11 = true := by decide +kernel
lemma checked11 : ∀ p ∈ gm11, chk [] (pr cut3 0) 0 13 11 p.1 p.2 = false := by
  intro p hp
  simp only [gm11, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck11p0
lemma invalid11 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 11 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm11 gm11covers checked11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck12p0 : chk [] (pr cut3 0) 0 13 12 packed34 1 = false := by decide +kernel
def gm12 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm12covers : mFullMask HSym gm12 = true := by decide +kernel
lemma checked12 : ∀ p ∈ gm12, chk [] (pr cut3 0) 0 13 12 p.1 p.2 = false := by
  intro p hp
  simp only [gm12, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck12p0
lemma invalid12 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 12 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm12 gm12covers checked12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck13p0 : chk [] (pr cut3 0) 0 13 13 packed34 1 = false := by decide +kernel
def gm13 : List (ℕ × ℕ) := [(packed34,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm13covers : mFullMask HSym gm13 = true := by decide +kernel
lemma checked13 : ∀ p ∈ gm13, chk [] (pr cut3 0) 0 13 13 p.1 p.2 = false := by
  intro p hp
  simp only [gm13, mem_cons, mem_singleton, not_mem_nil, or_false] at hp
  subst hp; exact gcheck13p0
lemma invalid13 {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 13 S) : False := by
  exact imp_of_live_sym (syms := syms) (H := HSym) (Q := (pr cut3 0)) (L := 14) (by decide +kernel) (by decide) (fun e he => bounds3 e (mem_of_mem_filter he)) (by decide) (fun x hx => inl (sw hx)) hl iroot symsOk hSymValid gm13 gm13covers checked13
lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) 13 t S) : False := by
  have hm : Min Z0 (mz 0) (tz 0) 13 t S := ⟨hl, (NoShort.of_sol fun q hq => iroot q hq).mono (by rintro x (hx | hx); exact hS hx; exact inr hx)⟩
  have top : t ≤ 13 := hm.size.2
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | hc
    · rw [Nat.and_assoc,Nat.and_self]
    · rcases hc with eq | eq
      · change x = 0 at eq
        rw [eq, Nat.zero_and]
      · change x = mz 0 at eq
        rw [eq, Nat.and_self]
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨ha,hb⟩ := hm.proper hT (by decide +kernel) (by decide +kernel) hbd
  have sw : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx
    rcases hS hx with h | hc
    · exact h
    · rcases hc with eq | eq
      · change x = 0 at eq
        exact (ha (eq ▸ hx)).elim
      · change x = mz 0 at eq
        exact (hb (eq ▸ hx)).elim
  interval_cases t
  · exact invalid1 sw hl
  · exact invalid2 sw hl
  · exact invalid3 sw hl
  · exact invalid4 sw hl
  · exact invalid5 sw hl
  · exact invalid6 sw hl
  · exact invalid7 sw hl
  · exact invalid8 sw hl
  · exact invalid9 sw hl
  · exact invalid10 sw hl
  · exact invalid11 sw hl
  · exact invalid12 sw hl
  · exact invalid13 sw hl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [mem_append, mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [mem_append, mem_singleton] at hx
        rcases hx with hx | rfl
        · exact inr (hw x hx)
        · exact inl rfl) (inr h0) (inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [mem_append, mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 6 → Bool) : Bool := ((((((((((((x 0 && x 1) && x 2) || ((x 0 && x 2) && x 3)) || ((x 1 && x 2) && x 3)) || ((x 0 && x 1) && x 4)) || ((x 0 && x 3) && x 4)) || ((x 2 && x 3) && x 4)) || ((x 0 && x 1) && x 5)) || ((x 1 && x 2) && x 5)) || ((x 0 && x 3) && x 5)) || ((x 0 && x 4) && x 5)) || (((x 1 && x 3) && x 4) && x 5))
def EF : ℕ := ((((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 2 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 6 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, getD_eq_getElem?_getD, getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 6 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, testBit_or, testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 6 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [testBit_and] at e1
    rw [← e1, testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (inr (Set.mem_insert _ _)) (inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

lemma ex_sol_not {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ g ∈ gs, g.op = GateOp.not) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Sol Z0 m T (gs.length - 1) S ∨ ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T gs.length t S0 := by
  induction gs with
  | nil => intro _ _ _ _ _ _ hnot; simp at hnot
  | cons g gs ih =>
    intro w S hw h0 hm hg hnot hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have hwm_stay : gv m w g ∈ S → ∀ x ∈ w ++ [gv m w g], x ∈ S := fun h x hx => by
      simp only [mem_append, mem_singleton] at hx; rcases hx with hx | rfl; exact hw x hx; exact h
    have hwm_ins : ∀ x ∈ w ++ [gv m w g], x ∈ insert (gv m w g) S := fun x hx => by
      simp only [mem_append, mem_singleton] at hx; rcases hx with hx | rfl; exact inr (hw x hx); exact inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact inl (ex_sol m gs (w ++ [gv m w ⟨.and, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | [i] => exact inl (ex_sol m gs (w ++ [gv m w ⟨.and, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.and, i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (inr h0) (inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact inl ((Sol.bi (d := false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op false (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact inl (hl1.sol.mono le_rfl hsub)
            · refine inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact inl (ex_sol m gs (w ++ [gv m w ⟨.or, []⟩]) S (hwm_stay h0) h0 hm hgs hT)
      | [i] => exact inl (ex_sol m gs (w ++ [gv m w ⟨.or, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.or, i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (inr h0) (inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact inl ((Sol.bi (d := true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op true (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact inl (hl1.sol.mono le_rfl hsub)
            · refine inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · match l with
      | [] => exact inl (ex_sol m gs (w ++ [gv m w ⟨.not, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | i :: _ =>
        have go := ex_sol m gs (w ++ [gv m w ⟨.not, i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (inr h0) (inr hm) hgs hT
        obtain ⟨k, hk, t, S1, hS1, hl1⟩ := go.live
        by_cases hz : w.getD i 0 ^^^ m ∈ S1
        · have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)) : Finset ℕ) : Set ℕ) ⊆ S := by
            intro x hx; simp at hx; rcases hx with rfl | ⟨h1, h2⟩; exact rd i; exact (hS1 h1).resolve_left h2
          have hlu : Live Z0 m T (k + 1) (t + 1) (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))) := Live.un (by rwa [insert_erase hz])
          by_cases hkeq : k = gs.length
          · subst hkeq; exact inr ⟨t + 1, by omega, _, hsub, hlu⟩
          · exact inl (hlu.sol.mono (by simp; omega) hsub)
        · exact inl (hl1.sol.mono (by simp; omega) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))

theorem bridge_not (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩) (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
    ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) gates.length t S0 := by
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [testBit_and] at e1; rw [← e1, testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (inr (Set.mem_insert _ _)) (inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o, hout⟩

section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276808392 * 2 ^ 32 + 4203274368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 → Bool, f x = target x := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [16, 18]⟩], 19⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gates, o⟩, fits, size, computes⟩ := h
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  have hws : witness.size = 14 := rfl
  have hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (computes y).trans (f_target y).symm
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have hge : 14 ≤ gates.length := by
      by_contra hlt
      by_cases hlt2 : gates.length < 13
      · exact iroot gates.length hlt2 (bridge ⟨gates, o⟩ fits hf)
      · have heq : gates.length = 13 := by omega
        rcases bridge_not gates o fits hnot hf with hsol | ⟨t, ht1, S0, hS0, hl0⟩
        · exact iroot (gates.length - 1) (by omega) hsol
        · rw [heq] at hl0; exact iroot_pos ht1 hS0 hl0
    exact ⟨witness, witness_mono, by omega, witness_eval⟩
  · refine ⟨⟨gates, o⟩, fun g hg => ?_, size, computes⟩
    obtain ⟨ho, hl⟩ := fits g hg
    change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at ho
    have hmono : g.op = GateOp.and ∨ g.op = GateOp.or := by
      rcases ho with h | h | h
      · exact inl h
      · exact inr h
      · exact (hnot ⟨g, hg, h⟩).elim
    exact ⟨hmono, hl⟩

end sixin
end PEqualNP.Outside.L_meta_90511.Source
namespace PEqualNP.Outside.L_meta_90511

theorem sourceSolve : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4203274368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808392 * 2 ^ 32 + 4203274368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_90511.Source.solve

end PEqualNP.Outside.L_meta_90511

namespace PEqualNP.Outside.L_meta_90511.Transport

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def dualGate (L : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < L)) then ⟨GateOp.or, g.inputs⟩ else ⟨GateOp.and, []⟩
  | GateOp.or =>
      ⟨GateOp.and, g.inputs.filter (fun i => decide (i < L))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < L then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | op => ⟨op, g.inputs⟩

def dualGates (L : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dualGate L g :: dualGates (L + 1) gs

theorem dualGates_length (L : ℕ) (gs : List Gate) : (dualGates L gs).length = gs.length := by
  induction gs generalizing L with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

theorem dualGate_ok (L : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate L g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dualGate L g).inputs.length ≤ 2 := by
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · exact ⟨Or.inr (Or.inl rfl), hlen⟩
    · exact ⟨Or.inl rfl, by simp⟩
  · unfold dualGate; rw [h]; dsimp only
    exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hlen⟩
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => exact ⟨Or.inr (Or.inl rfl), by simp⟩
    | cons i rest =>
      dsimp only
      split
      · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩

theorem dualGates_ok (L : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates L gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing L with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_ok L g (hgs g (by simp))
    · exact ih (L + 1) (fun x hx => hgs x (by simp [hx])) g' hg'

theorem getD_map_not (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (w.map (!·)).getD i false = !(w.getD i false) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi]
  simp

theorem dualGate_and_all (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = true) :
    (l.map fun i => (w.map (!·)).getD i false).any id = !(l.map fun i => w.getD i false).all id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
    rw [getD_map_not w i hall.1, ih hall.2]
    cases w.getD i false <;> cases (l.map fun k => w.getD k false).all id <;> rfl

theorem dualGate_and_oob (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = false) :
    (l.map fun i => w.getD i false).all id = false := by
  induction l with
  | nil => simp at hall
  | cons i l ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    by_cases hlt : i < w.length
    · simp only [List.all_cons, decide_eq_true hlt, Bool.true_and] at hall
      rw [ih hall, Bool.and_false]
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      rw [hwi, Bool.false_and]

theorem dualGate_or_aux (w : List Bool) (l : List ℕ) :
    ((l.filter (fun i => decide (i < w.length))).map fun i => (w.map (!·)).getD i false).all id =
      !(l.map fun i => w.getD i false).any id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hlt : i < w.length
    · simp only [List.filter_cons, decide_eq_true hlt, ite_true, List.map_cons, List.all_cons, List.any_cons, id_eq]
      rw [getD_map_not w i hlt, ih]
      cases w.getD i false <;> cases (l.map fun k => w.getD k false).any id <;> rfl
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      simp only [List.filter_cons, decide_eq_false hlt, ite_false, List.map_cons, List.any_cons, id_eq]
      rw [hwi, Bool.false_or]
      exact ih

theorem dualGate_eval (w : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · rename_i hall
      exact dualGate_and_all w g.inputs hall
    · rename_i hall
      have hfalse : g.inputs.all (fun i => decide (i < w.length)) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [GateOp.eval, List.map_nil, List.all_nil, dualGate_and_oob w g.inputs hfalse, Bool.not_false]
  · unfold dualGate; rw [h]; dsimp only
    exact dualGate_or_aux w g.inputs
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i rest =>
      dsimp only
      split
      · rename_i hlt
        simp only [GateOp.eval, List.map_cons, List.headD_cons, getD_map_not w i hlt, Bool.not_not]
      · rename_i hlt
        have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        rw [hwi]; rfl

theorem dualGates_wires (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    ∀ w : List Bool,
      wiresFrom (dualGates w.length gs) (w.map (!·)) = (wiresFrom gs w).map (!·) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have hg := hgs g (by simp)
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hx => hgs g' (by simp [hx])
    change wiresFrom (dualGates (w.length + 1) gs)
      (w.map (!·) ++ [(dualGate w.length g).op.eval
        ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false)]) =
      (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).map (!·)
    rw [dualGate_eval w g hg]
    have hstep : w.map (!·) ++ [!(g.op.eval (g.inputs.map fun i => w.getD i false))] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by simp
    rw [hstep]
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
    rw [← hlen]
    exact ih hrest _

theorem wiresFrom_length (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = _
    rw [ih]; simp; omega

theorem dual_size {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true) (s : ℕ)
    (h : HasCircuitSize n f s) : HasCircuitSize n (fun x => !(f (fun i => !x i))) s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hf
    have he := hev x0
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn x0)).length = _
      rw [wiresFrom_length]; simp
    have hdef : C.eval (List.ofFn x0) = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    rw [hdef] at he
    exact Bool.noConfusion (he.trans hx0)
  refine ⟨⟨dualGates n C.gates, C.output⟩, dualGates_ok n C.gates hfan, ?_, ?_⟩
  · simpa [Circuit.size, dualGates_length] using hsz
  · intro x
    let y : Fin n → Bool := fun i => !x i
    have hxy : List.ofFn x = (List.ofFn y).map (!·) := by
      rw [List.map_ofFn]
      congr 1; funext i; simp [y]
    have hw : (⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x) =
        (C.wires (List.ofFn y)).map (!·) := by
      change wiresFrom (dualGates n C.gates) (List.ofFn x) = (wiresFrom C.gates (List.ofFn y)).map (!·)
      rw [hxy]
      have hdg : dualGates n C.gates = dualGates (List.ofFn y).length C.gates := by simp
      rw [hdg]
      exact dualGates_wires C.gates (fun g hg => (hfan g hg).1) (List.ofFn y)
    have hlen : (C.wires (List.ofFn y)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn y)).length = _
      rw [wiresFrom_length]; simp
    change ((⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x)).getD C.output false = !(f y)
    rw [hw, getD_map_not _ _ (by rw [hlen]; exact hout)]
    exact congrArg (!·) (hev y)

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_eval {n m : ℕ} (p : Fin n → Fin m) (C : Circuit) (x : Fin m → Bool) :
    (relabel n m p C).eval (List.ofFn x) = C.eval (List.ofFn (fun i => x (p i))) := by
  have h : Rel n m p (List.ofFn (fun i => x (p i))) (List.ofFn x) := by
    refine ⟨by simp, by simp [Nat.add_comm], ?_⟩
    intro i
    unfold wmap
    split
    · rename_i hi
      rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    · rename_i hi
      have hn : n ≤ i := Nat.le_of_not_lt hi
      have hm : m ≤ i - n + m := by omega
      rw [List.getD_eq_default (List.ofFn x) false (by simpa using hm),
        List.getD_eq_default (List.ofFn (fun i => x (p i))) false (by simpa using hn)]
  exact (rel_fold n m p C.gates _ _ h).2.2 C.output

theorem rel_fan {n m : ℕ} (p : Fin n → Fin m) (C : Circuit) (h : FanInTwo C) :
    FanInTwo (relabel n m p C) := by
  intro g hg
  obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hg
  simpa [relGate] using h old hm

theorem rel_mono {n m : ℕ} (p : Fin n → Fin m) (C : Circuit) (h : Monotone2 C) :
    Monotone2 (relabel n m p C) := by
  intro g hg
  obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hg
  simpa [relGate] using h old hm

theorem rel_size {n m : ℕ} (p : Fin n → Fin m) (C : Circuit) :
    (relabel n m p C).size = C.size := by
  simp [relabel, Circuit.size]

theorem perm_size {n m : ℕ} (p : Fin n → Fin m) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (h : HasCircuitSize n f s) : HasCircuitSize m (fun x => f (fun i => x (p i))) s := by
  obtain ⟨C, hc, hs, he⟩ := h
  exact ⟨relabel n m p C, rel_fan p C hc, (rel_size p C).symm ▸ hs,
    fun x => (rel_eval p C x).trans (he _)⟩

theorem dual_gate_mono (n : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate n g).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      (dualGate n g).inputs.length ≤ 2 := by
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · exact ⟨Or.inr rfl, hlen⟩
    · exact ⟨Or.inl rfl, by simp⟩
  · unfold dualGate; rw [h]; dsimp only
    exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hlen⟩

theorem dual_mono (n : ℕ) (C : Circuit) (h : Monotone2 C) :
    Monotone2 (⟨dualGates n C.gates, C.output⟩ : Circuit) := by
  obtain ⟨gates, out⟩ := C
  change ∀ g ∈ gates, _ at h
  change ∀ g ∈ dualGates n gates, _
  induction gates generalizing n with
  | nil => simp [dualGates]
  | cons g gs ih =>
    intro a ha
    simp only [dualGates, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact dual_gate_mono n g (h g (by simp))
    · exact ih (n+1) (fun b hb => h b (by simp [hb])) a ha

theorem mono_dual {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true)
    (s : ℕ)
    (h : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool,
      C.eval (List.ofFn x) = !(f (fun i => !x i)) := by
  obtain ⟨C, hm, hsz, hev⟩ := h
  have hfan : FanInTwo C := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hm g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    exact ⟨hop.imp id Or.inl, hlen⟩
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hf
    have he := hev x0
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn x0)).length = _
      rw [wiresFrom_length]; simp
    have hdef : C.eval (List.ofFn x0) = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    rw [hdef] at he
    exact Bool.noConfusion (he.trans hx0)
  refine ⟨⟨dualGates n C.gates, C.output⟩, dual_mono n C hm, ?_, ?_⟩
  · simpa [Circuit.size, dualGates_length] using hsz
  · intro x
    let y : Fin n → Bool := fun i => !x i
    have hxy : List.ofFn x = (List.ofFn y).map (!·) := by
      rw [List.map_ofFn]
      congr 1; funext i; simp [y]
    have hw : (⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x) =
        (C.wires (List.ofFn y)).map (!·) := by
      change wiresFrom (dualGates n C.gates) (List.ofFn x) = (wiresFrom C.gates (List.ofFn y)).map (!·)
      rw [hxy]
      have hdg : dualGates n C.gates = dualGates (List.ofFn y).length C.gates := by simp
      rw [hdg]
      exact dualGates_wires C.gates (fun g hg => (hfan g hg).1) (List.ofFn y)
    have hlen : (C.wires (List.ofFn y)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn y)).length = _
      rw [wiresFrom_length]; simp
    change ((⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x)).getD C.output false = !(f y)
    rw [hw, getD_map_not _ _ (by rw [hlen]; exact hout)]
    exact congrArg (!·) (hev y)

def a (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276808424 * 2 ^ 32 + 4270366720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def b (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276808392 * 2 ^ 32 + 4203274368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def p (i : Fin 6) : Fin 6 := ![0, 3, 5, 4, 2, 1] i
def q (i : Fin 6) : Fin 6 := ![0, 5, 4, 1, 3, 2] i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem a_to_b : (fun x => !(a (fun i => !x (q i)))) = b := by
  funext x
  exact (show ∀ y : Fin 6 → Bool, Bool.not (a (fun i => !y (q i))) = b y by decide +kernel) x

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem b_to_a : (fun x => !(b (fun i => !x (p i)))) = a := by
  funext x
  exact (show ∀ y : Fin 6 → Bool, Bool.not (b (fun i => !y (p i))) = a y by decide +kernel) x

theorem transfer
    (sol : ∀ s, HasCircuitSize 6 b s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = b x) :
    ∀ s, HasCircuitSize 6 a s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = a x := by
  intro s hs
  have aTrue : ∃ x, a x = true := ⟨fun _ => true, by decide +kernel⟩
  have bTrue : ∃ x, b x = true := ⟨fun _ => true, by decide +kernel⟩
  have h := perm_size q (fun x => !(a (fun i => !x i))) s (dual_size a aTrue s hs)
  rw [a_to_b] at h
  obtain ⟨C, hm, hsz, hev⟩ := mono_dual b bTrue s (sol s h)
  refine ⟨relabel 6 6 p C, rel_mono p C hm, (rel_size p C).symm ▸ hsz, ?_⟩
  intro x
  rw [rel_eval, hev]
  exact congrFun b_to_a x

end PEqualNP.Outside.L_meta_90511.Transport
theorem PEqualNP.Outside.L_meta_90511 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808424 * 2 ^ 32 + 4270366720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808424 * 2 ^ 32 + 4270366720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_90511.Transport.transfer PEqualNP.Outside.L_meta_90511.sourceSolve
