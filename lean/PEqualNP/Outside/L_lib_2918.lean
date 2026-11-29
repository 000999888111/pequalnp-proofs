import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2918_aux

open Finset

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def near {n : ℕ} (B : Edges n) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun l => (l,r) ∈ B

lemma mem_near {n} {B : Edges n} {l r : Fin n} : l ∈ near B r ↔ (l,r) ∈ B := by
  simp [near]

lemma near_sum {n} (B : Edges n) : ∑ r : Fin n, (near B r).card = B.card := by
  classical
  let f (r : Fin n) (l : Fin n) : Fin n × Fin n := (l,r)
  have h (r : Fin n) : Function.Injective (f r) := fun _ _ e => congrArg Prod.fst e
  have eq : (univ : Finset (Fin n)).biUnion (fun r => (near B r).image (f r)) = B := by
    ext ⟨l,r⟩
    simp [f, mem_near]
  conv_rhs => rw [← eq]
  rw [card_biUnion]
  · exact (sum_congr rfl fun r _ => card_image_of_injective _ (h r)).symm
  · intro a _ b _ different
    rw [Function.onFun,disjoint_left]
    rintro e ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,same⟩ := mem_image.mp hb
    exact different (congrArg Prod.snd same).symm

def avoid {n} (G : Edges n) (L R : Finset (Fin n)) : Edges n :=
  G.filter (fun e => e.1 ∉ L ∧ e.2 ∉ R)

lemma mem_avoid {n} {G : Edges n} {L R : Finset (Fin n)} {l r : Fin n} :
    (l,r) ∈ avoid G L R ↔ (l,r) ∈ G ∧ l ∉ L ∧ r ∉ R := by simp [avoid]

lemma avoid_card {n} (G : Edges n) (L R : Finset (Fin n)) :
    G.card ≤ (avoid G L R).card + (L.card + R.card) * n := by
  classical
  let gone : Edges n := G \ avoid G L R
  have incl : gone ⊆ L ×ˢ univ ∪ univ ×ˢ R := by
    intro e h
    rcases e with ⟨l,r⟩
    obtain ⟨inG,notIn⟩ := mem_sdiff.mp h
    by_cases hl : l ∈ L
    · exact mem_union_left _ (mem_product.mpr ⟨hl,mem_univ _⟩)
    · have hr : r ∈ R := by
        by_contra no
        exact notIn (mem_avoid.mpr ⟨inG,hl,no⟩)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,hr⟩)
  have goneCard := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,Fintype.card_fin,mul_comm n R.card,← add_mul] at goneCard
  have sep : (avoid G L R).card + gone.card = G.card := by
    have sub : avoid G L R ⊆ G := filter_subset _ _
    unfold gone
    rw [card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le (card_le_card sub)
  omega

lemma dense_avoid {n} (G : Edges n) (hG : n*n ≤ 3*G.card)
    (L R : Finset (Fin n)) (budget : 12*(L.card+R.card) ≤ n) :
    n*n ≤ 4*(avoid G L R).card := by
  have lost := Nat.mul_le_mul_right n budget
  rw [mul_assoc] at lost
  have whole := avoid_card G L R
  omega

def rich {n} (B : Edges n) : Finset (Fin n) :=
  univ.filter (fun r => n ≤ 8*(near B r).card)

lemma rich_mem {n} {B : Edges n} {r : Fin n} : r ∈ rich B ↔ n ≤ 8*(near B r).card := by
  simp [rich]

lemma rich_many {n} (B : Edges n) (dense : n*n ≤ 4*B.card) : n ≤ 8*(rich B).card := by
  classical
  have nearLe (r : Fin n) : (near B r).card ≤ n := by
    simpa using card_le_card (subset_univ (near B r))
  have upper : ∀ r : Fin n,
      8*(near B r).card ≤ n + (if r ∈ rich B then 8*n else 0) := by
    intro r
    by_cases yes : r ∈ rich B
    · rw [if_pos yes]; have := nearLe r; omega
    · rw [if_neg yes,add_zero]
      exact le_of_not_ge (fun h => yes (rich_mem.mpr h))
  have h := sum_le_sum (s:=univ) (fun r (_ : r ∈ univ) => upper r)
  rw [← mul_sum,near_sum,sum_add_distrib] at h
  have term : (∑ r : Fin n, if r ∈ rich B then 8*n else 0) = (rich B).card*(8*n) := by
    rw [← sum_filter]
    simp
  rw [term] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_right bad (by omega : 0 < n)
  nlinarith

lemma overlap_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : β → Finset α) (H : Finset β) (m : ℕ)
    (hH : H.card ≤ m) (small : ∀ a b, a ≠ b → ((N a) ∩ (N b)).card ≤ 1) :
    (∑ r ∈ H, (N r).card) ≤ (H.biUnion N).card + m*H.card := by
  classical
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H absent ih =>
    have smaller : H.card ≤ m := by rw [card_insert_of_notMem absent] at hH; omega
    have meet : N a ∩ H.biUnion N = H.biUnion (fun b => N a ∩ N b) := by
      ext x
      simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨ha,b,hb,hn⟩; exact ⟨b,hb,ha,hn⟩
      · rintro ⟨b,hb,ha,hn⟩; exact ⟨ha,b,hb,hn⟩
    have cardMeet : (N a ∩ H.biUnion N).card ≤ H.card := by
      rw [meet]
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (fun b hb => small a b (fun eq => absent (eq ▸ hb)))
    rw [sum_insert absent,biUnion_insert, card_insert_of_notMem absent]
    have size := ih smaller
    have merge := card_union_add_card_inter (N a) (H.biUnion N)
    rw [Nat.mul_succ]
    omega

lemma has_rectangle {n} (large : 512 ≤ n) (B : Edges n) (dense : n*n ≤ 4*B.card) :
    ∃ a b x y : Fin n, a ≠ b ∧ x ≠ y ∧ (a,x) ∈ B ∧ (a,y) ∈ B ∧ (b,x) ∈ B ∧ (b,y) ∈ B := by
  classical
  by_contra missing
  have small (x y : Fin n) (different : x ≠ y) : (near B x ∩ near B y).card ≤ 1 := by
    by_contra! h
    rcases Finset.one_lt_card.mp h with ⟨a,ha,b,hb,ne⟩
    exact missing ⟨a,b,x,y,ne,different,mem_near.mp (mem_inter.mp ha).1,
      mem_near.mp (mem_inter.mp ha).2,mem_near.mp (mem_inter.mp hb).1,mem_near.mp (mem_inter.mp hb).2⟩
  have hrich := rich_many B dense
  obtain ⟨H,hsub,hc⟩ := exists_subset_card_eq (s:=rich B) (n:=16) (by omega)
  have rows := overlap_bound (near B) H 16 hc.le small
  have univLe : (H.biUnion (near B)).card ≤ n := by
    simpa using card_le_card (subset_univ (H.biUnion (near B)))
  have lower : ∑ _r ∈ H, n ≤ ∑ r ∈ H, 8*(near B r).card :=
    sum_le_sum fun r hr => rich_mem.mp (hsub hr)
  rw [← mul_sum] at lower
  simp only [sum_const,smul_eq_mul,hc] at lower rows
  omega

lemma extendToEquiv {α : Type*} [Fintype α] [DecidableEq α] {a : ℕ}
    (ha : a ≤ Fintype.card α) (p : Fin a ↪ α) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i : Fin a, e ⟨i.val, Nat.lt_of_lt_of_le i.isLt ha⟩ = p i := by
  classical
  let img : Finset α := univ.image p
  have himg : img.card = a := by
    rw [card_image_of_injective _ p.injective, card_univ, Fintype.card_fin]
  let rest : Finset α := univ \ img
  have hrest : rest.card = Fintype.card α - a := by
    rw [show rest = univ \ img from rfl, card_sdiff, inter_univ, card_univ, himg]
  let eqR : Fin (Fintype.card α - a) ≃ ↥rest :=
    (Fin.castOrderIso hrest.symm).toEquiv.trans rest.equivFin.symm
  let g : Fin (Fintype.card α) → α := fun i =>
    if h : i.val < a then p ⟨i.val, h⟩
    else (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have := p.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨i.val, hi⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [← hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · exfalso
      have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨j.val, hj⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hval : eqR ⟨i.val - a, by have := i.isLt; omega⟩ =
          eqR ⟨j.val - a, by have := j.isLt; omega⟩ := Subtype.ext hij
      have hfin := eqR.injective hval
      have hsub : i.val - a = j.val - a := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_⟩
  simp [Equiv.ofBijective_apply, g]

lemma snoc_inj {α : Type*} {r : ℕ} {f : Fin r → α} {x : α}
    (inj : Function.Injective f) (fresh : ∀ a, f a ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro a b equal
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast b => simp only [Fin.snoc_last,Fin.snoc_castSucc] at equal
                exact (fresh b equal.symm).elim
  | cast a =>
    cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_last,Fin.snoc_castSucc] at equal
              exact (fresh a equal).elim
    | cast b => simp only [Fin.snoc_castSucc] at equal
                exact congrArg Fin.castSucc (inj equal)

abbrev Pairing (n r : ℕ) := Fin r → Fin n × Fin n

def legal {n r} (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n r) : Prop :=
  Function.Injective (fun a => (u a).1) ∧ Function.Injective (fun a => (u a).2) ∧
  ∀ a, u a ∈ avoid A L R

noncomputable def pairings {n} (A : Edges n) (L R : Finset (Fin n)) (r : ℕ) : Finset (Pairing n r) := by
  classical
  exact univ.filter (legal A L R)

lemma mem_pairings {n r} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n r} :
    u ∈ pairings A L R r ↔ legal A L R u := by
  classical
  simp [pairings]

def usedL {n r} (L : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  L ∪ univ.image (fun i => (u i).1)

def usedR {n r} (R : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  R ∪ univ.image (fun i => (u i).2)

lemma usedL_card {n r} (L : Finset (Fin n)) (u : Pairing n r) : (usedL L u).card ≤ L.card+r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma usedR_card {n r} (R : Finset (Fin n)) (u : Pairing n r) : (usedR R u).card ≤ R.card+r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma extension_legal {n r} {A : Edges n} {L R : Finset (Fin n)}
    {u : Pairing n r} {e : Fin n × Fin n} (lu : legal A L R u)
    (le : e ∈ avoid A (usedL L u) (usedR R u)) : legal A L R (Fin.snoc u e) := by
  rcases e with ⟨l,s⟩
  obtain ⟨le,lf,rf⟩ := mem_avoid.mp le
  have hleft : (fun i => (((Fin.snoc u (l,s)) : Pairing n (r+1)) i).1) = Fin.snoc (fun i => (u i).1) l := by
    funext i; cases i using Fin.lastCases <;> simp
  have hright : (fun i => (((Fin.snoc u (l,s)) : Pairing n (r+1)) i).2) = Fin.snoc (fun i => (u i).2) s := by
    funext i; cases i using Fin.lastCases <;> simp
  refine ⟨hleft.symm ▸ snoc_inj lu.1 ?_,hright.symm ▸ snoc_inj lu.2.1 ?_,?_⟩
  · intro i hi
    exact lf (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  · intro i hi
    exact rf (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact mem_avoid.mpr ⟨le,fun h => lf (mem_union_left _ h),fun h => rf (mem_union_left _ h)⟩
    | cast i => simpa using lu.2.2 i

lemma pairing_step {n r} (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+2*r) ≤ n) :
    (pairings A L R r).card*(n*n) ≤ 4*(pairings A L R (r+1)).card := by
  classical
  let choose (u : Pairing n r) := avoid A (usedL L u) (usedR R u)
  let extensions := (pairings A L R r).sigma choose
  let append : (Σ _u : Pairing n r, Fin n × Fin n) → Pairing n (r+1) := fun a => Fin.snoc a.1 a.2
  have injective : Function.Injective append := by
    rintro ⟨u,e⟩ ⟨v,f⟩ eq
    have he : e=f := by simpa [append] using congrFun eq (Fin.last r)
    have hu : u=v := by
      funext i
      simpa [append] using congrFun eq (Fin.castSucc i)
    subst u; subst e; rfl
  have valid : extensions.image append ⊆ pairings A L R (r+1) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨inPrev,inNext⟩ := mem_sigma.mp ha
    exact mem_pairings.mpr (extension_legal (mem_pairings.mp inPrev) inNext)
  have bound := card_le_card valid
  rw [card_image_of_injective _ injective, show extensions.card = ∑ u ∈ pairings A L R r, (choose u).card from card_sigma _ _] at bound
  have enough (u : Pairing n r) : n*n ≤ 4*(choose u).card := by
    apply dense_avoid A hA
    have hl := usedL_card L u
    have hr := usedR_card R u
    omega
  calc
    _ = ∑ _ ∈ pairings A L R r, n*n := by simp
    _ ≤ ∑ u ∈ pairings A L R r, 4*(choose u).card := sum_le_sum fun u _ => enough u
    _ ≤ _ := by rw [← mul_sum]; omega

lemma many_pairings {n} (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (r : ℕ) (room : 12*(L.card+R.card+2*r) ≤ n) :
    (n*n)^r ≤ 4^r*(pairings A L R r).card := by
  classical
  induction r with
  | zero =>
    have existsEmpty : (pairings A L R 0).Nonempty := ⟨Fin.elim0,mem_pairings.mpr
      ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
    simpa using card_pos.mpr existsEmpty
  | succ r ih =>
    have smaller : 12*(L.card+R.card+2*r) ≤ n := by omega
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (4^r*(pairings A L R r).card)*(n*n) := Nat.mul_le_mul_right _ (ih smaller)
      _ = 4^r*((pairings A L R r).card*(n*n)) := by ac_rfl
      _ ≤ 4^r*(4*(pairings A L R (r+1)).card) := Nat.mul_le_mul_left _ (pairing_step A hA L R smaller)
      _ = _ := by ac_rfl

def swapped {n} (B : Edges n) : Edges n := B.map (Equiv.prodComm _ _).toEmbedding

lemma mem_swapped {n} {B : Edges n} {l r : Fin n} : (r,l) ∈ swapped B ↔ (l,r) ∈ B := by
  simp [swapped, Equiv.toEmbedding_apply]

lemma swapped_card {n} (B : Edges n) : (swapped B).card = B.card := card_map _

def rich_edges {n} (B : Edges n) : Edges n := B.filter (fun e => e.2 ∈ rich B)

lemma rich_edges_many {n} (B : Edges n) (dense : n*n ≤ 4*B.card) : n*n ≤ 8*(rich_edges B).card := by
  classical
  let thin := B.filter (fun e => e.2 ∉ rich B)
  have split : (rich_edges B).card + thin.card = B.card := by
    exact card_filter_add_card_filter_not (s:=B) _
  have thinBound (r : Fin n) : 8*(near thin r).card ≤ n := by
    by_cases hr : r ∈ rich B
    · have h0 : near thin r = ∅ := by
        ext l
        simp [mem_near,thin,hr]
      simp [h0]
    · have hsmall : 8*(near B r).card ≤ n := le_of_not_ge (fun h => hr (rich_mem.mpr h))
      exact (Nat.mul_le_mul_left 8 (card_le_card (fun l hl => mem_near.mpr (mem_filter.mp (mem_near.mp hl)).1))).trans hsmall
  have bound := sum_le_sum (s:=univ) (fun r (_ : r ∈ univ) => thinBound r)
  rw [← mul_sum,near_sum] at bound
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bound
  omega

lemma some_degree {n} (B : Edges n) (dense : n*n ≤ 8*B.card) (pos : 0 < n) :
    ∃ r : Fin n, n ≤ 8*(near B r).card := by
  classical
  by_contra! no
  have h := sum_lt_sum_of_nonempty (s:=univ) (⟨⟨0,pos⟩,mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty)
    (fun r _ => no r)
  rw [← mul_sum,near_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

lemma choose_inj {α : Type*} [DecidableEq α] {k : ℕ}
    (C : Fin k → Finset α) (large : ∀ i, k ≤ (C i).card) :
    ∃ f : Fin k ↪ α, ∀ i, f i ∈ C i := by
  classical
  have hall (A : Finset (Fin k)) : A.card ≤ (A.biUnion C).card := by
    by_cases non : A.Nonempty
    · obtain ⟨i,hi⟩ := non
      have one : C i ⊆ A.biUnion C := fun a ha => mem_biUnion.mpr ⟨i,hi,ha⟩
      have count : A.card ≤ k := by simpa using card_le_card (subset_univ A)
      exact count.trans ((large i).trans (card_le_card one))
    · rw [not_nonempty_iff_eq_empty.mp non]; simp
  obtain ⟨f,fi,fm⟩ := (all_card_le_biUnion_card_iff_existsInjective' C).mp hall
  exact ⟨⟨f,fi⟩,fm⟩

lemma reserve_star {n k : ℕ} (hk : 0 < k) (large : 4096*k ≤ n) (s t : Fin n)
    (B : Edges n) (dense : n*n ≤ 3*B.card) :
    ∃ (hub : Fin n) (ray leaf : Fin k ↪ Fin n), hub ≠ s ∧
      (∀ i, ray i ≠ t ∧ leaf i ≠ s ∧ leaf i ≠ hub) ∧
      (∀ i, (hub,ray i) ∈ B ∧ (leaf i,ray i) ∈ B) := by
  classical
  let B₀ := avoid B {s} {t}
  have dense₀ : n*n ≤ 4*B₀.card := dense_avoid B dense {s} {t} (by simp; omega)
  have dense₁ : n*n ≤ 8*(swapped (rich_edges B₀)).card := by
    rw [swapped_card]; exact rich_edges_many B₀ dense₀
  obtain ⟨hub,hubBig⟩ := some_degree _ dense₁ (by omega : 0 < n)
  let R := near (swapped (rich_edges B₀)) hub
  have rBig : k ≤ R.card := by change n ≤ 8*R.card at hubBig; omega
  let ray : Fin k ↪ Fin n := (Fin.castLEEmb rBig).trans (R.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
  have ray_mem (i : Fin k) : ray i ∈ R := (R.equivFin.symm (Fin.castLEEmb rBig i)).property
  have ray_valid (i : Fin k) : (hub,ray i) ∈ B₀ ∧ ray i ∈ rich B₀ :=
    mem_filter.mp (mem_swapped.mp (mem_near.mp (ray_mem i)))
  have hhub : hub ≠ s := by
    have yes := (mem_avoid.mp (ray_valid ⟨0,hk⟩).1).2.1
    simpa using yes
  let N (i : Fin k) := (near B₀ (ray i)).erase hub
  have enough (i : Fin k) : k ≤ (N i).card := by
    have hn := rich_mem.mp (ray_valid i).2
    have remove := card_erase_add_one (mem_near.mpr (ray_valid i).1)
    change (N i).card+1 = _ at remove
    omega
  obtain ⟨leaf,leaf_valid⟩ := choose_inj N enough
  refine ⟨hub,ray,leaf,hhub,?_,?_⟩
  · intro i
    have er := mem_erase.mp (leaf_valid i)
    have notRight := (mem_avoid.mp (ray_valid i).1).2.2
    have notLeft := (mem_avoid.mp (mem_near.mp er.2)).2.1
    exact ⟨by simpa using notRight,by simpa using notLeft,er.1⟩
  · intro i
    exact ⟨(mem_avoid.mp (ray_valid i).1).1,(mem_avoid.mp (mem_near.mp (mem_erase.mp (leaf_valid i)).2)).1⟩

lemma snoc_ports {α : Type*} {r : ℕ} {f : Fin r → Bool → α} {g : Bool → α}
    (old : Function.Injective (fun x : Fin r × Bool => f x.1 x.2))
    (two : Function.Injective g) (fresh : ∀ i b c, f i b ≠ g c) :
    Function.Injective (fun x : Fin (r+1) × Bool => ((Fin.snoc f g) : Fin (r+1) → Bool → α) x.1 x.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact Prod.ext rfl (two (by simpa using same))
    | cast j => exact (fresh j c b (by simpa using same.symm)).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact (fresh i b c (by simpa using same)).elim
    | cast j =>
      have h : (i,b)=(j,c) := old (by simpa using same)
      have hc : b=c := congrArg (fun z : Fin r × Bool => z.2) h
      exact Prod.ext (congrArg Fin.castSucc (congrArg Prod.fst h)) hc

lemma reserve_switches {n r : ℕ} (large : 512 ≤ n) (B : Edges n) (dense : n*n ≤ 3*B.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+4*r) ≤ n) :
    ∃ (l rports : Fin r → Bool → Fin n), Function.Injective (fun x : Fin r × Bool => l x.1 x.2) ∧
      Function.Injective (fun x : Fin r × Bool => rports x.1 x.2) ∧
      (∀ i b, l i b ∉ L ∧ rports i b ∉ R) ∧ (∀ i b c, (l i b,rports i c) ∈ B) := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun x => x.1.elim0,fun x => x.1.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨l,rp,il,ir,safe,edges⟩ := ih (by omega)
    let FL := L ∪ univ.image (fun x : Fin r × Bool => l x.1 x.2)
    let FR := R ∪ univ.image (fun x : Fin r × Bool => rp x.1 x.2)
    have leftCard : FL.card ≤ L.card + 2*r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have rightCard : FR.card ≤ R.card + 2*r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have ample := dense_avoid B dense FL FR (by omega)
    obtain ⟨a,b,x,y,dab,dxy,ax,ay,bx,byy⟩ := has_rectangle large (avoid B FL FR) ample
    let ml (c : Bool) := bif c then b else a
    let mr (c : Bool) := bif c then y else x
    have hrect (j c : Bool) : (ml j,mr c) ∈ avoid B FL FR := by
      cases j <;> cases c <;> simp_all [ml,mr]
    have lnew (c : Bool) : ml c ∉ FL := (mem_avoid.mp (hrect c false)).2.1
    have rnew (c : Bool) : mr c ∉ FR := (mem_avoid.mp (hrect false c)).2.2
    have iln : Function.Injective ml := by intro p q h; cases p <;> cases q <;> simp_all [ml]
    have irn : Function.Injective mr := by intro p q h; cases p <;> cases q <;> simp_all [mr]
    refine ⟨Fin.snoc l ml,Fin.snoc rp mr,snoc_ports il iln ?_,snoc_ports ir irn ?_,?_,?_⟩
    · intro i j c same
      exact lnew c (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,same⟩))
    · intro i j c same
      exact rnew c (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,same⟩))
    · intro i c
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ⟨fun h => lnew c (mem_union_left _ h),fun h => rnew c (mem_union_left _ h)⟩
      | cast i => simpa using safe i c
    · intro i b c
      cases i using Fin.lastCases with
      | last => simpa using (mem_avoid.mp (hrect b c)).1
      | cast i => simpa using edges i b c

def reindex {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2*k)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin 2)) π).trans finProdFinEquiv)

lemma reindex_at {k} (π : Equiv.Perm (Fin k)) (b : Fin 2) (i : Fin k) :
    reindex π (finProdFinEquiv (b,i)) = finProdFinEquiv (b,π i) := by
  simp [reindex]

def shifted {n r} (p : Equiv.Perm (Fin r)) : Equiv.Perm (Pairing n r) where
  toFun u i := ((u i).1,(u (p i)).2)
  invFun u i := ((u i).1,(u (p.symm i)).2)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

noncomputable def family {n k} (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n (2*k)) :
    Finset (Equiv.Perm (Fin k)) := by
  classical
  exact univ.filter (fun p => legal A L R (shifted (reindex p) u))

lemma family_mem {n k} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n (2*k)}
    {π : Equiv.Perm (Fin k)} : π ∈ family A L R u ↔ legal A L R (shifted (reindex π) u) := by
  classical
  simp [family]

noncomputable def movedPairings {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    Finset (Pairing n r) := by
  classical
  exact univ.filter fun u => legal A L R (shifted p u)

lemma count_shifted {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    (movedPairings A L R p).card = (pairings A L R r).card := by
  classical
  unfold movedPairings
  refine card_bij (fun u _ => shifted p u) ?_ ?_ ?_
  · intro u h; exact mem_pairings.mpr (mem_filter.mp h).2
  · intro a _ b _ same; exact (shifted p).injective same
  · intro u h
    refine ⟨(shifted p).symm u, mem_filter.mpr ⟨mem_univ _,?_⟩, (shifted p).apply_symm_apply u⟩
    simpa using mem_pairings.mp h

lemma average_family {n k} (pos : 0 < n) (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+2*(2*k)) ≤ n) :
    ∃ u : Pairing n (2*k), k.factorial ≤ 16^k*(family A L R u).card := by
  classical
  have totals : (∑ u : Pairing n (2*k), (family A L R u).card) =
      (Fintype.card (Equiv.Perm (Fin k)))*(pairings A L R (2*k)).card := by
    calc
      _ = ∑ u : Pairing n (2*k), ∑ p : Equiv.Perm (Fin k),
           if legal A L R (shifted (reindex p) u) then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        simp [family, sum_boole]
      _ = ∑ p : Equiv.Perm (Fin k), ∑ u : Pairing n (2*k),
           if legal A L R (shifted (reindex p) u) then 1 else 0 := Finset.sum_comm
      _ = ∑ _p : Equiv.Perm (Fin k), (pairings A L R (2*k)).card := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_boole]
        simpa [movedPairings] using count_shifted A L R (reindex p)
      _ = _ := by simp
  have fcard : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by simp [Fintype.card_perm]
  have lc : Fintype.card (Pairing n (2*k)) ≤ 16^k*(pairings A L R (2*k)).card := by
    have hc := many_pairings A hA L R (2*k) room
    rw [show 4^(2*k)=16^k by rw [pow_mul]; rfl] at hc
    simpa [Fintype.card_fun,Fintype.card_prod] using hc
  by_contra! lack
  have some : (univ : Finset (Pairing n (2*k))).Nonempty := ⟨fun _ => (⟨0,pos⟩,⟨0,pos⟩),mem_univ _⟩
  have strict := sum_lt_sum_of_nonempty (s:=univ) some
    (fun (u : Pairing n (2*k)) _ => lack u)
  rw [← mul_sum,totals,fcard] at strict
  simp only [sum_const, card_univ, smul_eq_mul] at strict
  have hmul := Nat.mul_le_mul_right k.factorial lc
  have rearrange : (16^k*(pairings A L R (2*k)).card)*k.factorial =
      16^k*(k.factorial*(pairings A L R (2*k)).card) := by ac_rfl
  rw [rearrange] at hmul
  omega

lemma sender_labels {n k} (pos : 0 < n) (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+2*(2*k)) ≤ n) :
    ∃ (l r : (Fin 2 × Fin k) ↪ Fin n) (F : Finset (Equiv.Perm (Fin k))),
      k.factorial ≤ 16^k*F.card ∧ (∀ b i, l (b,i) ∉ L ∧ r (b,i) ∉ R) ∧
      ∀ π ∈ F, ∀ b i, (l (b,i),r (b,π i)) ∈ A := by
  classical
  obtain ⟨u, bound⟩ := average_family pos A hA L R room
  let F := family A L R u
  have positive : 0 < F.card := by
    by_contra! zero
    have : F.card=0 := by omega
    change k.factorial ≤ 16^k*F.card at bound
    rw [this,mul_zero] at bound
    have := Nat.factorial_pos k
    omega
  obtain ⟨p, hp⟩ := card_pos.mp positive
  have legalP := family_mem.mp hp
  have left (x : Fin (2*k)) : (u x).1 ∉ L := (mem_avoid.mp (legalP.2.2 x)).2.1
  have right (x : Fin (2*k)) : (u x).2 ∉ R := by
    have h := (mem_avoid.mp (legalP.2.2 ((reindex p).symm x))).2.2
    simpa [shifted] using h
  have leftI : Function.Injective (fun x => (u x).1) := legalP.1
  have rightI : Function.Injective (fun x => (u x).2) := by
    intro a b eq
    have pinj : Function.Injective (fun x => (shifted (reindex p) u x).2) := legalP.2.1
    have h := @pinj ((reindex p).symm a) ((reindex p).symm b) (by simpa [shifted] using eq)
    exact (reindex p).symm.injective h
  let l := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).1,leftI⟩
  let r := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).2,rightI⟩
  refine ⟨l,r,F,bound,fun b i => ⟨left _,right _⟩,?_⟩
  intro π hπ b i
  have h := (mem_avoid.mp ((family_mem.mp hπ).2.2 (finProdFinEquiv (b,i)))).1
  simpa [l,r,shifted,reindex_at] using h

def Joins {α : Type*} (e : α × α) (a b : α ⊕ α) : Prop :=
  (a = Sum.inl e.1 ∧ b = Sum.inr e.2) ∨ (a = Sum.inr e.2 ∧ b = Sum.inl e.1)

structure ThreePaths (α : Type*) where
  len : Fin 3 → ℕ
  nonzero : ∀ i, 0 < len i
  node : (Σ i, Fin (len i+1)) ↪ α ⊕ α
  edge : (Σ i, Fin (len i)) → α × α
  joins : ∀ e, Joins (edge e) (node ⟨e.1,e.2.castSucc⟩) (node ⟨e.1,e.2.succ⟩)

namespace ThreePaths

variable {α : Type*} (P : ThreePaths α)

def before (i : Fin 3) : ℕ :=
  if i.val=0 then 0 else if i.val=1 then P.len 0+1 else P.len 0+1+(P.len 1+1)

def total : ℕ := P.len 0+1+(P.len 1+1)+(P.len 2+1)

def index (x : Σ i, Fin (P.len i+1)) : ℕ := P.before x.1+x.2.val

lemma three_cases (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  fin_cases j <;> decide

lemma index_lt_total (x : Σ i, Fin (P.len i+1)) : P.index x < P.total := by
  rcases x with ⟨j,k⟩
  have hk := k.isLt
  rcases three_cases j with rfl | rfl | rfl <;> simp [index,before,total] at * <;> omega

lemma index_injective : Function.Injective P.index := by
  rintro ⟨i,x⟩ ⟨j,y⟩ same
  have hx := x.isLt
  have hy := y.isLt
  have h : i=j := by
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases j with rfl | rfl | rfl <;> simp [index,before] at same ⊢ <;> omega
  subst j
  have val : x.val=y.val := Nat.add_left_cancel same
  cases Fin.ext val
  rfl

noncomputable def keys : (Σ i, Fin (P.len i+1)) ≃ Fin P.total := Equiv.ofBijective
  (fun x => ⟨P.index x,P.index_lt_total x⟩)
  ⟨fun _ _ e => P.index_injective (congrArg Fin.val e),by
    intro j
    have h := j.isLt
    by_cases h0 : j.val < P.len 0+1
    · exact ⟨⟨0,⟨j.val,h0⟩⟩,Fin.ext (by simp [index,before])⟩
    by_cases h1 : j.val < P.len 0+1+(P.len 1+1)
    · refine ⟨⟨1,⟨j.val-(P.len 0+1), by omega⟩⟩,Fin.ext ?_⟩
      simp [index,before]
      omega
    · refine ⟨⟨2,⟨j.val-(P.len 0+1+(P.len 1+1)), by unfold total at h; omega⟩⟩,Fin.ext ?_⟩
      simp [index,before]
      omega⟩

lemma start_inj : Function.Injective (fun e : Σ i, Fin (P.len i) =>
    (⟨e.1,e.2.castSucc⟩ : Σ i, Fin (P.len i+1))) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ same
  have eq : i=j := congrArg Sigma.fst same
  subst j
  have values := congrArg (fun (e : Σ i, Fin (P.len i+1)) => e.2.val) same
  cases Fin.ext (show x.val=y.val from values)
  rfl

lemma edge_injective : Function.Injective P.edge := by
  intro e f eq
  have left := P.joins e
  have right := P.joins f
  rw [← eq] at right
  have forward : P.node ⟨e.1,e.2.castSucc⟩ = P.node ⟨f.1,f.2.castSucc⟩ → e=f :=
    fun e => P.start_inj (P.node.injective e)
  have impossible (a : P.node ⟨e.1,e.2.castSucc⟩ = P.node ⟨f.1,f.2.succ⟩)
      (b : P.node ⟨e.1,e.2.succ⟩ = P.node ⟨f.1,f.2.castSucc⟩) : False := by
    have a' := congrArg P.index (P.node.injective a)
    have b' := congrArg P.index (P.node.injective b)
    simp only [index,Fin.val_castSucc,Fin.val_succ] at a' b'
    omega
  rcases left with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases right with ⟨c,d⟩ | ⟨c,d⟩
  · exact forward (a.trans c.symm)
  · exact (impossible (a.trans d.symm) (b.trans c.symm)).elim
  · exact (impossible (a.trans d.symm) (b.trans c.symm)).elim
  · exact forward (a.trans c.symm)

def incident (v : α ⊕ α) (e : α × α) : Prop := Sum.inl e.1 = v ∨ Sum.inr e.2 = v

lemma incident_iff (v : α ⊕ α) (e : Σ i, Fin (P.len i)) :
    incident v (P.edge e) ↔ P.node ⟨e.1,e.2.castSucc⟩ = v ∨ P.node ⟨e.1,e.2.succ⟩ = v := by
  rcases P.joins e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [incident,a,b,or_comm]

noncomputable def edges [DecidableEq α] : Finset (α×α) := univ.image P.edge

lemma local_card [DecidableEq α] : P.edges.card = P.len 0+P.len 1+P.len 2 := by
  classical
  unfold edges
  rw [card_image_of_injective _ P.edge_injective,card_univ,Fintype.card_sigma]
  simp [Fin.sum_univ_three,add_assoc]

lemma adjacent_key (x : Σ i, Fin (P.len i)) :
    (P.keys ⟨x.1,x.2.succ⟩).val = (P.keys ⟨x.1,x.2.castSucc⟩).val+1 := by
  change P.before x.1 + (x.2.val+1) = P.before x.1+x.2.val+1
  omega

end ThreePaths

namespace ThreePaths

variable {α : Type*} [DecidableEq α] (P : ThreePaths α)

noncomputable def degree (v : α ⊕ α) : ℕ := by
  classical
  exact (P.edges.filter (incident v)).card

lemma edge_mem (a : Σ i, Fin (P.len i)) : P.edge a ∈ P.edges := mem_image_of_mem _ (mem_univ _)

lemma tail_pos (j : Fin 3) (r : Fin (P.len j+1)) (a : Σ i, Fin (P.len i)) :
    incident (P.node ⟨j,r⟩) (P.edge a) ↔ a.1=j ∧ (a.2.val=r.val ∨ a.2.val+1=r.val) := by
  rw [P.incident_iff]
  constructor
  · intro eq
    rcases eq with h | h
    · have same := P.node.injective h
      exact ⟨congrArg Sigma.fst same,Or.inl (congrArg (fun v => v.2.val) same)⟩
    · have same := P.node.injective h
      exact ⟨congrArg Sigma.fst same,Or.inr (congrArg (fun v => v.2.val) same)⟩
  · rintro ⟨eq,h⟩
    rcases a with ⟨i,a⟩
    dsimp only at eq h
    subst i
    rcases h with q | q
    · exact Or.inl (congrArg (fun z : Fin (P.len j+1) => P.node ⟨j,z⟩) (Fin.ext q))
    · exact Or.inr (congrArg (fun z : Fin (P.len j+1) => P.node ⟨j,z⟩) (Fin.ext q))

lemma index_eq {a : Σ i, Fin (P.len i)} {j : Fin 3} {r : Fin (P.len j)}
    (first : a.1=j) (val : a.2.val=r.val) : a = ⟨j,r⟩ := by
  rcases a with ⟨i,a⟩
  dsimp only at first val
  subst i
  exact congrArg (Sigma.mk j) (Fin.ext val)

lemma degree_unique (v : α ⊕ α) (e : Σ i, Fin (P.len i)) (meet : incident v (P.edge e))
    (unique : ∀ a, incident v (P.edge a) → a=e) : P.degree v=1 := by
  classical
  unfold degree
  have one : P.edges.filter (incident v) = {P.edge e} := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      rw [unique a (mem_filter.mp hx).2]
      exact mem_singleton_self _
    · intro hx
      rw [mem_singleton] at hx
      subst x
      exact mem_filter.mpr ⟨P.edge_mem e,meet⟩
  rw [one,card_singleton]

def endpoint (j : Fin 3 × Bool) : α ⊕ α :=
  P.node ⟨j.1, bif j.2 then Fin.last (P.len j.1) else 0⟩

lemma endpoint_injective : Function.Injective P.endpoint := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  have tt := P.node.injective same
  have first : i=j := congrArg Sigma.fst tt
  subst j
  have rank := congrArg (fun z : Σ i, Fin (P.len i+1) => z.2.val) tt
  have pos := P.nonzero i
  cases b <;> cases c <;> simp_all [endpoint]

lemma endpoints_shape (v : α ⊕ α) : P.degree v=1 ↔ ∃ p, P.endpoint p=v := by
  classical
  have first (j : Fin 3) : P.degree (P.node ⟨j,0⟩)=1 := by
    let e : Σ i, Fin (P.len i) := ⟨j,⟨0,P.nonzero j⟩⟩
    apply P.degree_unique _ e ((P.tail_pos j 0 e).mpr ⟨rfl,Or.inl rfl⟩)
    intro a meets
    obtain ⟨eq,ind⟩ := (P.tail_pos j 0 a).mp meets
    exact P.index_eq eq (by simp at ind; exact ind)
  have last (j : Fin 3) : P.degree (P.node ⟨j,Fin.last (P.len j)⟩)=1 := by
    let e : Σ i, Fin (P.len i) := ⟨j,⟨P.len j-1,by have := P.nonzero j; omega⟩⟩
    have post : e.2.val+1 = (Fin.last (P.len j)).val := by
      have := P.nonzero j
      change P.len j-1+1=P.len j
      omega
    apply P.degree_unique _ e ((P.tail_pos j _ e).mpr ⟨rfl,Or.inr post⟩)
    intro a meets
    obtain ⟨eq,ind⟩ := (P.tail_pos j _ a).mp meets
    have lb : a.2.val < P.len j := eq ▸ a.2.isLt
    refine P.index_eq eq ?_
    change a.2.val=P.len j-1
    simp only [Fin.val_last] at ind
    omega
  constructor
  · intro deg
    have hit : (P.edges.filter (incident v)).Nonempty := by
      apply card_pos.mp
      have : (P.edges.filter (incident v)).card=1 := deg
      omega
    obtain ⟨e,he⟩ := hit
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    have vertex : ∃ x, P.node x=v := by
      rcases (P.incident_iff v i).mp (mem_filter.mp he).2 with h | h
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
    obtain ⟨⟨j,r⟩,rfl⟩ := vertex
    by_cases zero : r.val=0
    · exact ⟨(j,false),congrArg (fun t : Fin (P.len j+1) => P.node ⟨j,t⟩) (Fin.ext zero.symm)⟩
    by_cases fin : r.val=P.len j
    · exact ⟨(j,true),congrArg (fun t : Fin (P.len j+1) => P.node ⟨j,t⟩) (Fin.ext fin.symm)⟩
    have below := r.isLt
    let a : Σ i, Fin (P.len i) := ⟨j,⟨r.val-1,by omega⟩⟩
    let b : Σ i, Fin (P.len i) := ⟨j,⟨r.val,by omega⟩⟩
    have diff : a≠b := by
      intro same
      have hv := congrArg (fun z : Σ i, Fin (P.len i) => z.2.val) same
      change r.val-1=r.val at hv
      omega
    have aHit : P.edge a ∈ P.edges.filter (incident (P.node ⟨j,r⟩)) :=
      mem_filter.mpr ⟨P.edge_mem a,(P.tail_pos j r a).mpr ⟨rfl,Or.inr (by change r.val-1+1=r.val; omega)⟩⟩
    have bHit : P.edge b ∈ P.edges.filter (incident (P.node ⟨j,r⟩)) :=
      mem_filter.mpr ⟨P.edge_mem b,(P.tail_pos j r b).mpr ⟨rfl,Or.inl rfl⟩⟩
    have two := one_lt_card.mpr ⟨_,aHit,_,bHit,fun same => diff (P.edge_injective same)⟩
    change (P.edges.filter (incident (P.node ⟨j,r⟩))).card=1 at deg
    omega
  · rintro ⟨⟨j,b⟩,rfl⟩
    cases b
    · exact first j
    · exact last j

lemma endpoint_count [Fintype α] :
    (univ.filter (fun v : α ⊕ α => P.degree v=1)).card=6 := by
  classical
  have exactEnds : univ.filter (fun v : α ⊕ α => P.degree v=1) = univ.image P.endpoint := by
    ext v
    simp [P.endpoints_shape]
  rw [exactEnds,card_image_of_injective _ P.endpoint_injective]
  simp

end ThreePaths

lemma path_order {n : ℕ} (P : ThreePaths (Fin n)) :
    ∃ f : (Fin n ⊕ Fin n) ≃ Fin (2*n), ∀ e ∈ P.edges,
      Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val=1 := by
  classical
  let p := P.keys.symm.toEmbedding.trans P.node
  have room : P.total ≤ Fintype.card (Fin n ⊕ Fin n) := by
    simpa using Fintype.card_le_of_injective p p.injective
  obtain ⟨extend,onPath⟩ := extendToEquiv room p
  have card : Fintype.card (Fin n ⊕ Fin n) = 2*n := by simp [two_mul]
  let f := extend.symm.trans (finCongr card)
  have indexAt (x : Σ i, Fin (P.len i+1)) : (f (P.node x)).val = (P.keys x).val := by
    have isNode := onPath (P.keys x)
    have isNode' : extend ⟨(P.keys x).val,Nat.lt_of_lt_of_le (P.keys x).isLt room⟩ = P.node x := by
      simpa [p] using isNode
    have moved := congrArg extend.symm isNode'
    symm
    simpa [f] using congrArg Fin.val moved
  refine ⟨f,?_⟩
  intro e he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  have adj := P.adjacent_key x
  rcases P.joins x with ⟨a,b⟩ | ⟨a,b⟩
  · rw [← a,← b,indexAt,indexAt,adj]
    simp [Nat.dist]
  · rw [← a,← b,indexAt,indexAt,adj]
    simp [Nat.dist]

def Good {α : Type*} (s t : α) (D : Finset (α × α)) : Prop :=
  ∃ (c p : Fin 3) (l r : α → Fin 3), c≠p ∧ l s≠p ∧ r t≠p ∧
    (∀ i, l i≠c ∧ r i≠c) ∧ ∀ e ∈ D, l e.1≠r e.2

namespace ThreePaths

variable {α : Type*} [DecidableEq α] (P : ThreePaths α)

lemma flag_constant (q : α ⊕ α → Prop)
    (agree : ∀ a : Σ j, Fin (P.len j), q (P.node ⟨a.1,a.2.castSucc⟩) ↔ q (P.node ⟨a.1,a.2.succ⟩))
    (j : Fin 3) (r : Fin (P.len j+1)) : q (P.node ⟨j,0⟩) ↔ q (P.node ⟨j,r⟩) := by
  induction r using Fin.induction with
  | zero => rfl
  | succ r ih => exact ih.trans (agree ⟨j,r⟩)

lemma good_of_different {s t : α} {i j : Fin 3} {a : Fin (P.len i+1)} {b : Fin (P.len j+1)}
    (source : P.node ⟨i,a⟩ = Sum.inl s) (sink : P.node ⟨j,b⟩ = Sum.inr t) (diff : i≠j) :
    Good s t P.edges := by
  classical
  let onSource (v : α ⊕ α) := ∃ d : Fin (P.len i+1), P.node ⟨i,d⟩=v
  let l (x : α) : Fin 3 := if onSource (Sum.inl x) then 1 else 0
  let r (x : α) : Fin 3 := if onSource (Sum.inr x) then 0 else 1
  have sourceFlag : onSource (Sum.inl s) := ⟨a,source⟩
  have sinkFlag : ¬ onSource (Sum.inr t) := by
    rintro ⟨d,k⟩
    exact diff (congrArg Sigma.fst (P.node.injective (k.trans sink.symm)))
  refine ⟨2,0,l,r,by decide,by simp [l,sourceFlag],by simp [r,sinkFlag],?_,?_⟩
  · intro v
    constructor
    · unfold l; split <;> decide
    · unfold r; split <;> decide
  · intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    have onPath (k : Fin (P.len z.1+1)) : onSource (P.node ⟨z.1,k⟩) ↔ i=z.1 := by
      constructor
      · rintro ⟨_,h⟩; exact congrArg Sigma.fst (P.node.injective h)
      · intro h; subst i; exact ⟨k,rfl⟩
    have edgeFlag : onSource (Sum.inl (P.edge z).1) ↔ onSource (Sum.inr (P.edge z).2) := by
      rcases P.joins z with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [← x,← y,onPath,onPath]
    by_cases yes : onSource (Sum.inl (P.edge z).1)
    · simp [l,r,yes,edgeFlag.mp yes]
    · have no : ¬ onSource (Sum.inr (P.edge z).2) := fun h => yes (edgeFlag.mpr h)
      simp [l,r,yes,no]

lemma not_good_of_same {s t : α} {i : Fin 3} {a b : Fin (P.len i+1)}
    (source : P.node ⟨i,a⟩ = Sum.inl s) (sink : P.node ⟨i,b⟩ = Sum.inr t) : ¬ Good s t P.edges := by
  classical
  rintro ⟨c,p,l,r,cp,ls,rt,avoidC,proper⟩
  let flag : α ⊕ α → Prop := Sum.elim (fun u => l u=p) (fun v => r v≠p)
  have stable (e : Σ j, Fin (P.len j)) :
      flag (P.node ⟨e.1,e.2.castSucc⟩) ↔ flag (P.node ⟨e.1,e.2.succ⟩) := by
    have ne := proper _ (P.edge_mem e)
    have lc := (avoidC (P.edge e).1).1
    have rc := (avoidC (P.edge e).2).2
    have dis : l (P.edge e).1=p ↔ r (P.edge e).2≠p := by
      constructor
      · intro h rh; exact ne (h.trans rh.symm)
      · intro h
        by_contra hp
        have ncp := fun h : c.val=p.val => cp (Fin.ext h)
        have h₁ := fun h : (l (P.edge e).1).val=c.val => lc (Fin.ext h)
        have h₂ := fun h : (r (P.edge e).2).val=c.val => rc (Fin.ext h)
        have h₃ := fun h : (l (P.edge e).1).val=p.val => hp (Fin.ext h)
        have h₄ := fun h' : (r (P.edge e).2).val=p.val => h (Fin.ext h')
        have h₅ := fun h : (l (P.edge e).1).val=(r (P.edge e).2).val => ne (Fin.ext h)
        have hc := c.isLt; have hp' := p.isLt
        have hl := (l (P.edge e).1).isLt; have hr := (r (P.edge e).2).isLt
        omega
    rcases P.joins e with ⟨x,y⟩ | ⟨x,y⟩
    · simpa [x,y,flag] using dis
    · simpa [x,y,flag] using dis.symm
  have unified := (P.flag_constant flag stable i a).symm.trans (P.flag_constant flag stable i b)
  rw [source,sink] at unified
  exact ls (unified.mpr rt)

end ThreePaths

abbrev Key (k : ℕ) := Fin 2 ⊕ (Fin 8 × Fin k)
abbrev Vtx (k : ℕ) := Key k ⊕ Key k
abbrev ESet (k : ℕ) := Finset (Key k × Key k)

def tag {k} (p : Fin 8) (i : Fin k) : Key k := Sum.inr (p,i)
def left {k} (p : Fin 8) (i : Fin k) : Vtx k := Sum.inl (tag p i)
def right {k} (p : Fin 8) (i : Fin k) : Vtx k := Sum.inr (tag p i)

def sw₁ (b : Bool) : Fin 8 := bif b then 5 else 4
def sw₂ (b : Bool) : Fin 8 := bif b then 7 else 6
def bit {k} (Y : Finset (Fin k)) (i : Fin k) : Bool := decide (i ∈ Y)

def strip {α : Type*} [DecidableEq α] {k} (rows : Fin k → Finset α) : Finset α := univ.biUnion rows

lemma strip_mem {α : Type*} [DecidableEq α] {k} {rows : Fin k → Finset α} {x : α} (i : Fin k)
    (h : x ∈ rows i) : x ∈ strip rows := mem_biUnion.mpr ⟨i,mem_univ _,h⟩

lemma strip_card {α : Type*} [DecidableEq α] {k} (rows : Fin k → Finset α) (m : ℕ)
    (h : ∀ i, (rows i).card ≤ m) : (strip rows).card ≤ k*m := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s:=univ) (fun i (_ : i ∈ univ) => h i)

def localFixed {k} (i : Fin k) : ESet k := {
  (tag 0 i,tag 2 i), (tag 2 i,tag 3 i), (tag 1 i,tag 3 i),
  (tag 3 i,tag 4 i), (tag 3 i,tag 0 i), (tag 6 i,tag 1 i), (tag 7 i,tag 5 i)}

def joinsCols {k} (a : Fin (k-1) × Bool) : Key k × Key k :=
  (tag (sw₁ a.2) ⟨a.1.val+1,by have := a.1.isLt; omega⟩,
   tag (sw₂ a.2) ⟨a.1.val,by have := a.1.isLt; omega⟩)

def fixed {k} (hk : 0 < k) : ESet k :=
  strip localFixed ∪ (univ.image joinsCols) ∪
  {(Sum.inl 0,Sum.inl 1),(Sum.inl 1,Sum.inl 1),(tag 4 ⟨0,hk⟩,Sum.inl 0)}

def sent {k} (π : Equiv.Perm (Fin k)) : ESet k :=
  strip fun i => {(tag 0 i,tag 0 (π i)),(tag 1 i,tag 1 (π i))}

def switches {k} (Y : Finset (Fin k)) : ESet k :=
  strip fun j =>
    {(tag 4 j,tag (sw₁ (bit Y j)) j),(tag 5 j,tag (sw₁ (!(bit Y j))) j),
     (tag (sw₂ (bit Y j)) j,tag 6 j),(tag (sw₂ (!(bit Y j))) j,tag 7 j)}

def rayArm {k} (i j : Fin k) : Key k × Key k :=
  (if j=i then Sum.inl 1 else tag 2 j,tag 2 j)

def query {k} (i : Fin k) (Y : Finset (Fin k)) : ESet k := switches Y ∪ univ.image (rayArm i)

def broken {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) : ESet k :=
  fixed hk ∪ sent π ∪ query i Y

def whole {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) : ESet k :=
  fixed hk ∪ sent π ∪ switches Y ∪ univ.image (fun i => (tag 2 i,tag 2 i))

lemma broken_card {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    (broken hk π i Y).card ≤ 16*k+1 := by
  have locals : (strip (localFixed (k:=k))).card ≤ k*7 := by
    apply strip_card
    intro j
    simpa [localFixed] using (List.toFinset_card_le (l :=
      [(tag 0 j,tag 2 j),(tag 2 j,tag 3 j),(tag 1 j,tag 3 j),(tag 3 j,tag 4 j),
       (tag 3 j,tag 0 j),(tag 6 j,tag 1 j),(tag 7 j,tag 5 j)]))
  have wires : (univ.image (joinsCols (k:=k))).card ≤ 2*(k-1) := by
    exact card_image_le.trans (by simp [mul_comm])
  have pin : ({(Sum.inl 0,Sum.inl 1),(Sum.inl 1,Sum.inl 1),(tag 4 ⟨0,hk⟩,Sum.inl 0)} : ESet k).card ≤ 3 := by
    repeat apply (card_insert_le _ _).trans
    simp
  have a : (fixed hk).card ≤ 9*k+1 := by
    unfold fixed
    refine (card_union_le _ _).trans ?_
    have := card_union_le (strip (localFixed (k:=k))) (univ.image joinsCols)
    omega
  have b : (sent π).card ≤ 2*k := by
    unfold sent
    rw [mul_comm]
    apply strip_card
    intro j
    exact (card_insert_le _ _).trans (by simp)
  have c : (switches Y).card ≤ 4*k := by
    unfold switches
    rw [mul_comm]
    apply strip_card
    intro j
    simpa using (List.toFinset_card_le (l :=
      [(tag 4 j,tag (sw₁ (bit Y j)) j),(tag 5 j,tag (sw₁ (!(bit Y j))) j),
       (tag (sw₂ (bit Y j)) j,tag 6 j),(tag (sw₂ (!(bit Y j))) j,tag 7 j)]))
  have d : (univ.image (rayArm i)).card ≤ k := card_image_le.trans (by simp)
  have e : (query i Y).card ≤ 5*k := by
    unfold query
    exact (card_union_le _ _).trans (by omega)
  unfold broken
  refine (card_union_le _ _).trans ?_
  have f := card_union_le (fixed hk) (sent π)
  omega

lemma fixed_whole {k} {hk : 0 < k} {π : Equiv.Perm (Fin k)} {Y : Finset (Fin k)} {e : Key k × Key k}
    (h : e ∈ fixed hk) : e ∈ whole hk π Y :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ h))

lemma sent_whole {k} {hk : 0 < k} {π : Equiv.Perm (Fin k)} {Y : Finset (Fin k)} {e : Key k × Key k}
    (h : e ∈ sent π) : e ∈ whole hk π Y :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ h))

lemma switch_whole {k} {hk : 0 < k} {π : Equiv.Perm (Fin k)} {Y : Finset (Fin k)} {e : Key k × Key k}
    (h : e ∈ switches Y) : e ∈ whole hk π Y :=
  mem_union_left _ (mem_union_right _ h)

lemma whole_pair {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k))
    {e : Key k × Key k} (h : e ∈ whole hk π Y) : e ∈ broken hk π i Y ∨ e=(tag 2 i,tag 2 i) := by
  simp only [whole,mem_union] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (mem_union_left _ (mem_union_left _ h))
  · exact Or.inl (mem_union_left _ (mem_union_right _ h))
  · exact Or.inl (mem_union_right _ (mem_union_left _ h))
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases target : j=i
    · exact Or.inr (by rw [target])
    · apply Or.inl
      apply mem_union_right
      apply mem_union_right
      exact mem_image.mpr ⟨j,mem_univ _,by simp [rayArm,target]⟩

def Adj {k} (D : ESet k) (x y : Vtx k) : Prop := ∃ e ∈ D, Joins e x y

lemma lr {k} {D : ESet k} {l r : Key k} (h : (l,r) ∈ D) : Adj D (Sum.inl l) (Sum.inr r) :=
  ⟨_,h,Or.inl ⟨rfl,rfl⟩⟩

lemma rl {k} {D : ESet k} {l r : Key k} (h : (l,r) ∈ D) : Adj D (Sum.inr r) (Sum.inl l) :=
  ⟨_,h,Or.inr ⟨rfl,rfl⟩⟩

def block {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k) : List (Vtx k) :=
  let c := xor b (bit Y j)
  let i := π.symm j
  [left (sw₁ b) j,right (sw₁ c) j] ++
  (bif c then [left 7 j] else
    [left 3 j,right 0 j,left 0 i,right 2 i,left 2 i,right 3 i,left 1 i,right 1 j,left 6 j]) ++
  [right (sw₂ b) j]

def owner {k} (π : Equiv.Perm (Fin k)) : Vtx k → Option (Fin k)
  | Sum.inl (Sum.inr (r,i)) => some (if r.val<3 then π i else i)
  | Sum.inr (Sum.inr (r,i)) => some (if r.val=2 ∨ r.val=3 then π i else i)
  | _ => none

def railCore {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) : List (Vtx k) :=
  (List.finRange k).flatMap (block π Y b)

def pref {k} (b : Bool) : List (Vtx k) := bif b then [] else [Sum.inr (Sum.inl 0)]

def rail {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) : List (Vtx k) :=
  pref b ++ railCore π Y b

lemma block_owner {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k)
    {v : Vtx k} (mem : v ∈ block π Y b j) : owner π v=some j := by
  cases b <;> cases eq : bit Y j <;>
    simp [block,eq,sw₁,sw₂,left,right,tag] at mem <;>
    rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [owner]

lemma block_nodup {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k) :
    (block π Y b j).Nodup := by
  cases b <;> cases eq : bit Y j <;> simp [block,eq,sw₁,sw₂,left,right,tag]

lemma block_disjoint {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b c : Bool) (j j' : Fin k)
    (different : j≠j' ∨ b≠c) : (block π Y b j).Disjoint (block π Y c j') := by
  intro v hv hv'
  have eq := (block_owner π Y b j hv).symm.trans (block_owner π Y c j' hv')
  obtain rfl := Option.some.inj eq
  have bc : b≠c := different.resolve_left (fun h => h rfl)
  cases b <;> cases c <;> cases hb : bit Y j <;>
    simp [block,hb,sw₁,sw₂,left,right,tag] at hv hv' bc
  all_goals first
    | rcases hv with (rfl | rfl | rfl | rfl) <;> simp_all
    | rcases hv' with (rfl | rfl | rfl | rfl) <;> simp_all

lemma core_nodup {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) :
    (railCore π Y b).Nodup := by
  unfold railCore
  refine List.nodup_flatMap.mpr ⟨fun i _ => block_nodup π Y b i,?_⟩
  exact (List.nodup_finRange k).imp (fun h => block_disjoint π Y b b _ _ (Or.inl h))

lemma core_mem_owner {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool)
    {v : Vtx k} (mem : v ∈ railCore π Y b) : ∃ j, owner π v=some j := by
  obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp mem
  exact ⟨j,block_owner π Y b j hm⟩

lemma rail_nodup {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) : (rail π Y b).Nodup := by
  cases b
  · change (Sum.inr (Sum.inl 0) :: railCore π Y false).Nodup
    refine List.nodup_cons.mpr ⟨?_,core_nodup π Y false⟩
    intro h
    obtain ⟨_,impossible⟩ := core_mem_owner π Y false h
    cases impossible
  · simpa [rail,pref] using core_nodup π Y true

lemma core_disjoint {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) {b c : Bool} (ne : b≠c) :
    (railCore π Y b).Disjoint (railCore π Y c) := by
  intro v hb hc
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨j',_,h'⟩ := List.mem_flatMap.mp hc
  exact block_disjoint π Y b c j j' (Or.inr ne) h h'

lemma rail_disjoint {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) {b c : Bool} (ne : b≠c) :
    (rail π Y b).Disjoint (rail π Y c) := by
  intro v hb hc
  rcases List.mem_append.mp hb with a | a <;> rcases List.mem_append.mp hc with d | d
  · cases b <;> cases c <;> simp_all [pref]
  · obtain ⟨j,ownerJ⟩ := core_mem_owner π Y c d
    cases b <;> simp [pref] at a <;> simp_all [owner]
  · obtain ⟨j,ownerJ⟩ := core_mem_owner π Y b a
    cases c <;> simp [pref] at d <;> simp_all [owner]
  · exact core_disjoint π Y ne a d

lemma local_whole {k} {hk : 0 < k} {π : Equiv.Perm (Fin k)} {Y : Finset (Fin k)}
    (j : Fin k) {e : Key k × Key k} (h : e∈localFixed j) : e ∈ whole hk π Y :=
  fixed_whole (mem_union_left _ (mem_union_left _ (strip_mem j h)))

lemma block_chain {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k) :
    (block π Y b j).IsChain (Adj (whole hk π Y)) := by
  let c := xor b (bit Y j)
  let i := π.symm j
  have s1 : (tag (sw₁ b) j,tag (sw₁ c) j) ∈ whole hk π Y := by
    apply switch_whole
    apply strip_mem j
    cases b <;> cases e : bit Y j <;> simp [c,sw₁,e]
  have s2 : (tag (sw₂ c) j,tag (sw₂ b) j) ∈ whole hk π Y := by
    apply switch_whole
    apply strip_mem j
    cases b <;> cases e : bit Y j <;> simp [c,sw₂,e]
  change ([left (sw₁ b) j,right (sw₁ c) j] ++
    (bif c then [left 7 j] else
      [left 3 j,right 0 j,left 0 i,right 2 i,left 2 i,right 3 i,left 1 i,right 1 j,left 6 j]) ++
    [right (sw₂ b) j]).IsChain (Adj (whole hk π Y))
  cases hc : c
  · simp only [hc,Bool.cond_false,List.cons_append,List.nil_append,List.isChain_cons_cons,List.IsChain.singleton,and_true]
    refine ⟨lr (by simpa [hc,sw₁] using s1),rl (local_whole j (by simp [localFixed,sw₁])),
      lr (local_whole j (by simp [localFixed])),?_ ,lr (local_whole i (by simp [localFixed])),?_,
      lr (local_whole i (by simp [localFixed])),rl (local_whole i (by simp [localFixed])),?_,
      rl (local_whole j (by simp [localFixed])),lr (by simpa [hc,sw₂] using s2)⟩
    · apply rl
      apply sent_whole
      exact strip_mem i (by simp [i])
    · apply rl
      exact mem_union_right _ (mem_image_of_mem (fun i => (tag 2 i,tag 2 i)) (mem_univ i))
    · apply lr
      apply sent_whole
      exact strip_mem i (by simp [i])
  · simp only [hc,Bool.cond_true,List.cons_append,List.nil_append,List.isChain_cons_cons,List.IsChain.singleton,and_true]
    exact ⟨lr (by simpa [hc,sw₁] using s1),rl (local_whole j (by simp [localFixed,sw₁])),
      lr (by simpa [hc,sw₂] using s2)⟩

lemma block_head {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k) :
    (block π Y b j).head? = some (left (sw₁ b) j) := by simp [block]

lemma block_last {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k) :
    (block π Y b j).getLast? = some (right (sw₂ b) j) := by
  cases v : xor b (bit Y j) <;> simp [block,v]

lemma rail_core_chain {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) :
    (railCore π Y b).IsChain (Adj (whole hk π Y)) := by
  unfold railCore List.flatMap
  have nonempty : [] ∉ (List.finRange k).map (block π Y b) := by
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    have := block_head π Y b i
    simp [eq] at this
  rw [List.isChain_flatten nonempty]
  refine ⟨?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact block_chain hk π Y b i
  · rw [List.isChain_map, List.isChain_iff_getElem]
    intro h hh x hx y hy
    rw [block_last] at hx
    rw [block_head] at hy
    obtain rfl := Option.mem_some_iff.mp hx
    obtain rfl := Option.mem_some_iff.mp hy
    apply rl
    apply fixed_whole
    apply mem_union_left
    apply mem_union_right
    apply mem_image.mpr
    have size : h < k-1 := by simp only [List.length_finRange] at hh; omega
    refine ⟨(⟨h,size⟩,b),mem_univ _,?_⟩
    simp [joinsCols]

lemma rail_chain {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) :
    (rail π Y b).IsChain (Adj (whole hk π Y)) := by
  cases b
  · apply List.IsChain.cons (rail_core_chain hk π Y false)
    intro v hv
    have hd : (railCore π Y false).head? = some (left 4 ⟨0,hk⟩) := by
      unfold railCore
      have nonempty : List.finRange k ≠ [] := by
        intro empty
        have length := congrArg List.length empty
        simp at length
        omega
      have h0 : (List.finRange k).head nonempty = (⟨0,hk⟩ : Fin k) := by
        rw [List.head_eq_getElem,List.getElem_finRange]
        apply Fin.ext
        rfl
      have first : List.finRange k = (⟨0,hk⟩ : Fin k) :: (List.finRange k).tail := by
        simpa only [h0] using (List.cons_head_tail nonempty).symm
      rw [first]
      simp [List.flatMap_cons,block,sw₁]
    rw [hd] at hv
    obtain rfl := Option.mem_some_iff.mp hv
    exact rl (fixed_whole (mem_union_right _ (by simp)))
  · simpa [rail,pref] using rail_core_chain hk π Y true

def cutLane {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) : Bool := bit Y (π i)

def beforeCut {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) : List (Vtx k) :=
  let b := cutLane π i Y
  let j := π i
  pref b ++ ((List.finRange k).take j.val).flatMap (block π Y b) ++
    [left (sw₁ b) j,right 4 j,left 3 j,right 0 j,left 0 i,right 2 i]

def afterCut {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) : List (Vtx k) :=
  let b := cutLane π i Y
  let j := π i
  [left 2 i,right 3 i,left 1 i,right 1 j,left 6 j,right (sw₂ b) j] ++
    ((List.finRange k).drop (j.val+1)).flatMap (block π Y b)

def hook (k : ℕ) : List (Vtx k) := [Sum.inl (Sum.inl 1),Sum.inr (Sum.inl 1),Sum.inl (Sum.inl 0)]

def route {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) : Fin 3 → List (Vtx k) :=
  ![beforeCut π i Y ++ hook k,afterCut π i Y,rail π Y (!(cutLane π i Y))]

lemma split_cols {k} (j : Fin k) :
    List.finRange k = (List.finRange k).take j.val ++ j :: (List.finRange k).drop (j.val+1) := by
  conv_lhs => rw [← List.take_append_drop j.val (List.finRange k)]
  rw [List.drop_eq_getElem_cons (l:=List.finRange k) (i:=j.val) (by simpa using j.isLt)]
  simp

lemma rail_cut {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    rail π Y (cutLane π i Y) = beforeCut π i Y ++ afterCut π i Y := by
  unfold rail railCore
  rw [split_cols (π i)]
  simp [beforeCut,afterCut,block,cutLane,sw₁,sw₂,List.flatMap_append,List.flatMap_cons,List.append_assoc]

lemma hook_not_in_rail {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) :
    (hook k).Disjoint (rail π Y b) := by
  intro v hv h
  rcases List.mem_append.mp h with h | h
  · cases b <;> simp [pref] at h
    subst v
    simp [hook] at hv
  · obtain ⟨j,ownerAt⟩ := core_mem_owner π Y b h
    simp [hook] at hv
    rcases hv with rfl | rfl | rfl <;> simp [owner] at ownerAt

lemma route_good_vertices {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    ∀ j, (route π i Y j).Nodup := by
  have split := rail_nodup π Y (cutLane π i Y)
  rw [rail_cut π i Y] at split
  have split' := List.nodup_append.mp split
  intro j
  rcases ThreePaths.three_cases j with rfl | rfl | rfl
  · simp only [route,Matrix.cons_val_zero]
    refine List.nodup_append.mpr ⟨split'.1,by simp [hook],?_⟩
    intro v hv w hw eq
    subst w
    exact hook_not_in_rail π Y _ hw (rail_cut π i Y ▸ List.mem_append_left _ hv)
  · simpa [route] using split'.2.1
  · simpa [route] using rail_nodup π Y (!(cutLane π i Y))

lemma route_disjoint {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k))
    {p q : Fin 3} (ne : p≠q) : (route π i Y p).Disjoint (route π i Y q) := by
  have split := rail_nodup π Y (cutLane π i Y)
  rw [rail_cut π i Y] at split
  have xpq := (List.nodup_append.mp split).2.2
  have neB : cutLane π i Y ≠ !(cutLane π i Y) := by cases cutLane π i Y <;> decide
  have railDisjoint := rail_disjoint π Y neB
  rw [rail_cut π i Y] at railDisjoint
  have ab : (route π i Y 0).Disjoint (route π i Y 1) := by
    intro v h0 h1
    simp only [route,Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases List.mem_append.mp h0 with h | h
    · exact xpq v h v h1 rfl
    · exact hook_not_in_rail π Y _ h (rail_cut π i Y ▸ List.mem_append_right _ h1)
  have ac : (route π i Y 0).Disjoint (route π i Y 2) := by
    intro v h0 h2
    simp only [route,Matrix.cons_val_zero, Matrix.cons_val_two] at h0 h2
    rcases List.mem_append.mp h0 with h | h
    · exact railDisjoint (List.mem_append_left _ h) h2
    · exact hook_not_in_rail π Y _ h h2
  have bc : (route π i Y 1).Disjoint (route π i Y 2) := by
    intro v h1 h2
    simp only [route,Matrix.cons_val_one, Matrix.cons_val_two] at h1 h2
    exact railDisjoint (List.mem_append_right _ h1) h2
  rcases ThreePaths.three_cases p with rfl | rfl | rfl <;>
    rcases ThreePaths.three_cases q with rfl | rfl | rfl
  all_goals first | exact (ne rfl).elim | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm

lemma block_min {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool) (j : Fin k) :
    4 ≤ (block π Y b j).length := by
  cases v : xor b (bit Y j) <;> simp [block,v]

lemma core_length_min {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (b : Bool)
    (S : List (Fin k)) : 4*S.length ≤ (S.flatMap (block π Y b)).length := by
  induction S with
  | nil => simp
  | cons j S ih =>
    have bound := block_min π Y b j
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

lemma route_long {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k))
    (j : Fin 3) : 2 ≤ (route π i Y j).length := by
  have bound : 4*k ≤ (railCore π Y (!(cutLane π i Y))).length := by
    simpa only [List.length_finRange,railCore] using core_length_min π Y (!(cutLane π i Y)) (List.finRange k)
  rcases ThreePaths.three_cases j with rfl | rfl | rfl
  · simp [route,beforeCut,hook]; omega
  · simp [route,afterCut]
  · simp [route,rail]; omega

lemma core_length_pair {k} (π : Equiv.Perm (Fin k)) (Y : Finset (Fin k)) (S : List (Fin k)) :
    (S.flatMap (block π Y false)).length + (S.flatMap (block π Y true)).length = 16*S.length := by
  induction S with
  | nil => simp
  | cons j S ih =>
    have localLen : (block π Y false j).length+(block π Y true j).length=16 := by
      cases e : bit Y j <;> simp [block,e]
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

lemma route_size {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    (route π i Y 0).length+(route π i Y 1).length+(route π i Y 2).length=16*k+4 := by
  have base : (railCore π Y false).length + (railCore π Y true).length=16*k := by
    simpa only [List.length_finRange,railCore] using core_length_pair π Y (List.finRange k)
  have full : (rail π Y false).length+(rail π Y true).length=16*k+1 := by
    simp [rail,pref]
    omega
  have lengths := congrArg List.length (rail_cut π i Y)
  simp only [List.length_append] at lengths
  have last : (rail π Y (cutLane π i Y)).length+(rail π Y (!(cutLane π i Y))).length=16*k+1 := by
    cases cutLane π i Y <;> simp_all [add_comm]
  simp [route,hook]
  omega

lemma before_has_ray {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    right 2 i ∈ beforeCut π i Y := by simp [beforeCut]

lemma after_has_leaf {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    left 2 i ∈ afterCut π i Y := by simp [afterCut]

lemma broken_chain_of_avoids {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k)
    (Y : Finset (Fin k)) (path : List (Vtx k)) (walk : path.IsChain (Adj (whole hk π Y)))
    (away : left 2 i ∉ path ∨ right 2 i ∉ path) : path.IsChain (Adj (broken hk π i Y)) := by
  rw [List.isChain_iff_getElem] at walk ⊢
  intro j hj
  obtain ⟨e,he,adj⟩ := walk j hj
  rcases whole_pair hk π i Y he with inside | rfl
  · exact ⟨e,inside,adj⟩
  · have aMem : path[j] ∈ path := List.getElem_mem _
    have bMem : path[j+1] ∈ path := List.getElem_mem _
    have both : left 2 i∈path ∧ right 2 i∈path := by
      rcases adj with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨by change _ = left 2 i at a; rwa [← a],by change _ = right 2 i at b; rwa [← b]⟩
      · exact ⟨by change _ = left 2 i at b; rwa [← b],by change _ = right 2 i at a; rwa [← a]⟩
    exact ((away.resolve_left (fun no => no both.1)) both.2).elim

lemma pin_edge {k} {hk : 0 < k} {π : Equiv.Perm (Fin k)} {i : Fin k} {Y : Finset (Fin k)}
    {e : Key k × Key k}
    (h : e ∈ ({(Sum.inl 0,Sum.inl 1),(Sum.inl 1,Sum.inl 1),(tag 4 ⟨0,hk⟩,Sum.inl 0)} : ESet k)) :
    e ∈ broken hk π i Y := mem_union_left _ (mem_union_left _ (mem_union_right _ h))

lemma hook_chain {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    (hook k).IsChain (Adj (broken hk π i Y)) := by
  simp only [hook,List.isChain_cons_cons,List.IsChain.singleton,and_true]
  exact ⟨lr (pin_edge (by simp)),rl (pin_edge (by simp))⟩

lemma route_chain {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    ∀ j, (route π i Y j).IsChain (Adj (broken hk π i Y)) := by
  have routeWhole := rail_chain hk π Y (cutLane π i Y)
  rw [rail_cut π i Y] at routeWhole
  have split := rail_nodup π Y (cutLane π i Y)
  rw [rail_cut π i Y] at split
  have sep := (List.nodup_append.mp split).2.2
  have noLeaf : left 2 i ∉ beforeCut π i Y := fun h => sep _ h _ (after_has_leaf π i Y) rfl
  have noRay : right 2 i ∉ afterCut π i Y := fun h => sep _ (before_has_ray π i Y) _ h rfl
  have second : (afterCut π i Y).IsChain (Adj (broken hk π i Y)) :=
    broken_chain_of_avoids hk π i Y _ routeWhole.right_of_append (Or.inr noRay)
  have first : (beforeCut π i Y).IsChain (Adj (broken hk π i Y)) :=
    broken_chain_of_avoids hk π i Y _ routeWhole.left_of_append (Or.inl noLeaf)
  have noAlt : left 2 i ∉ rail π Y (!(cutLane π i Y)) := by
    intro mem
    have diff : cutLane π i Y ≠ !(cutLane π i Y) := by cases cutLane π i Y <;> decide
    have onCut : left 2 i ∈ rail π Y (cutLane π i Y) := by
      rw [rail_cut π i Y]; exact List.mem_append_right _ (after_has_leaf π i Y)
    exact rail_disjoint π Y diff onCut mem
  intro j
  rcases ThreePaths.three_cases j with rfl | rfl | rfl
  · change (beforeCut π i Y ++ hook k).IsChain (Adj (broken hk π i Y))
    apply first.append (hook_chain hk π i Y)
    intro x hx y hy
    have ha : (beforeCut π i Y).getLast? = some (right 2 i) := by
      unfold beforeCut
      rw [List.getLast?_append_of_ne_nil] <;> simp
    rw [ha] at hx
    simp [hook] at hy
    obtain rfl := Option.mem_some_iff.mp hx
    subst y
    apply rl
    apply mem_union_right
    apply mem_union_right
    exact mem_image.mpr ⟨i,mem_univ _,by simp [rayArm]⟩
  · exact second
  · exact broken_chain_of_avoids hk π i Y _ (rail_chain hk π Y _) (Or.inl noAlt)

lemma source_on {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    Sum.inl (Sum.inl 0) ∈ route π i Y 0 := by simp [route,hook]

lemma sink_on {k} (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    Sum.inr (Sum.inl 0) ∈ route π i Y (bif cutLane π i Y then 2 else 0) := by
  cases e : cutLane π i Y <;> simp [route,beforeCut,rail,pref,e]

lemma paths_from_lists {α : Type*} [DecidableEq α] (D : Finset (α × α))
    (v : Fin 3 → List (α ⊕ α)) (long : ∀ j, 2 ≤ (v j).length)
    (simple : ∀ j, (v j).Nodup) (apart : ∀ a b, a≠b → (v a).Disjoint (v b))
    (chain : ∀ j, (v j).IsChain (fun x y => ∃ e∈D, Joins e x y)) :
    ∃ P : ThreePaths α, (∀ j, P.len j+1=(v j).length) ∧
      (∀ j x, (∃ p : Fin (P.len j+1), P.node ⟨j,p⟩=x) ↔ x∈v j) ∧ P.edges⊆D := by
  classical
  let len j := (v j).length-1
  have lengthEq (j : Fin 3) : len j+1=(v j).length := by dsimp [len]; have := long j; omega
  have lenPos (j : Fin 3) : 0<len j := by dsimp [len]; have := long j; omega
  let value (w : Σ j, Fin (len j+1)) := (v w.1).get (Fin.cast (lengthEq w.1) w.2)
  have value_mem (j : Fin 3) (p : Fin (len j+1)) : value ⟨j,p⟩∈v j := by
    apply List.get_mem
  have inj : Function.Injective value := by
    rintro ⟨j,p⟩ ⟨i,q⟩ same
    have ji : j=i := by
      by_contra no
      exact apart j i no (value_mem j p) (same.symm ▸ value_mem i q)
    subst i
    have loc := (List.Nodup.get_inj_iff (simple j)).mp same
    have pEq := (finCongr (lengthEq j)).injective loc
    exact congrArg (Sigma.mk j) pEq
  have hasEdge (j : Fin 3) (p : Fin (len j)) :
      ∃ e∈D, Joins e (value ⟨j,p.castSucc⟩) (value ⟨j,p.succ⟩) := by
    have main := List.isChain_iff_getElem.mp (chain j)
    exact main p.val (by rw [← lengthEq j]; have := p.isLt; omega)
  let e (x : Σ j, Fin (len j)) := (hasEdge x.1 x.2).choose
  let P : ThreePaths α := ⟨len,lenPos,⟨value,inj⟩,e,fun u => (hasEdge u.1 u.2).choose_spec.2⟩
  refine ⟨P,lengthEq,?_,?_⟩
  · intro j x
    constructor
    · rintro ⟨a,rfl⟩; exact value_mem j a
    · intro h
      obtain ⟨a,ha⟩ := List.mem_iff_get.mp h
      exact ⟨Fin.cast (lengthEq j).symm a,ha⟩
  · intro w hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    exact (hasEdge u.1 u.2).choose_spec.1

lemma rails_paths {k} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i : Fin k) (Y : Finset (Fin k)) :
    ∃ P : ThreePaths (Key k), P.edges = broken hk π i Y ∧
      P.edges.card = 16*k+1 ∧
      (∃ p : Fin (P.len 0+1), P.node ⟨0,p⟩=Sum.inl (Sum.inl 0)) ∧
      (∃ p : Fin (P.len (bif cutLane π i Y then 2 else 0)+1),
        P.node ⟨bif cutLane π i Y then 2 else 0,p⟩=Sum.inr (Sum.inl 0)) := by
  obtain ⟨P,shape,vertices,subset⟩ := paths_from_lists (broken hk π i Y) (route π i Y)
    (route_long hk π i Y) (route_good_vertices π i Y) (fun a b h => route_disjoint π i Y h)
    (route_chain hk π i Y)
  have size : P.edges.card = 16*k+1 := by
    have routeSize := route_size π i Y
    rw [← shape 0,← shape 1,← shape 2] at routeSize
    rw [P.local_card]
    omega
  have equal : P.edges = broken hk π i Y := eq_of_subset_of_card_le subset (by rw [size]; exact broken_card hk π i Y)
  exact ⟨P,equal,size,(vertices _ _).mpr (source_on π i Y),(vertices _ _).mpr (sink_on π i Y)⟩

def mergeEmb {α β γ : Type*} (f : α ↪ γ) (g : β ↪ γ) (apart : ∀ a b, f a≠g b) : α ⊕ β ↪ γ where
  toFun := Sum.elim f g
  inj' := by
    rintro (a | b) (c | d) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (apart a d h).elim
    · exact (apart c b h.symm).elim
    · exact congrArg Sum.inr (g.injective h)

def taken {α β : Type*} [Fintype α] [DecidableEq β] (f : α ↪ β) : Finset β := univ.image f

lemma taken_card {α β : Type*} [Fintype α] [DecidableEq β] (f : α ↪ β) :
    (taken f).card=Fintype.card α := by
  unfold taken
  rw [card_image_of_injective _ f.injective,card_univ]

lemma taken_mem {α β : Type*} [Fintype α] [DecidableEq β] (f : α ↪ β) (a : α) : f a∈taken f :=
  mem_image_of_mem _ (mem_univ _)

def mergeUnused {α β γ : Type*} [Fintype α] [DecidableEq γ]
    (f : α ↪ γ) (g : β ↪ γ) (fresh : ∀ b, g b∉taken f) : α⊕β ↪ γ :=
  mergeEmb f g (fun a b eq => fresh b (eq ▸ taken_mem f a))

noncomputable def unused {n r} (L : Finset (Fin n)) (room : r+L.card≤n) : Fin r ↪ Fin n := by
  classical
  have enough : r≤Lᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  exact (Fin.castLEEmb enough).trans ((Lᶜ).equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)

lemma unused_out {n r} (L : Finset (Fin n)) (room : r+L.card≤n) (a : Fin r) : unused L room a ∉ L := by
  unfold unused
  exact mem_compl.mp ((Lᶜ).equivFin.symm (Fin.castLEEmb _ a)).property

def markPair {n} (a b : Fin n) (ne : a≠b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

abbrev SwitchSlots (k : ℕ) := (Fin 2 × Fin k) × Bool
abbrev LeftHeld (k : ℕ) := (Fin 2 ⊕ Fin k) ⊕ SwitchSlots k
abbrev RightHeld (k : ℕ) := (Unit ⊕ Fin k) ⊕ SwitchSlots k
abbrev LeftLabels (k : ℕ) := (LeftHeld k ⊕ (Fin 2 × Fin k)) ⊕ Fin k
abbrev RightLabels (k : ℕ) := (RightHeld k ⊕ (Fin 2 × Fin k)) ⊕ Fin (k+1)

def leftClass {k} : Key k → LeftLabels k
  | Sum.inl p => Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))
  | Sum.inr (0,i) => Sum.inl (Sum.inr (0,i))
  | Sum.inr (1,i) => Sum.inl (Sum.inr (1,i))
  | Sum.inr (2,i) => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
  | Sum.inr (3,i) => Sum.inr i
  | Sum.inr (4,i) => Sum.inl (Sum.inl (Sum.inr ((0,i),false)))
  | Sum.inr (5,i) => Sum.inl (Sum.inl (Sum.inr ((0,i),true)))
  | Sum.inr (6,i) => Sum.inl (Sum.inl (Sum.inr ((1,i),false)))
  | Sum.inr (7,i) => Sum.inl (Sum.inl (Sum.inr ((1,i),true)))

def rightClass {k} : Key k → RightLabels k
  | Sum.inl 0 => Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))
  | Sum.inl 1 => Sum.inr (Fin.last k)
  | Sum.inr (0,i) => Sum.inl (Sum.inr (0,i))
  | Sum.inr (1,i) => Sum.inl (Sum.inr (1,i))
  | Sum.inr (2,i) => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
  | Sum.inr (3,i) => Sum.inr i.castSucc
  | Sum.inr (4,i) => Sum.inl (Sum.inl (Sum.inr ((0,i),false)))
  | Sum.inr (5,i) => Sum.inl (Sum.inl (Sum.inr ((0,i),true)))
  | Sum.inr (6,i) => Sum.inl (Sum.inl (Sum.inr ((1,i),false)))
  | Sum.inr (7,i) => Sum.inl (Sum.inl (Sum.inr ((1,i),true)))

lemma leftClass_injective (k : ℕ) : Function.Injective (@leftClass k) := by
  rintro (a | ⟨p,i⟩) (b | ⟨q,j⟩) eq
  · simpa [leftClass] using eq
  · fin_cases q <;> simp_all [leftClass]
  · fin_cases p <;> simp_all [leftClass]
  · fin_cases p <;> fin_cases q <;> simp_all [leftClass]

lemma rightClass_injective (k : ℕ) : Function.Injective (@rightClass k) := by
  rintro (a | ⟨p,i⟩) (b | ⟨q,j⟩) eq
  · fin_cases a <;> fin_cases b <;> simp_all [rightClass]
  · fin_cases a <;> fin_cases q <;> simp_all [rightClass,eq_comm (a:=Fin.last k),Fin.castSucc_ne_last]
  · fin_cases p <;> fin_cases b <;> simp_all [rightClass]
  · fin_cases p <;> fin_cases q <;> simp_all [rightClass]

structure Landed {n k : ℕ} (s t : Fin n) (A : Edges n) where
  l : Key k ↪ Fin n
  r : Key k ↪ Fin n
  F : Finset (Equiv.Perm (Fin k))
  size : k.factorial ≤ 16^k*F.card
  leftPin : l (Sum.inl 0)=s
  rightPin : r (Sum.inl 0)=t
  match0 : ∀ π ∈ F, ∀ i, (l (tag 0 i),r (tag 0 (π i)))∈A
  match1 : ∀ π ∈ F, ∀ i, (l (tag 1 i),r (tag 1 (π i)))∈A
  switch1 : ∀ j b c, (l (tag (sw₁ b) j),r (tag (sw₁ c) j))∈Aᶜ
  switch2 : ∀ j b c, (l (tag (sw₂ b) j),r (tag (sw₂ c) j))∈Aᶜ
  hub : ∀ i, (l (Sum.inl 1),r (tag 2 i))∈Aᶜ
  leaf : ∀ i, (l (tag 2 i),r (tag 2 i))∈Aᶜ

lemma landed {n k : ℕ} (hk : 0 < k) (large : 4096*k ≤ n) (s t : Fin n)
    (A : Edges n) (send : n*n ≤ 3*A.card) (recv : n*n ≤ 3*Aᶜ.card) : Nonempty (@Landed n k s t A) := by
  classical
  obtain ⟨hub,ray,leaf,hubNe,rayNe,starEdges⟩ := reserve_star hk large s t Aᶜ recv
  let beginL := mergeEmb (markPair s hub (Ne.symm hubNe)) leaf (fun a i => by
    fin_cases a
    · exact (rayNe i).2.1.symm
    · exact (rayNe i).2.2.symm)
  let beginR := mergeEmb (⟨fun _ : Unit => t,fun a b _ => Subsingleton.elim a b⟩ : Unit ↪ Fin n) ray
    (fun _ i => (rayNe i).1.symm)
  have initialL : (taken beginL).card=2+k := by rw [taken_card]; simp
  have initialR : (taken beginR).card=1+k := by rw [taken_card]; simp
  have space : 12*((taken beginL).card+(taken beginR).card+4*(2*k))≤n := by rw [initialL,initialR]; omega
  obtain ⟨ls,rs,li,ri,free,rect⟩ := reserve_switches (r:=2*k) (by omega) Aᶜ recv (taken beginL) (taken beginR) space
  let slots : SwitchSlots k ↪ Fin (2*k) × Bool := (finProdFinEquiv.prodCongr (Equiv.refl Bool)).toEmbedding
  let ls' : SwitchSlots k ↪ Fin n := slots.trans ⟨fun z => ls z.1 z.2,li⟩
  let rs' : SwitchSlots k ↪ Fin n := slots.trans ⟨fun z => rs z.1 z.2,ri⟩
  let holdL := mergeUnused beginL ls' (fun x => (free _ _).1)
  let holdR := mergeUnused beginR rs' (fun x => (free _ _).2)
  have heldL : (taken holdL).card=5*k+2 := by rw [taken_card]; simp; omega
  have heldR : (taken holdR).card=5*k+1 := by rw [taken_card]; simp; omega
  have affine : 12*((taken holdL).card+(taken holdR).card+2*(2*k))≤n := by rw [heldL,heldR]; omega
  obtain ⟨sl,sr,F,many,freeS,goodS⟩ := sender_labels (by omega : 0 < n) A send (taken holdL) (taken holdR) affine
  let loadedL := mergeUnused holdL sl (fun z => (freeS z.1 z.2).1)
  let loadedR := mergeUnused holdR sr (fun z => (freeS z.1 z.2).2)
  have spareL : k+(taken loadedL).card≤n := by rw [taken_card]; simp; omega
  have spareR : k+1+(taken loadedR).card≤n := by rw [taken_card]; simp; omega
  let leftAll := mergeUnused loadedL (unused (taken loadedL) spareL) (unused_out (taken loadedL) spareL)
  let rightAll := mergeUnused loadedR (unused (taken loadedR) spareR) (unused_out (taken loadedR) spareR)
  let l := (⟨leftClass,leftClass_injective k⟩ : Key k ↪ LeftLabels k).trans leftAll
  let r := (⟨rightClass,rightClass_injective k⟩ : Key k ↪ RightLabels k).trans rightAll
  refine ⟨⟨l,r,F,many,rfl,rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun π h i => goodS π h 0 i
  · exact fun π h i => goodS π h 1 i
  · intro j b c
    have h := rect (finProdFinEquiv (0,j)) b c
    cases b <;> cases c <;> exact h
  · intro j b c
    have h := rect (finProdFinEquiv (1,j)) b c
    cases b <;> cases c <;> exact h
  · exact fun i => (starEdges i).1
  · exact fun i => (starEdges i).2

def ThreePaths.mapLabels {α β : Type*} (P : ThreePaths α) (l r : α ↪ β) : ThreePaths β where
  len := P.len
  nonzero := P.nonzero
  node := P.node.trans (l.sumMap r)
  edge := fun x => (l.prodMap r) (P.edge x)
  joins := by
    intro x
    have old := P.joins x
    rcases old with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨congrArg (l.sumMap r) a,congrArg (l.sumMap r) b⟩
    · exact Or.inr ⟨congrArg (l.sumMap r) a,congrArg (l.sumMap r) b⟩

lemma ThreePaths.label_edges {α β : Type*} [DecidableEq α] [DecidableEq β] (P : ThreePaths α)
    (l r : α ↪ β) : (P.mapLabels l r).edges = P.edges.map (l.prodMap r) := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_map.mpr ⟨P.edge x,P.edge_mem x,rfl⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact (P.mapLabels l r).edge_mem x

lemma sent_read {k} (π : Equiv.Perm (Fin k)) (i j : Fin k) : (tag 0 i,tag 0 j)∈sent π ↔ π i=j := by
  simp [sent,strip,tag]
  exact eq_comm

lemma fixed_avoids_sent {k} (hk : 0 < k) (i j : Fin k) : (tag 0 i,tag 0 j) ∉ fixed hk := by
  simp only [fixed,mem_union,not_or]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [strip,localFixed,tag]
  · intro h
    obtain ⟨⟨u,b⟩,_,eq⟩ := mem_image.mp h
    cases b <;> simp [joinsCols,tag,sw₁,sw₂] at eq
  · simp [tag]

lemma fixed_avoids_hub {k} (hk : 0 < k) (i : Fin k) : (Sum.inl 1,tag 2 i) ∉ fixed hk := by
  simp only [fixed,mem_union,not_or]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [strip,localFixed,tag]
  · intro h
    obtain ⟨⟨u,b⟩,_,eq⟩ := mem_image.mp h
    simp [joinsCols,tag] at eq
  · simp [tag]

lemma fixed_avoids_bit {k} (hk : 0 < k) (j : Fin k) : (tag 4 j,tag 5 j) ∉ fixed hk := by
  simp only [fixed,mem_union,not_or]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [strip,localFixed,tag]
  · intro h
    obtain ⟨⟨u,b⟩,_,eq⟩ := mem_image.mp h
    cases b <;> simp [joinsCols,tag,sw₁,sw₂] at eq
  · simp [tag]

lemma query_hub_read {k} (i j : Fin k) (Y : Finset (Fin k)) : (Sum.inl 1,tag 2 j)∈query i Y ↔ j=i := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · simp [switches,strip,tag] at h
    · obtain ⟨a,_,eq⟩ := mem_image.mp h
      by_cases ai : a=i
      · have same := congrArg Prod.snd eq
        simp [rayArm,tag,ai] at same
        exact same.symm
      · simp [rayArm,tag,ai] at eq
  · rintro rfl
    apply mem_union_right
    exact mem_image.mpr ⟨j,mem_univ _,by simp [rayArm]⟩

lemma query_bit_read {k} (i j : Fin k) (Y : Finset (Fin k)) : (tag 4 j,tag 5 j)∈query i Y ↔ j∈Y := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨a,_,hm⟩ := mem_biUnion.mp h
      cases v : bit Y a <;> simp [sw₁,sw₂,v,tag] at hm
      rw [hm]
      exact of_decide_eq_true v
    · obtain ⟨a,_,eq⟩ := mem_image.mp h
      have same := congrArg Prod.snd eq
      simp [rayArm,tag] at same
  · intro h
    apply mem_union_left
    apply strip_mem j
    have v : bit Y j=true := decide_eq_true h
    simp [v,sw₁]

namespace Landed

variable {n k : ℕ} {s t : Fin n} {A : Edges n} (S : @Landed n k s t A)

def encode : Key k × Key k ↪ Fin n × Fin n := S.l.prodMap S.r

def sender (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Edges n :=
  ((fixed hk).map S.encode).filter (fun e => e∈A) ∪ (sent π).map S.encode

def receiver (hk : 0 < k) (q : Fin k × Finset (Fin k)) : Edges n :=
  ((fixed hk).map S.encode).filter (fun e => e∉A) ∪ (query q.1 q.2).map S.encode

lemma sender_read (hk : 0 < k) (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    S.encode (tag 0 i,tag 0 j)∈S.sender hk π ↔ π i=j := by
  simp [sender,fixed_avoids_sent hk i j,sent_read]

lemma receiver_read_row (hk : 0 < k) (q : Fin k × Finset (Fin k)) (j : Fin k) :
    S.encode (Sum.inl 1,tag 2 j)∈S.receiver hk q ↔ j=q.1 := by
  simp [receiver,fixed_avoids_hub hk j,query_hub_read]

lemma receiver_read_bit (hk : 0 < k) (q : Fin k × Finset (Fin k)) (j : Fin k) :
    S.encode (tag 4 j,tag 5 j)∈S.receiver hk q ↔ j∈q.2 := by
  simp [receiver,fixed_avoids_bit hk j,query_bit_read]

lemma sender_inj (hk : 0 < k) : Function.Injective (S.sender hk) := by
  intro a b same
  apply Equiv.ext
  intro i
  have ha := (S.sender_read hk a i (a i)).mpr rfl
  rw [same] at ha
  exact ((S.sender_read hk b i (a i)).mp ha).symm

lemma receiver_inj (hk : 0 < k) : Function.Injective (S.receiver hk) := by
  intro a b same
  have row := (S.receiver_read_row hk a a.1).mpr rfl
  rw [same] at row
  apply Prod.ext ((S.receiver_read_row hk b a.1).mp row)
  ext j
  rw [← S.receiver_read_bit hk a j, ← S.receiver_read_bit hk b j, same]

lemma sender_side (hk : 0 < k) (π : Equiv.Perm (Fin k)) (hπ : π∈S.F) : S.sender hk π ⊆ A := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (mem_filter.mp h).2
  · obtain ⟨q,hq,rfl⟩ := mem_map.mp h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact S.match0 π hπ i
    · exact S.match1 π hπ i

lemma receiver_side (hk : 0 < k) (q : Fin k × Finset (Fin k)) : S.receiver hk q ⊆ Aᶜ := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_compl.mpr (mem_filter.mp h).2
  · obtain ⟨e,he,rfl⟩ := mem_map.mp h
    rcases mem_union.mp he with sw | rays
    · obtain ⟨j,_,hm⟩ := mem_biUnion.mp sw
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact S.switch1 j false (bit q.2 j)
      · exact S.switch1 j true (!(bit q.2 j))
      · exact S.switch2 j (bit q.2 j) false
      · exact S.switch2 j (!(bit q.2 j)) true
    · obtain ⟨j,_,rfl⟩ := mem_image.mp rays
      by_cases eq : j=q.1
      · simpa [rayArm,eq,encode] using S.hub j
      · simpa [rayArm,eq,encode] using S.leaf j

lemma union_labels (hk : 0 < k) (π : Equiv.Perm (Fin k)) (q : Fin k × Finset (Fin k)) :
    S.sender hk π ∪ S.receiver hk q = (broken hk π q.1 q.2).map S.encode := by
  ext e
  simp only [sender,receiver,broken,Finset.map_union,mem_union,mem_filter]
  tauto

lemma rule {k n} {s t : Fin n} {A : Edges n} (S : @Landed n k s t A) (hk : 0 < k)
    (π : Equiv.Perm (Fin k)) (q : Fin k × Finset (Fin k)) :
    let D := S.sender hk π ∪ S.receiver hk q
    ((∃ f : (Fin n ⊕ Fin n) ≃ Fin (2*n), ∀ e∈D,
        Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val=1) ∧
     (univ.filter (fun v : Fin n ⊕ Fin n =>
       (D.filter (fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v)).card=1)).card=6) ∧
    D.card=16*k+1 ∧ (Good s t D ↔ π q.1∈q.2) := by
  classical
  obtain ⟨P,edges,size,⟨a,ha⟩,⟨b,hb⟩⟩ := rails_paths hk π q.1 q.2
  let R := P.mapLabels S.l S.r
  have link : S.sender hk π ∪ S.receiver hk q = R.edges := by
    dsimp only [R]
    rw [S.union_labels hk π q, P.label_edges, edges]
    rfl
  have source : R.node ⟨0,a⟩ = Sum.inl s := by
    change (S.l.sumMap S.r) (P.node ⟨0,a⟩) = Sum.inl s
    rw [ha]
    exact congrArg Sum.inl S.leftPin
  have sink : R.node ⟨bif cutLane π q.1 q.2 then 2 else 0,b⟩ = Sum.inr t := by
    change (S.l.sumMap S.r) (P.node ⟨bif cutLane π q.1 q.2 then 2 else 0,b⟩) = Sum.inr t
    rw [hb]
    exact congrArg Sum.inr S.rightPin
  dsimp only
  rw [link]
  have deg : (univ.filter fun v : Fin n ⊕ Fin n =>
      (R.edges.filter fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v).card=1).card=6 := by
    have same : (univ.filter fun v : Fin n ⊕ Fin n =>
        (R.edges.filter fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v).card=1) =
        univ.filter (fun v => R.degree v=1) := by
      ext v
      have atV : (R.edges.filter fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v).card=R.degree v := by
        unfold ThreePaths.degree
        apply congrArg Finset.card
        ext e
        simp [ThreePaths.incident]
      simp only [mem_filter,mem_univ,true_and,atV]
    exact (congrArg Finset.card same).trans R.endpoint_count
  have sz : R.edges.card=16*k+1 := by dsimp only [R]; rw [P.label_edges,card_map,size]
  refine ⟨⟨path_order R,deg⟩,sz,?_⟩
  by_cases member : π q.1∈q.2
  · have key : cutLane π q.1 q.2=true := decide_eq_true member
    have sink' : ∃ p : Fin (R.len 2+1), R.node ⟨2,p⟩=Sum.inr t := by
      have h : ∃ p : Fin (R.len (bif cutLane π q.1 q.2 then 2 else 0)+1),
          R.node ⟨bif cutLane π q.1 q.2 then 2 else 0,p⟩=Sum.inr t := ⟨b,sink⟩
      rw [key] at h
      exact h
    obtain ⟨pos,hs⟩ := sink'
    simp [member,R.good_of_different source hs (by decide : (0:Fin 3)≠2)]
  · have key : cutLane π q.1 q.2=false := decide_eq_false_iff_not.mpr member
    have sink' : ∃ p : Fin (R.len 0+1), R.node ⟨0,p⟩=Sum.inr t := by
      have h : ∃ p : Fin (R.len (bif cutLane π q.1 q.2 then 2 else 0)+1),
          R.node ⟨bif cutLane π q.1 q.2 then 2 else 0,p⟩=Sum.inr t := ⟨b,sink⟩
      rw [key] at h
      exact h
    obtain ⟨pos,hs⟩ := sink'
    simp [member,R.not_good_of_same source hs]

end Landed

noncomputable def postedCompl {n} (A : Edges n) : Edges n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Aᶜ

lemma postedCompl_eq {n} (A : Edges n) : postedCompl A=Aᶜ := by
  ext e
  simp [postedCompl]

noncomputable def postedUnion {n} (A B : Edges n) : Edges n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  A ∪ B

lemma postedUnion_eq {n} (A B : Edges n) : postedUnion A B=A∪B := by
  ext e
  simp [postedUnion]

noncomputable def postedDegrees {n} (D : Edges n) : Finset (Fin n ⊕ Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun v => (D.filter fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v).card=1

lemma postedDegrees_eq {n} (D : Edges n) : postedDegrees D =
    univ.filter (fun v : Fin n ⊕ Fin n => (D.filter fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v).card=1) := by
  ext v
  have same :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       D.filter fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v) =
      D.filter (fun e => Sum.inl e.1=v ∨ Sum.inr e.2=v) := by
    ext e
    simp only [mem_filter]
  simp only [postedDegrees,mem_filter,mem_univ,true_and,same]

end PEqualNP.Outside.L_lib_2918_aux

open PEqualNP.Outside.L_lib_2918_aux in
theorem PEqualNP.Outside.L_lib_2918 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := V × V
  ∀ s t : V,
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
      (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2
  let paths := fun D : Finset E =>
    (∃ f : (V ⊕ V) ≃ Fin (2*n), ∀ e ∈ D,
      Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val = 1) ∧
    (Finset.univ.filter (fun v : V ⊕ V =>
      (D.filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card = 1)).card = 6
  ∀ (k : ℕ) (A : Finset E), 0 < k → 4096*k ≤ n →
    n*n ≤ 3*A.card → n*n ≤ 3*Aᶜ.card →
    let I := Fin k
    ∃ (F : Finset (Equiv.Perm I)) (P : Equiv.Perm I → Finset E)
      (Q : I × Finset I → Finset E),
      k.factorial ≤ 16^k * F.card ∧ Set.InjOn P (↑F) ∧ Function.Injective Q ∧
      (∀ π ∈ F, P π ⊆ A) ∧ (∀ z, Q z ⊆ Aᶜ) ∧
      ∀ π ∈ F, ∀ z : I × Finset I,
        let D := P π ∪ Q z
        paths D ∧ D.card = 16*k+1 ∧ (good D ↔ π z.1 ∈ z.2)) := by
  classical
  dsimp only
  intro n s t k A hk large countA countB
  have demand : n*n ≤ 3*Aᶜ.card := by
    rw [← postedCompl_eq A]
    exact countB
  obtain ⟨S⟩ := landed hk large s t A countA demand
  refine ⟨S.F,S.sender hk,S.receiver hk,S.size,(S.sender_inj hk).injOn,S.receiver_inj hk,
    S.sender_side hk,?_,?_⟩
  · intro q
    change S.receiver hk q⊆postedCompl A
    rw [postedCompl_eq]
    exact S.receiver_side hk q
  · intro π _ q
    let D := postedUnion (S.sender hk π) (S.receiver hk q)
    change ((∃ f : (Fin n ⊕ Fin n) ≃ Fin (2*n), ∀ e∈D,
        Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val=1) ∧
        (postedDegrees D).card=6) ∧ D.card=16*k+1 ∧ (Good s t D ↔ π q.1∈q.2)
    dsimp only [D]
    rw [postedUnion_eq,postedDegrees_eq]
    exact S.rule hk π q
