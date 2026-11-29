import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61233_aux

namespace TerminalColor61233
open Finset
open scoped Classical
noncomputable section

abbrev Vert (m : ℕ) := Fin (m+1)
abbrev Color (k : ℕ) := Fin (k+3)
abbrev Assignment (m k : ℕ) := Vert m → Color k

def valid {m k : ℕ} (G : SimpleGraph (Vert m)) (c : Assignment m k) :=
  ∀ i j, G.Adj i j → c i ≠ c j

def ways {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m) (b : Color k) :=
  (univ.filter (fun c : Assignment m k => c u=0 ∧ c v=b ∧ valid G c)).card

def rooted {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u : Vert m) :=
  (univ.filter (fun c : Assignment m k => c u=0 ∧ valid G c)).card

def pathForm {m : ℕ} (G : SimpleGraph (Vert m)) (u v : Vert m) :=
  ∃ e : Equiv.Perm (Vert m), (e u).val = 0 ∧ (e v).val=m ∧
    ∀ i j, G.Adj i j ↔ (e i).val+1=(e j).val ∨ (e j).val+1=(e i).val

def linked {m k : ℕ} (G : SimpleGraph (Vert m)) (c : Assignment m k) (u v : Vert m) :=
  Relation.ReflTransGen (fun i j => G.Adj i j ∧ (c i=0 ∨ c i=1) ∧ (c j=0 ∨ c j=1)) u v

def strong {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m) :=
  univ.filter (fun c : Assignment m k => c u=0 ∧ valid G c ∧ linked G c u v)

end
end TerminalColor61233

namespace TerminalColor61233
open Finset
open scoped Classical
noncomputable section

theorem card_where_congr {α : Type*} {p q : α → Prop} {lp : DecidablePred p} {lq : DecidablePred q}
    {t s : Fintype α} (same : p=q) :
    (@Finset.filter α p lp (@Finset.univ α t)).card = (@Finset.filter α q lq (@Finset.univ α s)).card := by
  subst q
  cases Subsingleton.elim lp lq
  cases Subsingleton.elim t s
  rfl

theorem ways_nonzero {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (b : Color k) (hb : b≠0) : ways k G u v 1 = ways k G u v b := by
  have h1 : (0 : Color k) ≠ 1 := by
    intro e
    have hh := congrArg Fin.val e
    simp at hh
  let r := Equiv.swap (1 : Color k) b
  have keep : r 0 = 0 := Equiv.swap_apply_of_ne_of_ne h1 hb.symm
  have send : r 1 = b := Equiv.swap_apply_left _ _
  let f : Assignment m k ≃ Assignment m k := Equiv.piCongrRight (fun _ => r)
  apply Finset.card_equiv f
  intro c
  simp only [mem_filter,mem_univ,true_and]
  have same (x) : f c x = r (c x) := rfl
  have vr : valid G (f c) ↔ valid G c := by simp only [valid,same,ne_eq,EmbeddingLike.apply_eq_iff_eq]
  have z0 : r (c u)=0 ↔ c u=0 := by
    conv_lhs => rhs; rw [←keep]
    exact r.injective.eq_iff
  have zb : r (c v)=b ↔ c v=1 := by
    conv_lhs => rhs; rw [←send]
    exact r.injective.eq_iff
  rw [vr,same,same,z0,zb]

theorem rooted_eq {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m) :
    rooted k G u = ways k G u v 0 + (k+2)*ways k G u v 1 := by
  let S := univ.filter (fun c : Assignment m k => c u=0 ∧ valid G c)
  have fibers (b : Color k) : (S.filter (fun c => c v=b)).card = ways k G u v b := by
    apply congrArg Finset.card
    ext c
    simp only [S,mem_filter,mem_univ,true_and]
    tauto
  have cover : rooted k G u = ∑ b : Color k, ways k G u v b := by
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f:=fun c => c v) (t:=univ)
      (fun c (_ : c ∈ S) => mem_univ _)]
    simp_rw [fibers]
  rw [cover,←Finset.add_sum_erase _ _ (mem_univ (0:Color k))]
  congr 1
  calc
    _ = ∑ _ ∈ (univ : Finset (Color k)).erase 0, ways k G u v 1 := by
      apply sum_congr rfl
      intro b hb
      exact (ways_nonzero k G u v b (Finset.mem_erase.mp hb).1).symm
    _ = _ := by simp [Color]

private theorem binary_everywhere {m k : ℕ} {G : SimpleGraph (Vert m)} {u v : Vert m}
    (path : pathForm G u v) (c : Assignment m k) (root : c u=0)
    (reach : linked G c u v) (x : Vert m) : c x=0 ∨ c x=1 := by
  obtain ⟨e,hu,hv,adj⟩ := path
  by_contra h
  have nx : x ≠ u := by rintro rfl; exact h (Or.inl root)
  have nonzero : 0 < (e x).val := by
    by_contra hz
    exact nx (e.injective (Fin.ext (by omega)))
  have before {t : Vert m} (walk : linked G c u t) : (e t).val < (e x).val := by
    induction walk with
    | refl => omega
    | @tail p q prev step ih =>
      obtain ⟨edge,_,small⟩ := step
      have ne : (e q).val ≠ (e x).val := by
        intro eq
        exact h (e.injective (Fin.ext eq) ▸ small)
      have close := (adj p q).1 edge
      omega
  have last := before reach
  have up := (e x).isLt
  change (e x).val < m+1 at up
  omega

theorem path_strong_le_one {m : ℕ} (k : ℕ) {G : SimpleGraph (Vert m)} {u v : Vert m}
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x) (path : pathForm G u v) :
    (strong k G u v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨rc,vc,lc⟩ := (mem_filter.mp hc).2
  obtain ⟨rd,vd,ld⟩ := (mem_filter.mp hd).2
  have bc := binary_everywhere path c rc lc
  have bd := binary_everywhere path d rd ld
  funext x
  induction conn x with
  | refl => exact rc.trans rd.symm
  | @tail i j prev edge ih =>
    have ci := bc i
    have cj := bc j
    have dj := bd j
    have hc' := vc i j edge
    have hd' := vd i j edge
    grind

end
end TerminalColor61233

namespace TerminalColor61233
noncomputable section

theorem assemble {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x) (side : Vert m → Bool)
    (same : side u=side v → ways k G u v 0 = ways k G u v 1 + (strong k G u v).card)
    (opp : side u≠side v → ways k G u v 1 = ways k G u v 0 + (strong k G u v).card)
    (pos : 0 < (strong k G u v).card)
    (two : ¬pathForm G u v → 2 ≤ (strong k G u v).card)
    (bound : rooted k G u ≤ (k+2)^m)
    (sharp : pathForm G u v → rooted k G u = (k+2)^m) :
    let a := ways k G u v 0
    let b := ways k G u v 1
    let d := (a-b)+(b-a)
    let w := a+(k+2)*b
    (if side u=side v then b<a else a<b) ∧ w ≤ (k+2)^m*d ∧
      (w = (k+2)^m*d ↔ pathForm G u v) := by
  let a := ways k G u v 0
  let b := ways k G u v 1
  let n := (strong k G u v).card
  let cap := (k+2)^m
  have rc : rooted k G u = a+(k+2)*b := rooted_eq k G u v
  have capPos : 0<cap := by dsimp [cap]; positivity
  have nPos : 0<n := pos
  have sign : (if side u=side v then b<a else a<b) ∧ (a-b)+(b-a) = n := by
    by_cases e : side u=side v
    · have eq : a=b+n := same e
      rw [if_pos e]
      omega
    · have eq : b=a+n := opp e
      rw [if_neg e]
      omega
  change _ ∧ a+(k+2)*b ≤ cap*((a-b)+(b-a)) ∧ (a+(k+2)*b=cap*((a-b)+(b-a)) ↔ _)
  rw [sign.2,←rc]
  refine ⟨sign.1,bound.trans (Nat.le_mul_of_pos_right _ nPos),?_⟩
  constructor
  · intro eq
    by_contra hn
    have big : 2 ≤ n := two hn
    have twice := Nat.mul_le_mul_left cap big
    change rooted k G u ≤ cap at bound
    omega
  · intro h
    have small : n ≤ 1 := path_strong_le_one k conn h
    have one : n=1 := by omega
    rw [one,mul_one]
    exact sharp h

end
end TerminalColor61233

namespace KempeCounts61233
open TerminalColor61233 Finset
open scoped Classical
noncomputable section

variable {m k : ℕ} (G : SimpleGraph (Vert m)) (u : Vert m)

private def two (x : Color k) := x=0 ∨ x=1
private abbrev exchange (k : ℕ) := Equiv.swap (0 : Color k) 1

private theorem two_exchange (x : Color k) : two (exchange k x) ↔ two x := by
  by_cases h : two x
  · rcases h with h|h <;> subst x <;> simp [two]
  · have e := Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2
    change two (Equiv.swap 0 1 x) ↔ two x
    rw [e]

/-- Exchange 0 and 1 on every two-colour component disjoint from the root component. -/
private def flip (c : Assignment m k) : Assignment m k :=
  fun i => if linked G c u i then c i else exchange k (c i)

private theorem two_flip (c : Assignment m k) (i : Vert m) :
    two (flip G u c i) ↔ two (c i) := by
  unfold flip
  split
  · rfl
  · exact two_exchange _

private theorem linked_flip (c : Assignment m k) (s t : Vert m) :
    linked G (flip G u c) s t ↔ linked G c s t := by
  unfold linked
  change Relation.ReflTransGen (fun i j => G.Adj i j ∧ two (flip G u c i) ∧ two (flip G u c j)) s t ↔
    Relation.ReflTransGen (fun i j => G.Adj i j ∧ two (c i) ∧ two (c j)) s t
  simp only [two_flip]

private theorem flip_flip (c : Assignment m k) : flip G u (flip G u c) = c := by
  funext i
  by_cases h : linked G c u i <;> simp [flip,linked_flip,h]

private theorem flip_valid (c : Assignment m k) (hc : valid G c) : valid G (flip G u c) := by
  intro i j edge eq
  have ne := hc i j edge
  have active : two (c i) ↔ two (c j) := by
    rw [←two_flip G u c i,←two_flip G u c j,eq]
  by_cases hi : two (c i)
  · have hj := active.mp hi
    have reach : linked G c u i ↔ linked G c u j :=
      ⟨fun h => h.tail ⟨edge,hi,hj⟩,fun h => h.tail ⟨edge.symm,hj,hi⟩⟩
    by_cases h : linked G c u i
    · exact ne (by simpa [flip,h,reach.mp h] using eq)
    · have h' : ¬linked G c u j := fun e => h (reach.mpr e)
      exact ne ((exchange k).injective (by simpa [flip,h,h'] using eq))
  · have hj := fun h => hi (active.mpr h)
    have unchanged (t : Vert m) (ht : ¬two (c t)) : flip G u c t = c t := by
      simp [flip,exchange,Equiv.swap_apply_of_ne_of_ne (not_or.mp ht).1 (not_or.mp ht).2]
    exact ne ((unchanged i hi).symm.trans (eq.trans (unchanged j hj)))

private def fiber (v : Vert m) (b : Color k) : Finset (Assignment m k) :=
  univ.filter (fun c => c u=0 ∧ c v=b ∧ valid G c)

private def weak (v : Vert m) (b : Color k) :=
  (fiber G u v b).filter (fun c => ¬linked G c u v)

private theorem mem_weak {v : Vert m} {b : Color k} {c : Assignment m k} :
    c ∈ weak G u v b ↔ (c u=0 ∧ c v=b ∧ valid G c) ∧ ¬linked G c u v := by
  simp [weak,fiber]

private theorem flip_mem {v : Vert m} {b : Color k} {c : Assignment m k}
    (h : c ∈ weak G u v b) : flip G u c ∈ weak G u v (exchange k b) := by
  obtain ⟨⟨hu,hv,hc⟩,hn⟩ := (mem_weak G u).mp h
  have self : linked G c u u := .refl
  exact (mem_weak G u).mpr ⟨⟨by simp [flip,self,hu],by simp [flip,hn,hv],flip_valid G u c hc⟩,
    fun h => hn ((linked_flip G u c u v).mp h)⟩

private theorem weak_card (v : Vert m) :
    (weak G u v (0 : Color k)).card = (weak G u v (1 : Color k)).card := by
  apply Finset.card_nbij' (flip G u) (flip G u)
  · intro c hc
    change flip G u c ∈ weak G u v (1 : Color k)
    simpa only [exchange,Equiv.swap_apply_left] using flip_mem G u hc
  · intro c hc
    change flip G u c ∈ weak G u v (0 : Color k)
    simpa only [exchange,Equiv.swap_apply_right] using flip_mem G u hc
  · exact fun c _ => flip_flip G u c
  · exact fun c _ => flip_flip G u c

private theorem forced (side : Vert m → Bool) (hs : ∀ i j, G.Adj i j → side i ≠ side j)
    {c : Assignment m k} (hu : c u=0) (hc : valid G c) {v : Vert m} (reach : linked G c u v) :
    c v = if side u=side v then 0 else 1 := by
  induction reach with
  | refl => simpa using hu
  | @tail i j _ step ih =>
    obtain ⟨edge,_,hj⟩ := step
    have hcol := hc i j edge
    have hside := hs i j edge
    rcases hj with hj|hj <;> cases su : side u <;> cases si : side i <;> cases sj : side j <;>
      simp_all

private theorem split_card (v : Vert m) (b : Color k) (side : Vert m → Bool)
    (hs : ∀ i j, G.Adj i j → side i ≠ side j) :
    ways k G u v b = (weak G u v b).card +
      (if b = (if side u=side v then 0 else 1) then (strong k G u v).card else 0) := by
  let hits := (fiber G u v b).filter (fun c => linked G c u v)
  have decomp : hits.card + (weak G u v b).card = ways k G u v b :=
    Finset.card_filter_add_card_filter_not (fun c => linked G c u v)
  rw [←decomp,add_comm]
  congr 1
  by_cases correct : b = (if side u=side v then 0 else 1)
  · rw [ite_eq_left correct]
    suffices hits = strong k G u v by rw [this]
    ext c
    simp only [hits,fiber,strong,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨⟨hu,_,hc⟩,h⟩ => ⟨hu,hc,h⟩,
      fun ⟨hu,hc,h⟩ => ⟨⟨hu,(forced G u side hs hu hc h).trans correct.symm,hc⟩,h⟩⟩
  · rw [ite_eq_right correct,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c h
    obtain ⟨⟨hu,hb,hc⟩,hr⟩ := (by simpa [hits,fiber] using h :
      (c u=0 ∧ c v=b ∧ valid G c) ∧ linked G c u v)
    exact correct (hb.symm.trans (forced G u side hs hu hc hr))

theorem counts (v : Vert m) (side : Vert m → Bool)
    (hs : ∀ i j, G.Adj i j → side i ≠ side j) :
    (side u=side v → ways k G u v 0 = ways k G u v 1 + (strong k G u v).card) ∧
    (side u≠side v → ways k G u v 1 = ways k G u v 0 + (strong k G u v).card) := by
  have eq := weak_card (k:=k) G u v
  constructor <;> intro side_eq <;>
    simp [split_card G u v _ side hs,side_eq,eq]

end
end KempeCounts61233

namespace TerminalColor61233
open Finset
open scoped Classical
noncomputable section

theorem distance_at {m : ℕ} {G : SimpleGraph (Vert m)} {u v : Vert m} (p : G.Walk u v)
    (short : p.length = G.dist u v) (n : ℕ) (hn : n ≤ p.length) :
    G.dist u (p.getVert n) = n := by
  have lo := G.dist_le (p.take n)
  have hi := G.dist_le (p.drop n)
  have tri := (p.take n).reachable.dist_triangle_left v
  rw [p.take_length,inf_eq_left.mpr hn] at lo
  rw [p.drop_length] at hi
  omega

theorem path_of_spanning {m : ℕ} {G : SimpleGraph (Vert m)} {u v : Vert m} (p : G.Walk u v)
    (short : p.length = G.dist u v)
    (span : Function.Surjective (fun i : Fin (p.length+1) => p.getVert i.val)) :
    pathForm G u v := by
  let atV (i : Fin (p.length+1)) := p.getVert i.val
  have value (i : Fin (p.length+1)) : G.dist u (atV i) = i.val :=
    distance_at p short i (by omega)
  have inj : Function.Injective atV := by
    intro i j h
    apply Fin.ext
    rw [← value,← value,h]
  let f := Equiv.ofBijective atV ⟨inj,span⟩
  have len : p.length+1=m+1 := by simpa [Vert] using Fintype.card_congr f
  let e := f.symm.trans (finCongr len)
  have rank (i : Fin (p.length+1)) : (e (atV i)).val = i.val := by
    change ((finCongr len) (f.symm (f i))).val = _
    rw [f.symm_apply_apply]
    rfl
  have st : atV 0 = u := p.getVert_zero
  have en : atV (Fin.last p.length) = v := p.getVert_length
  refine ⟨e,st ▸ rank 0,?_,?_⟩
  · rw [← en,rank,Fin.val_last]
    omega
  · intro x y
    obtain ⟨i,rfl⟩ := (show Function.Surjective atV from span) x
    obtain ⟨j,rfl⟩ := (show Function.Surjective atV from span) y
    rw [rank,rank]
    constructor
    · intro h
      have ne : i ≠ j := fun eq => h.ne (congrArg atV eq)
      have a := h.reachable.dist_triangle_right u
      have b := h.symm.reachable.dist_triangle_right u
      rw [value,value,SimpleGraph.dist_eq_one_iff_adj.mpr h] at a
      rw [value,value,SimpleGraph.dist_eq_one_iff_adj.mpr h.symm] at b
      have neq : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
      omega
    · rintro (h|h)
      · change G.Adj (p.getVert i.val) (p.getVert j.val)
        rw [← h]
        exact p.adj_getVert_succ (by omega)
      · change G.Adj (p.getVert i.val) (p.getVert j.val)
        rw [← h]
        exact (p.adj_getVert_succ (by omega)).symm

def shoreColor {m : ℕ} (k : ℕ) (side : Vert m → Bool) (u i : Vert m) : Color k :=
  if side i = side u then 0 else 1

theorem shore_two {m : ℕ} (k : ℕ) (side : Vert m → Bool) (u i : Vert m) :
    shoreColor k side u i = 0 ∨ shoreColor k side u i = 1 := by
  unfold shoreColor
  split <;> simp

theorem shore_valid {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u : Vert m)
    (side : Vert m → Bool) (proper : ∀ i j, G.Adj i j → side i ≠ side j) :
    valid G (shoreColor k side u) := by
  have different : (0 : Color k) ≠ 1 := by simp [Color]
  intro i j h
  have ne := proper i j h
  cases hu : side u <;> cases hi : side i <;> cases hj : side j <;>
    simp_all [shoreColor]

theorem linked_walk {m k : ℕ} {G : SimpleGraph (Vert m)} {u v : Vert m} (p : G.Walk u v)
    (c : Assignment m k) (ok : ∀ n ≤ p.length, c (p.getVert n) = 0 ∨ c (p.getVert n) = 1) :
    linked G c u v := by
  have walk (n : ℕ) (h : n ≤ p.length) : linked G c u (p.getVert n) := by
    induction n with
    | zero => rw [p.getVert_zero]; exact .refl
    | succ n ih => exact (ih (by omega)).tail ⟨p.adj_getVert_succ (by omega),ok n (by omega),ok _ h⟩
  simpa only [p.getVert_length] using walk p.length le_rfl

theorem shore_strong {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (p : G.Walk u v) (side : Vert m → Bool) (proper : ∀ i j, G.Adj i j → side i ≠ side j) :
    shoreColor k side u ∈ strong k G u v := by
  refine mem_filter.mpr ⟨mem_univ _,by simp [shoreColor],shore_valid k G u side proper,?_⟩
  exact linked_walk p _ (fun n _ => shore_two ..)

theorem strong_pos {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x)
    (side : Vert m → Bool) (proper : ∀ i j, G.Adj i j → side i ≠ side j) :
    0 < (strong k G u v).card := by
  obtain ⟨p⟩ := (G.reachable_iff_reflTransGen u v).mpr (conn v)
  exact card_pos.mpr ⟨_,shore_strong k G u v p side proper⟩

theorem strong_two_of_not_path {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x)
    (side : Vert m → Bool) (proper : ∀ i j, G.Adj i j → side i ≠ side j) (hnot : ¬pathForm G u v) :
    2 ≤ (strong k G u v).card := by
  obtain ⟨p,short⟩ := ((G.reachable_iff_reflTransGen u v).mpr (conn v)).exists_walk_length_eq_dist
  have notspan : ¬Function.Surjective (fun i : Fin (p.length+1) => p.getVert i.val) :=
    fun h => hnot (path_of_spanning p short h)
  unfold Function.Surjective at notspan
  push Not at notspan
  obtain ⟨z,off⟩ := notspan
  let base := shoreColor k side u
  let third : Color k := ⟨2,by omega⟩
  have b3 (i : Vert m) : base i ≠ third := by
    have n : (1 : Color k).val = 1 := by simp [Color,Fin.val_one]
    rcases shore_two k side u i with h|h
    · change shoreColor k side u i ≠ third
      rw [h]; intro eq; have := congrArg Fin.val eq; change 0=2 at this; omega
    · change shoreColor k side u i ≠ third
      rw [h]; intro eq; have hh := congrArg Fin.val eq; change (1 : Color k).val=2 at hh; omega
  let c : Assignment m k := Function.update base z third
  have keep {x : Vert m} (hz : x ≠ z) : c x = base x := Function.update_of_ne hz ..
  have onPath (i : ℕ) (h : i ≤ p.length) : c (p.getVert i) = base (p.getVert i) :=
    keep (off ⟨i,by omega⟩)
  have root : c u=0 := by simpa [base,shoreColor] using onPath 0 (Nat.zero_le _)
  have good : valid G c := by
    intro i j adj
    by_cases iz : i=z
    · subst i
      rw [keep adj.ne.symm]
      simpa [c] using (b3 j).symm
    by_cases jz : j=z
    · subst j
      rw [keep iz]
      simpa [c] using b3 i
    rw [keep iz,keep jz]
    exact shore_valid k G u side proper i j adj
  have mem : c ∈ strong k G u v := by
    refine mem_filter.mpr ⟨mem_univ _,root,good,linked_walk p _ ?_⟩
    intro n hn
    rw [onPath n hn]
    exact shore_two ..
  apply one_lt_card.mpr
  refine ⟨base,shore_strong k G u v p side proper,c,mem,?_⟩
  intro eq
  exact b3 z (by simpa [c] using congrFun eq z)

end
end TerminalColor61233

namespace TerminalRooted61233
open TerminalColor61233
open scoped Classical BigOperators
noncomputable section

private abbrev NZ (k : ℕ) := {z : Color k // z ≠ 0}

private theorem card_except {n : ℕ} (u : Fin (n+1)) :
    Fintype.card {x : Fin (n+1) // x ≠ u} = n := by
  rw [Fintype.card_subtype_compl (fun x => x=u)]
  simp

private theorem parent_exists {m : ℕ} (G : SimpleGraph (Vert m)) (u : Vert m)
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x) (x : {x : Vert m // x ≠ u}) :
    ∃ y, G.Adj x.val y ∧ G.dist y u < G.dist x.val u := by
  have h := ((G.reachable_iff_reflTransGen u x.val).2 (conn x.val)).symm
  obtain ⟨w,eq⟩ := h.exists_walk_length_eq_dist
  have nn : ¬ w.Nil := fun zero => x.property zero.eq
  refine ⟨w.snd,w.adj_snd nn,?_⟩
  have tail := G.dist_le w.tail
  have len := w.length_tail_add_one nn
  omega

private def rootedSet {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u : Vert m) :=
  Finset.univ.filter (fun c : Assignment m k => c u=0 ∧ valid G c)

private theorem rootedSet_card {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u : Vert m) :
    (rootedSet k G u).card = rooted k G u := by
  unfold rootedSet rooted
  apply congrArg Finset.card
  ext c
  simp

private theorem props {m k : ℕ} {G : SimpleGraph (Vert m)} {u : Vert m} (c : rootedSet k G u) :
    c.val u = 0 ∧ valid G c.val := (Finset.mem_filter.mp c.property).2

theorem upper {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u : Vert m)
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x) : rooted k G u ≤ (k+2)^m := by
  classical
  let A := rootedSet k G u
  let N := {x : Vert m // x ≠ u}
  choose parent adj smaller using parent_exists G u conn
  let f (c : A) (x : N) : NZ k :=
    ⟨c.val x.val-c.val (parent x),sub_ne_zero.mpr ((props c).2 _ _ (adj x))⟩
  have fi : Function.Injective f := by
    intro c d eq
    apply Subtype.ext
    funext v
    suffices gen : ∀ n (x : Vert m), G.dist x u = n → c.val x = d.val x from gen _ v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      by_cases same : x=u
      · subst x; exact (props c).1.trans (props d).1.symm
      · let z : N := ⟨x,same⟩
        have p : c.val (parent z) = d.val (parent z) := ih _ (hx ▸ smaller z) _ rfl
        have equal := congrArg Subtype.val (congrFun eq z)
        change c.val x - c.val (parent z) = d.val x - d.val (parent z) at equal
        rwa [p,sub_left_inj] at equal
  have bound := Fintype.card_le_of_injective f fi
  have cc : Fintype.card (NZ k) = k+2 := card_except (0 : Fin ((k+2)+1))
  have cn : Fintype.card N = m := card_except u
  simpa only [Fintype.card_coe,Fintype.card_fun,cc,cn,A,rootedSet_card] using bound

private def partialSum {k m : ℕ} (f : Fin m → NZ k) (n : ℕ) : Color k :=
  ∑ t ∈ Finset.range n, if h : t < m then (f ⟨t,h⟩).val else 0

private theorem partial_succ {k m : ℕ} (f : Fin m → NZ k) (t : Fin m) :
    partialSum f (t.val+1) = partialSum f t.val + (f t).val := by
  simp [partialSum,Finset.sum_range_succ,t.isLt]

theorem path_lower {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (path : pathForm G u v) : (k+2)^m ≤ rooted k G u := by
  classical
  obtain ⟨e,hu,_,edges⟩ := path
  let color (f : Fin m → NZ k) (x : Vert m) := partialSum f (e x).val
  have step (f : Fin m → NZ k) {x y : Vert m} (h : (e x).val+1 = (e y).val) : color f x ≠ color f y := by
    let t : Fin m := ⟨(e x).val,by have := (e y).isLt; omega⟩
    have eq := partial_succ f t
    change partialSum f (e x).val ≠ partialSum f (e y).val
    rw [←h,eq]
    intro he
    apply (f t).property
    apply add_left_cancel (a:=partialSum f t.val)
    simpa only [add_zero] using he.symm
  let g (f : Fin m → NZ k) : rootedSet k G u := ⟨color f,by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · simp [color,hu,partialSum]
    · intro x y ha
      rcases (edges x y).1 ha with h|h
      · exact step f h
      · exact (step f h).symm⟩
  have gi : Function.Injective g := by
    intro f h eq
    funext t
    apply Subtype.ext
    have en (i : Vert m) : partialSum f i.val = partialSum h i.val := by
      have he := congrArg (fun a : rootedSet k G u => a.val (e.symm i)) eq
      simpa [g,color] using he
    have a := en t.castSucc
    have b := en t.succ
    change partialSum f t.val = partialSum h t.val at a
    change partialSum f (t.val+1) = partialSum h (t.val+1) at b
    rw [partial_succ,partial_succ,a] at b
    exact add_left_cancel b
  have bd := Fintype.card_le_of_injective g gi
  have cc : Fintype.card (NZ k) = k+2 := card_except (0 : Fin ((k+2)+1))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,cc,rootedSet_card] using bd

theorem path_eq {m : ℕ} (k : ℕ) (G : SimpleGraph (Vert m)) (u v : Vert m)
    (conn : ∀ x, Relation.ReflTransGen G.Adj u x) (path : pathForm G u v) :
    rooted k G u = (k+2)^m := le_antisymm (upper k G u conn) (path_lower k G u v path)

end
end TerminalRooted61233

end PEqualNP.Outside.L_meta_61233_aux

open PEqualNP.Outside.L_meta_61233_aux in
open TerminalColor61233 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_meta_61233 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m k : Nat) (G : SimpleGraph (Fin (m+1))) (u v : Fin (m+1)),
  u ≠ v → (∀ x, Relation.ReflTransGen G.Adj u x) →
  ∀ side : Fin (m+1) → Bool, (∀ i j, G.Adj i j → side i ≠ side j) →
  let q := k+3
  let cnt := fun (b : Fin (k+3)) =>
    ((Finset.univ : Finset (Fin (m+1) → Fin (k+3))).filter (fun c =>
      c u = 0 ∧ c v = b ∧ ∀ i j, G.Adj i j → c i ≠ c j)).card
  let a := cnt 0
  let b := cnt 1
  let d := (a-b)+(b-a)
  let w := a+(q-1)*b
  (if side u = side v then b < a else a < b) ∧
  w ≤ (q-1)^m*d ∧
  (w = (q-1)^m*d ↔ ∃ e : Equiv.Perm (Fin (m+1)),
    (e u).val = 0 ∧ (e v).val = m ∧ ∀ i j,
    G.Adj i j ↔ (e i).val+1 = (e j).val ∨ (e j).val+1 = (e i).val) := by
  intro m k G u v ne conn side proper q cnt a b d w
  obtain ⟨same,opp⟩ := KempeCounts61233.counts (k:=k) G u v side proper
  have pos := strong_pos k G u v conn side proper
  have two := strong_two_of_not_path k G u v conn side proper
  have bound := TerminalRooted61233.upper k G u conn
  have sharp := TerminalRooted61233.path_eq k G u v conn
  have result := assemble k G u v conn side same opp pos two bound sharp
  have count (z : Color k) : cnt z = ways k G u v z := by
    dsimp only [cnt,ways]
    apply card_where_congr
    rfl
  have qminus : q-1=k+2 := rfl
  simp only [w,d,a,b,count,qminus]
  by_cases h : side u=side v <;> simpa only [h,ite_true,ite_false,pathForm] using result
