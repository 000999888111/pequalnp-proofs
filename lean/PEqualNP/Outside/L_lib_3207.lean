import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3207_aux

namespace CompositeRank
open Finset

theorem integral_primitive_kernel {I : Type} [Fintype I] {w : ℕ} (B : I → Fin w → ℤ)
    (wide : w < Fintype.card I) : ∃ z : I → ℤ, univ.gcd z = 1 ∧ ∀ j, ∑ i, z i * B i j = 0 := by
  classical
  have dep : ¬ LinearIndependent ℤ B := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g,ker,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨z,hz,prim⟩ := univ.extract_gcd g ⟨i,mem_univ i⟩
  have nz : univ.gcd g ≠ 0 := gcd_ne_zero_iff.mpr ⟨i,mem_univ i,hi⟩
  refine ⟨z,prim,fun j => ?_⟩
  suffices h : univ.gcd g * (∑ i, z i * B i j) = 0 from (mul_eq_zero.mp h).resolve_left nz
  rw [mul_sum]
  have h := congrFun ker j
  simp only [Finset.sum_apply] at h
  change (∑ i, g i * B i j) = 0 at h
  simpa only [fun i => hz i (mem_univ i),mul_assoc] using h

theorem diagonal_factor {I : Type} [Fintype I] [DecidableEq I] {w m D : ℕ}
    (nonzero : ¬m ∣ D) (c : I → ℤ) (divides : ∀ i, c i ∣ (D : ℤ))
    (A : I → Fin w → ZMod m) (B : Fin w → I → ZMod m)
    (factor : ∀ i j, ∑ a, A i a * B a j = if i = j then (c i : ZMod m) else 0) :
    Fintype.card I ≤ w := by
  classical
  by_contra! wide
  let lift (i : I) (j : Fin w) := (B j i).valMinAbs
  obtain ⟨z,prim,ker⟩ := integral_primitive_kernel lift wide
  have kernel_mod (a : Fin w) : ∑ j, (z j : ZMod m) * B a j = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod m)) (ker a)
    simpa [Int.cast_sum,Int.cast_mul,lift,ZMod.coe_valMinAbs] using h
  have kills (i : I) : (m : ℤ) ∣ c i * z i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
    calc
      _ = ∑ j, (if i = j then (c i : ZMod m) else 0) * (z j : ZMod m) := by simp
      _ = ∑ j, (∑ a, A i a * B a j) * (z j : ZMod m) := by simp only [factor]
      _ = ∑ a, A i a * ∑ j, (z j : ZMod m) * B a j := by simp_rw [sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro j _; ring
      _ = 0 := by simp [kernel_mod]
  have overall : (m : ℤ) ∣ univ.gcd (fun i => (D : ℤ) * z i) := by
    apply Finset.dvd_gcd
    intro i _
    obtain ⟨v,hv⟩ := divides i
    rw [hv]
    simpa [mul_comm,mul_left_comm,mul_assoc] using dvd_mul_of_dvd_left (kills i) v
  rw [Finset.gcd_mul_left,prim,mul_one,Int.normalize_of_nonneg (Int.natCast_nonneg _)] at overall
  exact nonzero (by exact_mod_cast overall)

end CompositeRank

namespace TrianglePorts

def link {V : Type*} (f : Option V → Equiv.Perm (ZMod 3)) (u v : Option V) (p : ZMod 3) : Prop :=
  ∀ q : ZMod 3, q ≠ 0 → f u p ≠ f v q

theorem link_iff {V : Type*} (f : Option V → Equiv.Perm (ZMod 3)) (u v : Option V) (p : ZMod 3) :
    link f u v p ↔ f u p = f v 0 := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := (f v).surjective (f u p)
    have : q = 0 := by by_contra ne; exact h q ne hq.symm
    simpa [this] using hq.symm
  · intro eq q hq equal
    exact hq ((f v).injective (equal.symm.trans eq))

theorem target_iff {V : Type*} (R : V → V → Prop) (s t : V) :
    (∃ f : Option V → Equiv.Perm (ZMod 3), link f none (some s) 0 ∧ link f none (some t) 1 ∧
      ∀ u v, R u v → link f (some u) (some v) 0) ↔ ¬Relation.EqvGen R s t := by
  classical
  simp only [link_iff]
  constructor
  · rintro ⟨f,hs,ht,edges⟩ same
    have go {u v} (h : Relation.EqvGen R u v) : f (some u) 0 = f (some v) 0 := by
      induction h with
      | rel _ _ h => exact edges _ _ h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
    exact (by decide : (0 : ZMod 3) ≠ 1) ((f none).injective (hs.trans ((go same).trans ht.symm)))
  · intro ne
    let mark (v : V) : ZMod 3 := if Relation.EqvGen R s v then 0 else 1
    let f : Option V → Equiv.Perm (ZMod 3) := Option.elim' (Equiv.refl _) (fun v => Equiv.swap 0 (mark v))
    refine ⟨f,?_,?_,?_⟩
    · simp [f,mark, Relation.EqvGen.refl s]
    · simp [f,mark,ne]
    · intro u v h
      have step := Relation.EqvGen.rel _ _ h
      have equiv : Relation.EqvGen R s u ↔ Relation.EqvGen R s v :=
        ⟨fun p => .trans _ _ _ p step,fun p => .trans _ _ _ p (.symm _ _ step)⟩
      simp [f,mark,equiv]

end TrianglePorts

namespace SparseRouting
open Finset
variable {V : Type} [DecidableEq V]

noncomputable def arcs (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := by
  classical exact (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)

noncomputable def neighbors (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical exact S.filter (G.Adj v)

omit [DecidableEq V] in
@[simp] theorem mem_arcs {G : SimpleGraph V} {S : Finset V} {p : V × V} :
    p ∈ arcs G S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 := by classical simp [arcs,and_assoc]

omit [DecidableEq V] in
@[simp] theorem mem_neighbors {G : SimpleGraph V} {S : Finset V} {v u : V} :
    u ∈ neighbors G S v ↔ u ∈ S ∧ G.Adj v u := by classical simp [neighbors]

theorem erase_bound (G : SimpleGraph V) (S : Finset V) (v : V) :
    (arcs G S).card ≤ (arcs G (S.erase v)).card + 2*(neighbors G S v).card := by
  classical
  have sub : arcs G S ⊆ arcs G (S.erase v) ∪ ({v} ×ˢ neighbors G S v) ∪ (neighbors G S v ×ˢ {v}) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,hab⟩ := mem_arcs.mp hp
    by_cases ea : a = v
    · subst a; simp [hb,hab]
    by_cases eb : b = v
    · subst b; simp [ha,hab.symm]
    simp [ea,eb,ha,hb,hab]
  have h := (card_le_card sub).trans (card_union_le ..)
  have h' := card_union_le (arcs G (S.erase v)) ({v} ×ˢ neighbors G S v)
  simp at h h'
  omega

theorem dense_core (G : SimpleGraph V) (pool : Finset V) (K : ℕ) (size : 2*K ≤ pool.card)
    (dense : 4*K*(pool.card-K) < (arcs G pool).card) : ∃ S ⊆ pool,
    (∀ v ∈ S, 2*K < (neighbors G S v).card) ∧ 2*K < S.card ∧
    (∀ A B : Finset V, A ∪ B = S → A ≠ S → B ≠ S →
      (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v) → K < (A ∩ B).card) := by
  classical
  let P (T : Finset V) := 2*K ≤ T.card ∧ 4*K*(T.card-K) < (arcs G T).card
  obtain ⟨S,hS,prop,mini⟩ := exists_minimal_le_of_wellFoundedLT P pool ⟨size,dense⟩
  obtain ⟨hs,hd⟩ := prop
  have sz : 2*K < S.card := by
    have hcap : (arcs G S).card ≤ S.card*S.card := by simpa [arcs] using card_le_card (filter_subset (fun p : V × V => G.Adj p.1 p.2) (S ×ˢ S))
    by_contra! hh
    have eq : S.card = 2*K := by omega
    rw [eq,show 2*K-K = K by omega] at hd
    rw [eq] at hcap
    nlinarith
  have denied (T : Finset V) (lt : T ⊂ S) (enough : 2*K ≤ T.card) :
      (arcs G T).card ≤ 4*K*(T.card-K) := by
    by_contra! fail
    exact lt.not_ge (mini ⟨enough,fail⟩ lt.le)
  have deg (v : V) (hv : v ∈ S) : 2*K < (neighbors G S v).card := by
    have hs' := card_erase_of_mem hv
    have limit := denied (S.erase v) (erase_ssubset hv) (by omega)
    have cost := erase_bound G S v
    have sub : S.card-K = ((S.erase v).card-K)+1 := by omega
    rw [sub,Nat.mul_add,Nat.mul_one] at hd
    omega
  refine ⟨S,hS,deg,sz,?_⟩
  intro A B joined aproper bproper separate
  have asub : A ⊂ S := ssubset_of_subset_of_ne (joined ▸ subset_union_left) aproper
  have bsub : B ⊂ S := ssubset_of_subset_of_ne (joined ▸ subset_union_right) bproper
  have large (C D : Finset V) (j : C ∪ D = S) (ed : D ≠ S)
      (sep : ∀ u ∈ C \ D, ∀ v ∈ D \ C, ¬G.Adj u v) : 2*K ≤ C.card := by
    obtain ⟨u,hu⟩ := sdiff_nonempty.mpr (show ¬C ⊆ D by intro sub; exact ed ((union_eq_right.mpr sub).symm.trans j))
    have hsu : u ∈ S := j ▸ mem_union_left _ (mem_sdiff.mp hu).1
    have ns : neighbors G S u ⊆ C := by
      intro v hv
      obtain ⟨hv,adj⟩ := mem_neighbors.mp hv
      by_contra outside
      rw [← j,mem_union] at hv
      exact sep u hu v (mem_sdiff.mpr ⟨hv.resolve_left outside,outside⟩) adj
    exact (deg u hsu).le.trans (card_le_card ns)
  have a := large A B joined bproper separate
  have b := large B A ((union_comm ..).trans joined) aproper (fun u hu v hv h => separate v hv u hu h.symm)
  have split : arcs G S ⊆ arcs G A ∪ arcs G B := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv,adj⟩ := mem_arcs.mp h
    rw [←joined,mem_union] at hu hv
    change u ∈ A ∨ u ∈ B at hu
    change v ∈ A ∨ v ∈ B at hv
    change G.Adj u v at adj
    by_cases aa : u ∈ A ∧ v ∈ A
    · exact mem_union_left _ (mem_arcs.mpr ⟨aa.1,aa.2,adj⟩)
    by_cases bb : u ∈ B ∧ v ∈ B
    · exact mem_union_right _ (mem_arcs.mpr ⟨bb.1,bb.2,adj⟩)
    exfalso
    by_cases ua : u ∈ A
    · have va : v ∉ A := fun h => aa ⟨ua,h⟩
      have vb := hv.resolve_left va
      exact separate u (mem_sdiff.mpr ⟨ua,fun h => bb ⟨h,vb⟩⟩) v (mem_sdiff.mpr ⟨vb,va⟩) adj
    · have ub := hu.resolve_left ua
      have vb : v ∉ B := fun h => bb ⟨ub,h⟩
      exact separate v (mem_sdiff.mpr ⟨hv.resolve_right vb,vb⟩) u (mem_sdiff.mpr ⟨ub,ua⟩) adj.symm
  have cost := (card_le_card split).trans (card_union_le ..)
  have ca := denied A asub a
  have cb := denied B bsub b
  have union := card_union_add_card_inter A B
  rw [joined] at union
  by_contra! small
  have sum : (A.card-K)+(B.card-K) ≤ S.card-K := by omega
  have := Nat.mul_le_mul_left (4*K) sum
  rw [Nat.mul_add] at this
  omega

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S F : Finset V} {K : ℕ}

theorem exits (sep : ∀ A B : Finset V, A ∪ B = S → A ≠ S → B ≠ S →
    (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v) → K < (A ∩ B).card)
    (small : F.card ≤ K) (T : Finset V) (inside : T ⊆ S \ F) (nonempty : T.Nonempty)
    (proper : T ≠ S \ F) : ∃ u ∈ T, ∃ v ∈ (S \ F) \ T, G.Adj u v := by
  classical
  let A := T ∪ (S ∩ F)
  let B := ((S \ F) \ T) ∪ (S ∩ F)
  have union : A ∪ B = S := by ext v; have := @inside v; simp [A,B] at *; tauto
  have aproper : A ≠ S := by
    obtain ⟨v,hv⟩ := sdiff_nonempty.mpr (not_subset.mpr (by
      by_contra! no
      exact proper (subset_antisymm inside no)))
    intro eq
    have hs := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
    have : v ∈ A := eq ▸ hs
    simp [A] at this
    have := mem_sdiff.mp hv; have := mem_sdiff.mp this.1
    tauto
  have bproper : B ≠ S := by
    obtain ⟨v,hv⟩ := nonempty
    have hs := mem_sdiff.mp (inside hv)
    intro eq
    have : v ∈ B := eq ▸ hs.1
    simp [B,hv,hs.2] at this
  by_contra! disconnected
  have bound := sep A B union aproper bproper (by
    intro u hu v hv
    simp [A,B] at hu hv
    apply disconnected u (by tauto) v
    simp; tauto)
  have small' : A ∩ B ⊆ F := by intro v hv; simp [A,B] at hv; tauto
  have := card_le_card small'
  omega

noncomputable def reachBall (G : SimpleGraph V) (U : Finset V) (a : V) (t : ℕ) : Finset V := by
  classical exact U.filter fun v => ∃ p : G.Walk a v, p.length ≤ t ∧ ∀ x ∈ p.support, x ∈ U

omit [DecidableEq V] in
@[simp] theorem mem_reachBall {U : Finset V} {a v : V} {t : ℕ} : v ∈ reachBall G U a t ↔
    v ∈ U ∧ ∃ p : G.Walk a v, p.length ≤ t ∧ ∀ x ∈ p.support, x ∈ U := by classical simp [reachBall]

theorem short_path (deg : ∀ v ∈ S, 2*K < (neighbors G S v).card)
    (sep : ∀ A B : Finset V, A ∪ B = S → A ≠ S → B ≠ S →
      (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v) → K < (A ∩ B).card)
    (small : F.card ≤ K) (room : S.card < 12*(2*K-F.card)) {a b : V}
    (ha : a ∈ S \ F) (hb : b ∈ S \ F) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length ≤ 36 ∧ ∀ x ∈ p.support, x ∈ S \ F := by
  classical
  let U := S \ F
  let ball := reachBall G U a
  have inside (t : ℕ) : ball t ⊆ U := fun _ hx => (mem_reachBall.mp hx).1
  have start (t : ℕ) : a ∈ ball t := mem_reachBall.mpr ⟨ha,.nil,by simp,by simpa only [SimpleGraph.Walk.support_nil,List.mem_singleton,forall_eq] using (show a ∈ U from ha)⟩
  have mono {s t : ℕ} (h : s ≤ t) : ball s ⊆ ball t := by
    intro v hv
    obtain ⟨hu,p,hl,hp⟩ := mem_reachBall.mp hv
    exact mem_reachBall.mpr ⟨hu,p,hl.trans h,hp⟩
  have step {u v : V} {t : ℕ} (hu : u ∈ ball t) (hv : v ∈ U) (adj : G.Adj u v) : v ∈ ball (t+1) := by
    obtain ⟨_,p,hl,hp⟩ := mem_reachBall.mp hu
    refine mem_reachBall.mpr ⟨hv,p.concat adj,by simpa using hl,?_⟩
    intro x hx
    simp only [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hp x hx
    · exact hv
  have grow (t : ℕ) : ball (t+1) = U ∨ (ball t).card+(2*K-F.card) ≤ (ball (t+3)).card := by
    by_cases eq : ball (t+1) = U
    · exact Or.inl eq
    obtain ⟨u,hu,v,hv,adj⟩ := exits sep small (ball (t+1)) (inside _) ⟨a,start _⟩ eq
    obtain ⟨vin,vout⟩ := mem_sdiff.mp hv
    have vtwo := step hu vin adj
    have dis : Disjoint (ball t) (neighbors G U v) := by
      refine disjoint_left.mpr fun x hx hn => vout (step hx vin (mem_neighbors.mp hn).2.symm)
    have sub : ball t ∪ neighbors G U v ⊆ ball (t+3) := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mono (by omega) h
      · obtain ⟨hu,hx⟩ := mem_neighbors.mp h
        exact step vtwo hu hx
    have cover : neighbors G S v ⊆ neighbors G U v ∪ F := by
      intro x hx
      obtain ⟨xs,adj⟩ := mem_neighbors.mp hx
      by_cases xf : x ∈ F
      · exact mem_union_right _ xf
      · exact mem_union_left _ (mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨xs,xf⟩,adj⟩)
    have lower := deg v (mem_sdiff.mp vin).1
    have upper := (card_le_card cover).trans (card_union_le ..)
    have inc := card_le_card sub
    rw [card_union_of_disjoint dis] at inc
    exact Or.inr (by omega)
  have grows (l : ℕ) : ball (3*l) = U ∨ l*(2*K-F.card) ≤ (ball (3*l)).card := by
    induction l with
    | zero => simp
    | succ l ih =>
      rcases ih with eq | ih
      · exact Or.inl (subset_antisymm (inside _) (eq ▸ mono (by omega : 3*l ≤ 3*(l+1))))
      rcases grow (3*l) with eq | inc
      · exact Or.inl (subset_antisymm (inside _) (eq ▸ mono (by omega : 3*l+1 ≤ 3*(l+1))))
      · exact Or.inr (by rw [Nat.succ_mul,Nat.mul_succ]; omega)
  have covered : ball 36 = U := by
    rcases grows 12 with eq | large
    · exact eq
    · have sub : ball (3*12) ⊆ S := (inside _).trans sdiff_subset
      have := card_le_card sub
      omega
  obtain ⟨_,p,hl,hp⟩ := mem_reachBall.mp (show b ∈ ball 36 from covered ▸ hb)
  exact ⟨p.bypass,p.bypass_isPath,p.length_bypass_le_length.trans hl,fun x hx => hp x (p.support_bypass_subset_support hx)⟩

end SparseRouting

namespace SparseRouting
open Finset

theorem partition_cycles {I : Type} [Fintype I] (R : I → I → Prop) (eqv : Equivalence R) :
    ∃ next : I → I, Function.Injective next ∧
      ∀ i j, R i j ↔ Relation.EqvGen (fun a b => next a = b) i j := by
  classical
  let C (i : I) := univ.filter (R i)
  have self (i : I) : i ∈ C i := by simp [C,eqv.refl]
  have same {i j : I} (h : j ∈ C i) : C j = C i := by
    have h' : R i j := (mem_filter.mp h).2
    ext a
    simp only [C,mem_filter,mem_univ,true_and]
    exact ⟨eqv.trans h',eqv.trans (eqv.symm h')⟩
  choose f cyc _ using (fun t : Finset I => t.exists_cycleOn)
  let next (i : I) := f (C i) i
  have stays (i : I) : next i ∈ C i := (cyc _).1.1 (self i)
  have index (i : I) : C (next i) = C i := same (stays i)
  refine ⟨next,?_,?_⟩
  · intro a b h
    have eq : C a = C b := (index a).symm.trans ((congrArg C h).trans (index b))
    change f (C a) a = f (C b) b at h
    rw [eq] at h
    exact (f _).injective h
  intro i j
  constructor
  · intro h
    have hj : j ∈ C i := by simp [C,h]
    obtain ⟨n,_,hn⟩ := (cyc _).exists_pow_eq (self i) hj
    have step (n : ℕ) : (f (C i) ^ n) i ∈ C i ∧
        Relation.EqvGen (fun a b => next a = b) i ((f (C i) ^ n) i) := by
      induction n with
      | zero => simpa using And.intro (self i) (Relation.EqvGen.refl (r := fun a b => next a = b) i)
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact ⟨(cyc _).1.1 ih.1,.trans _ _ _ ih.2 (.rel _ _ (by simp [next,same ih.1]))⟩
    exact hn ▸ (step n).2
  · intro h
    induction h with
    | rel a b hab => exact hab ▸ (mem_filter.mp (stays a)).2
    | refl => exact eqv.refl _
    | symm _ _ _ ih => exact eqv.symm ih
    | trans _ _ _ _ _ h h' => exact eqv.trans h h'

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [DecidableEq V] {r : ℕ} (G : SimpleGraph V) (S : Finset V)
    (port : Fin r → V) (next : Fin r → Fin r)

structure Route (i : Fin r) where
  walk : G.Walk (port i) (port (next i))
  simple : walk.IsPath
  short : walk.length ≤ 36
  inside : ∀ x ∈ walk.support, x ∈ S
  boundary : ∀ j, port j ∈ walk.support → port j = port i ∨ port j = port (next i)

noncomputable def Route.interior {G : SimpleGraph V} {S : Finset V} {port : Fin r → V}
    {next : Fin r → Fin r} {i : Fin r} (p : Route G S port next i) : Finset V :=
  p.walk.support.toFinset \ univ.image port

theorem route_family (hr : 0 < r) (room : S.card ≤ 2048*r) (pins : ∀ i, port i ∈ S)
    (deg : ∀ v ∈ S, 2*(128*r) < (neighbors G S v).card)
    (sep : ∀ A B : Finset V, A ∪ B = S → A ≠ S → B ≠ S →
      (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v) → 128*r < (A ∩ B).card) :
    ∃ f : ∀ i, Route G S port next i, ∀ i j, i ≠ j → Disjoint (f i).interior (f j).interior := by
  classical
  let pinsSet := univ.image port
  have auxiliary (T : Finset (Fin r)) : ∃ U : Finset V, U.card ≤ 37*T.card ∧
      ∃ f : ∀ i, i ∈ T → Route G S port next i,
        (∀ i hi, (f i hi).interior ⊆ U) ∧
        ∀ i hi j hj, i ≠ j → Disjoint (f i hi).interior (f j hj).interior := by
    induction T using Finset.induction_on with
    | empty => exact ⟨∅,by simp,fun i hi => (notMem_empty i hi).elim,by simp,by simp⟩
    | @insert i T fresh ih =>
      obtain ⟨U,uc,f,fu,fd⟩ := ih
      let avoid := ((U ∪ pinsSet).erase (port i)).erase (port (next i))
      have ac : avoid.card ≤ 38*r := by
        have h₁ := card_le_card (erase_subset (port (next i)) ((U ∪ pinsSet).erase (port i)))
        have h₂ := card_le_card (erase_subset (port i) (U ∪ pinsSet))
        have h₃ := card_union_le U pinsSet
        have h₄ : pinsSet.card ≤ r := by simpa [pinsSet] using (card_image_le (s := (univ : Finset (Fin r))) (f := port))
        have h₅ := card_le_univ T
        simp only [Fintype.card_fin] at h₅
        dsimp only [avoid]
        omega
      have pa : port i ∈ S \ avoid := by simp [avoid,pins]
      have pb : port (next i) ∈ S \ avoid := by simp [avoid,pins]
      obtain ⟨p,sp,lp,supp⟩ := short_path deg sep (F := avoid) (by omega) (by omega) pa pb
      let item : Route G S port next i := ⟨p,sp,lp,fun x hx => (mem_sdiff.mp (supp x hx)).1,by
        intro j hj
        have hn := (mem_sdiff.mp (supp _ hj)).2
        by_contra! ne
        exact hn (by simp [avoid,pinsSet,ne.1,ne.2])⟩
      have freshInt : Disjoint item.interior U := by
        apply disjoint_left.mpr
        intro x hx hu
        obtain ⟨hs,noport⟩ := mem_sdiff.mp hx
        have hno (j : Fin r) : x ≠ port j := fun eq => noport (eq ▸ mem_image_of_mem port (mem_univ j))
        have havoid := (mem_sdiff.mp (supp x (List.mem_toFinset.mp hs))).2
        exact havoid (by simp [avoid,hno,hu])
      let f' (j : Fin r) (hj : j ∈ insert i T) : Route G S port next j :=
        if eq : j = i then eq ▸ item else f j ((mem_insert.mp hj).resolve_left eq)
      have fi (h) : f' i h = item := by simp [f']
      have fo {j} (h : j ∈ T) (h') : f' j h' = f j h := by
        have ne : j ≠ i := fun he => fresh (he ▸ h)
        simp [f',ne]
      refine ⟨U ∪ item.interior,?_,f',?_,?_⟩
      · have h₁ := card_union_le U item.interior
        have h₂ : item.interior.card ≤ p.support.toFinset.card := card_le_card sdiff_subset
        have h₃ := p.support.toFinset_card_le
        rw [SimpleGraph.Walk.length_support] at h₃
        rw [card_insert_of_notMem fresh]
        omega
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj'
        · rw [fi hj]; exact subset_union_right
        · rw [fo hj' hj]; exact (fu j hj').trans subset_union_left
      · intro j hj k hk ne
        rcases mem_insert.mp hj with rfl | hj'
        · have hk' := (mem_insert.mp hk).resolve_left ne.symm
          rw [fi hj,fo hk' hk]; exact freshInt.mono_right (fu k hk')
        · rcases mem_insert.mp hk with rfl | hk'
          · rw [fi hk,fo hj' hj]; exact freshInt.symm.mono_left (fu j hj')
          · rw [fo hj' hj,fo hk' hk]; exact fd j hj' k hk' ne
  obtain ⟨_,_,f,_,dis⟩ := auxiliary univ
  exact ⟨fun i => f i (mem_univ i), fun i j h => dis i _ j _ h⟩

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V} {S : Finset V}
  {port : Fin r → V} {next : Fin r → Fin r}

noncomputable def track {a b : V} (p : G.Walk a b) (v : V) : Finset V := by
  classical exact univ.filter (p.toSubgraph.Adj v)

theorem track_card {a b : V} (p : G.Walk a b) (simple : p.IsPath) (v : V) : (track p v).card ≤ 2 := by
  classical
  have seteq : (track p v : Set V) = p.toSubgraph.neighborSet v := by ext x; simp [track]
  rw [← Set.ncard_coe_finset, seteq]
  by_cases empty : p.Nil
  · cases p with
    | nil => simp
    | cons => simp at empty
  by_cases hv : v ∈ p.support
  · obtain ⟨i,iv,il⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    by_cases first : i = 0
    · subst i; simp only [SimpleGraph.Walk.getVert_zero] at iv; subst v
      rw [simple.neighborSet_toSubgraph_startpoint empty]; simp
    by_cases last : i = p.length
    · subst i; simp only [SimpleGraph.Walk.getVert_length] at iv; subst v
      rw [simple.neighborSet_toSubgraph_endpoint empty]; simp
    rw [← iv,simple.ncard_neighborSet_toSubgraph_internal_eq_two first (by omega)]
  · have eq : p.toSubgraph.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x adj
      exact hv (SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj)
    simp [eq]

noncomputable def familyPairs (f : ∀ i, Route G S port next i) : Finset (V × V) := by
  classical exact univ.filter (fun p => ∃ i, (f i).walk.toSubgraph.Adj p.1 p.2)

omit [DecidableEq V] in
@[simp] theorem family_mem (f : ∀ i, Route G S port next i) (u v : V) :
    (u,v) ∈ familyPairs f ↔ ∃ i, (f i).walk.toSubgraph.Adj u v := by classical simp [familyPairs]

theorem family_row (f : ∀ i, Route G S port next i) (port_inj : Function.Injective port)
    (next_inj : Function.Injective next)
    (dis : ∀ i j, i ≠ j → Disjoint (f i).interior (f j).interior) (u : V) :
    (univ.filter (fun v => (u,v) ∈ familyPairs f)).card ≤ 4 := by
  classical
  let touched := univ.filter (fun i => u ∈ (f i).walk.support)
  have few : touched.card ≤ 2 := by
    by_cases pin : ∃ j, u = port j
    · obtain ⟨j,rfl⟩ := pin
      let inv := Equiv.ofBijective next ((Finite.injective_iff_bijective).mp next_inj)
      have low : touched ⊆ {j,inv.symm j} := by
        intro i hi
        have hi' : port j ∈ (f i).walk.support := (mem_filter.mp hi).2
        rcases (f i).boundary j hi' with h | h
        · simp [port_inj h]
        · have eq : j = inv i := port_inj h
          simp [eq]
      exact (card_le_card low).trans (card_le_two ..)
    · have card' : touched.card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        by_contra ne
        have inside {t} (ht : t ∈ touched) : u ∈ (f t).interior := by
          apply mem_sdiff.mpr
          exact ⟨List.mem_toFinset.mpr ((mem_filter.mp ht).2),by simpa [eq_comm] using pin⟩
        exact disjoint_left.mp (dis i j ne) (inside hi) (inside hj)
      omega
  have sub : univ.filter (fun v => (u,v) ∈ familyPairs f) ⊆ touched.biUnion (fun i => track (f i).walk u) := by
    intro v hv
    obtain ⟨i,hi⟩ := (family_mem ..).mp ((mem_filter.mp hv).2)
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,SimpleGraph.Walk.mem_support_of_adj_toSubgraph hi⟩,by simp [track,hi]⟩
  calc
    _ ≤ _ := (card_le_card sub).trans (card_biUnion_le ..)
    _ ≤ ∑ _i ∈ touched, 2 := sum_le_sum fun i _ => track_card _ (f i).simple _
    _ ≤ _ := by simp; omega

theorem family_size (f : ∀ i, Route G S port next i) (port_inj : Function.Injective port)
    (next_inj : Function.Injective next)
    (dis : ∀ i j, i ≠ j → Disjoint (f i).interior (f j).interior) :
    (familyPairs f).card ≤ 148*r := by
  classical
  let T := univ.biUnion (fun i => (f i).walk.support.toFinset)
  have cap : T.card ≤ 37*r := by
    calc
      _ ≤ _ := card_biUnion_le ..
      _ ≤ ∑ _ : Fin r, 37 := by
        apply sum_le_sum; intro i _
        have h := (f i).walk.support.toFinset_card_le
        rw [SimpleGraph.Walk.length_support] at h
        have := (f i).short
        omega
      _ = _ := by simp [mul_comm]
  have exists_first (p : V × V) (hp : p ∈ familyPairs f) : p.1 ∈ T := by
    obtain ⟨i,hi⟩ := (family_mem f p.1 p.2).mp hp
    exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hi)⟩
  have count := Finset.card_eq_sum_card_fiberwise (s := familyPairs f) (t := T) (f := Prod.fst) exists_first
  rw [count]
  calc
    _ ≤ ∑ _u ∈ T, 4 := by
      apply sum_le_sum; intro u _
      let L := (familyPairs f).filter (fun p => p.1 = u)
      have inj : Set.InjOn Prod.snd (↑L : Set (V×V)) := by
        intro a ha b hb h; exact Prod.ext (((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm) h
      have map : L.image Prod.snd ⊆ univ.filter (fun v => (u,v) ∈ familyPairs f) := by
        intro v hv
        obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hv
        obtain ⟨hp,eq⟩ := mem_filter.mp hp
        change a = u at eq
        exact mem_filter.mpr ⟨mem_univ _, eq ▸ hp⟩
      change L.card ≤ 4
      rw [← card_image_of_injOn inj]
      exact (card_le_card map).trans (family_row f port_inj next_inj dis u)
    _ ≤ _ := by simp; omega

end SparseRouting

namespace SparseRouting
open Finset
variable {V C : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V} {S : Finset V}
    {port next} (f : ∀ i : Fin r, Route G S port next i)

def respects (arcs : Finset (V × V)) (z : V → C) : Prop := ∀ u v, (u,v) ∈ arcs → z u = z v

omit [DecidableEq V] in
theorem family_sound (z : V → C) (ok : respects (familyPairs f) z) (i : Fin r) : z (port i) = z (port (next i)) := by
  let p := (f i).walk
  have along (a : ℕ) (ha : a ≤ p.length) : z (port i) = z (p.getVert a) := by
    induction a with
    | zero => simp [p]
    | succ a ih =>
      exact (ih (by omega)).trans (ok _ _ ((family_mem f ..).mpr ⟨i,p.toSubgraph_adj_getVert (by omega)⟩))
  simpa using along p.length le_rfl

theorem family_extension (port_inj : Function.Injective port)
    (dis : ∀ i j, i ≠ j → Disjoint (f i).interior (f j).interior)
    (z : Fin r → C) (fallback : C) (equal : ∀ i, z i = z (next i)) :
    ∃ col : V → C, (∀ i, col (port i) = z i) ∧ respects (familyPairs f) col := by
  classical
  let col (v : V) := if hp : ∃ i, port i = v then z hp.choose else
    if ht : ∃ i, v ∈ (f i).interior then z ht.choose else fallback
  have pin (i : Fin r) : col (port i) = z i := by
    have hit : ∃ j, port j = port i := ⟨i,rfl⟩
    simp only [col,dite_eq_left hit,port_inj hit.choose_spec]
  have onpath (i : Fin r) {v : V} (hv : v ∈ (f i).walk.support) : col v = z i := by
    by_cases hp : ∃ j, port j = v
    · obtain ⟨j,rfl⟩ := hp
      rw [pin]
      rcases (f i).boundary j hv with h | h
      · exact congrArg z (port_inj h)
      · exact (congrArg z (port_inj h)).trans (equal i).symm
    · have hi : v ∈ (f i).interior := mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv,by simpa using hp⟩
      have ht : ∃ j, v ∈ (f j).interior := ⟨i,hi⟩
      have eq : ht.choose = i := by by_contra ne; exact disjoint_left.mp (dis _ _ ne) ht.choose_spec hi
      simp only [col,dite_eq_right hp,dite_eq_left ht,eq]
  refine ⟨col,pin,?_⟩
  intro u v h
  obtain ⟨i,hi⟩ := (family_mem ..).mp h
  exact (onpath i (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hi)).trans
    (onpath i (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hi.symm)).symm

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

structure Panel (r : ℕ) (pool : Finset V) (side : Finset (V × V)) where
  pin : Fin r ↪ V
  pins : ∀ i, pin i ∈ pool
  realize : ∀ (R : Fin r → Fin r → Prop), Equivalence R →
    ∃ T : Finset (V × V), T ⊆ side ∧ (∀ p ∈ T, p.1 ∈ pool ∧ p.2 ∈ pool) ∧ T.card ≤ 148*r ∧
      (∀ v, (univ.filter (fun u => (u,v) ∈ T)).card ≤ 4 ∧ (univ.filter (fun u => (v,u) ∈ T)).card ≤ 4) ∧
      (∀ z : V → Bool, respects T z → ∀ i j, R i j → z (pin i) = z (pin j)) ∧
      ∀ z : Fin r → Bool, (∀ i j, R i j → z i = z j) → ∃ col : V → Bool, (∀ i, col (pin i) = z i) ∧ respects T col

theorem dense_panel (hr : 0 < r) (pool : Finset V) (side : Finset (V × V))
    (size : pool.card = 2048*r)
    (many : pool.card*(pool.card-1) ≤ 3*(arcs (SimpleGraph.fromRel (fun a b => (a,b) ∈ side)) pool).card) :
    Nonempty (Panel r pool side) := by
  classical
  let G := SimpleGraph.fromRel (fun a b => (a,b) ∈ side)
  have enough : 2*(128*r) ≤ pool.card := by omega
  have dense : 4*(128*r)*(pool.card-128*r) < (arcs G pool).card := by
    change pool.card*(pool.card-1) ≤ 3*(arcs G pool).card at many
    have shift : pool.card-128*r = 1920*r := by omega
    have pred : pool.card-1+1=pool.card := by omega
    have mulpred := congrArg (pool.card * ·) pred
    rw [Nat.mul_add,Nat.mul_one] at mulpred
    rw [shift]
    rw [size] at many mulpred
    nlinarith only [many,mulpred,show 1 ≤ r by omega,Nat.le_mul_self r]
  obtain ⟨S,hS,degree,big,sep⟩ := dense_core G pool (128*r) enough dense
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := S) (by
    simp only [Fintype.card_fin,Fintype.card_coe]; omega)
  let pin : Fin r ↪ V := embed.trans (Function.Embedding.subtype _)
  have pins (i : Fin r) : pin i ∈ S := (embed i).2
  refine ⟨⟨pin,fun i => hS (pins i),?_⟩⟩
  intro R eqv
  obtain ⟨next,inj,conn⟩ := partition_cycles R eqv
  obtain ⟨f,dis⟩ := route_family G S pin next hr ((card_le_card hS).trans_eq size) pins degree sep
  let E := familyPairs f
  let T := E ∩ side
  have symm {u v : V} (h : (u,v) ∈ E) : (v,u) ∈ E := by
    obtain ⟨i,adj⟩ := (family_mem ..).mp h
    exact (family_mem ..).mpr ⟨i,adj.symm⟩
  have equiv (z : V → Bool) : respects T z ↔ respects E z := by
    constructor
    · intro ok u v h
      obtain ⟨i,adj⟩ := (family_mem ..).mp h
      have physical := (f i).walk.toSubgraph.adj_sub adj
      rcases physical.2 with left | right
      · exact ok u v (mem_inter.mpr ⟨h,left⟩)
      · exact (ok v u (mem_inter.mpr ⟨symm h,right⟩)).symm
    · exact fun ok _ _ h => ok _ _ (mem_inter.mp h).1
  have endpoints (p : V × V) (h : p ∈ T) : p.1 ∈ pool ∧ p.2 ∈ pool := by
    obtain ⟨i,adj⟩ := (family_mem f p.1 p.2).mp (mem_inter.mp h).1
    exact ⟨hS ((f i).inside _ (SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj)),
      hS ((f i).inside _ (SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj.symm))⟩
  refine ⟨T,inter_subset_right,endpoints,(card_le_card inter_subset_left).trans (family_size f pin.injective inj dis),?_,?_,?_⟩
  · intro v
    have cap := family_row f pin.injective inj dis v
    constructor
    · apply le_trans (card_le_card ?_) cap
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,symm ((mem_inter.mp (mem_filter.mp hu).2).1)⟩
    · apply le_trans (card_le_card ?_) cap
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (mem_filter.mp hu).2).1⟩
  · intro z ok i j hij
    have along := family_sound f z ((equiv z).mp ok)
    have rel := (conn i j).mp hij
    clear hij
    induction rel with
    | rel a b he => exact he ▸ along a
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · intro z same
    have step (i : Fin r) := same i (next i) ((conn ..).mpr (.rel _ _ rfl))
    obtain ⟨col,hp,good⟩ := family_extension f pin.injective dis z false step
    exact ⟨col,hp,(equiv col).mpr good⟩

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

theorem pools_exist (s t : V) (n : 4096*r+3 ≤ Fintype.card V) : ∃ A B : Finset V,
    Disjoint A B ∧ s ∉ A ∧ t ∉ A ∧ s ∉ B ∧ t ∉ B ∧ A.card = 2048*r ∧ B.card = 2048*r := by
  classical
  let pool := ((univ : Finset V).erase s).erase t
  have drop (T : Finset V) (v : V) : T.card ≤ (T.erase v).card+1 := by
    by_cases hv : v ∈ T
    · exact (card_erase_add_one hv).ge
    · simp [erase_eq_of_notMem hv]
  have h₁ := drop univ s
  have h₂ := drop (univ.erase s) t
  have hpool : 4096*r ≤ pool.card := by simp only [card_univ] at h₁; dsimp [pool]; omega
  obtain ⟨A,hs,ha⟩ := exists_subset_card_eq (s := pool) (show 2048*r ≤ pool.card by omega)
  have rest := card_sdiff_of_subset hs
  obtain ⟨B,hb,sz⟩ := exists_subset_card_eq (s := pool \ A) (show 2048*r ≤ (pool \ A).card by omega)
  have bsub : B ⊆ pool := hb.trans sdiff_subset
  have noS : s ∉ pool := by simp [pool]
  have noT : t ∉ pool := by simp [pool]
  exact ⟨A,B,disjoint_left.mpr (fun u hu hv => (mem_sdiff.mp (hb hv)).2 hu),
    fun h => noS (hs h),fun h => noT (hs h),fun h => noS (bsub h),fun h => noT (bsub h),ha,sz⟩

private theorem panel_from_edges (hr : 0 < r) (A : Finset V) (X : Finset (V×V))
    (size : A.card = 2048*r) (many : A.card*(A.card-1) ≤ 3*(A.offDiag ∩ X).card) : Nonempty (Panel r A X) := by
  apply dense_panel hr A X size
  apply many.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro p hp
  obtain ⟨hp,hx⟩ := mem_inter.mp hp
  obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hp
  exact mem_arcs.mpr ⟨h1,h2,ne,Or.inl hx⟩

theorem panels_of_balance (hr : 0 < r) (A B : Finset V) (dis : Disjoint A B)
    (ha : A.card = 2048*r) (hb : B.card = 2048*r) (X : Finset (V×V))
    (left : (A.offDiag ∪ B.offDiag).card ≤ 3*((A.offDiag ∪ B.offDiag) ∩ X).card)
    (right : (A.offDiag ∪ B.offDiag).card ≤ 3*((A.offDiag ∪ B.offDiag) \ X).card) :
    (Nonempty (Panel r A X) ∧ Nonempty (Panel r B (univ \ X))) ∨
    (Nonempty (Panel r B X) ∧ Nonempty (Panel r A (univ \ X))) := by
  classical
  have split : Disjoint A.offDiag B.offDiag := disjoint_left.mpr fun p h h' =>
    disjoint_left.mp dis (mem_offDiag.mp h).1 (mem_offDiag.mp h').1
  have cut (T : Finset (V×V)) : ((A.offDiag ∪ B.offDiag) ∩ T).card = (A.offDiag ∩ T).card + (B.offDiag ∩ T).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (split.mono inter_subset_left inter_subset_left)]
  have complement (T : Finset (V×V)) : T ∩ (univ \ X) = T \ X := by ext; simp
  rw [← complement,cut] at right
  rw [cut] at left
  rw [card_union_of_disjoint split] at left right
  have a := card_inter_add_card_sdiff A.offDiag X
  have b := card_inter_add_card_sdiff B.offDiag X
  have qa : A.offDiag.card = A.card*(A.card-1) := by rw [offDiag_card,Nat.mul_sub_left_distrib,Nat.mul_one]
  have qb : B.offDiag.card = B.card*(B.card-1) := by rw [offDiag_card,Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [← complement] at a b
  have same : A.card = B.card := ha.trans hb.symm
  by_cases first : A.card*(A.card-1) ≤ 3*(A.offDiag ∩ X).card ∧
      B.card*(B.card-1) ≤ 3*(B.offDiag ∩ (univ \ X)).card
  · exact Or.inl ⟨panel_from_edges hr A X ha first.1,panel_from_edges hr B _ hb first.2⟩
  · rw [same] at qa first
    refine Or.inr ⟨panel_from_edges hr B X hb (by omega),panel_from_edges hr A _ ha ?_⟩
    rw [same]; omega

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

abbrev Partition (I : Type) := {R : I → I → Prop // Equivalence R}

def separated {I : Type} (R Q : Partition I) (s t : I) :=
  ¬ Relation.EqvGen (fun u v => R.1 u v ∨ Q.1 u v) s t

theorem separate_colors {I : Type} (R : I → I → Prop) (s t : I) :
    (¬ Relation.EqvGen R s t) ↔ ∃ z : I → Bool, z s ≠ z t ∧ ∀ u v, R u v → z u = z v := by
  classical
  constructor
  · intro h
    refine ⟨fun u => decide (Relation.EqvGen R s u),?_,?_⟩
    · simp [h, Relation.EqvGen.refl s]
    · intro u v e
      have ev := Relation.EqvGen.rel _ _ e
      apply decide_eq_decide.mpr
      exact ⟨fun q => .trans _ _ _ q ev,fun q => .trans _ _ _ q (.symm _ _ ev)⟩
  · rintro ⟨z,ne,edges⟩ same
    apply ne
    clear ne
    induction same with
    | rel a b h => exact edges a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'

noncomputable def bridges (s t : V) (i₀ i₁ : Fin r) (a b : Fin r ↪ V) : Finset (V×V) :=
  (univ.image (fun i => (a i,b i))) ∪ {(s,a i₀),(t,a i₁)}

omit [Fintype V] in
private theorem bridges_ok {C : Type} (s t : V) (i₀ i₁ : Fin r) (a b : Fin r ↪ V) (z : V → C) :
    respects (bridges s t i₀ i₁ a b) z ↔ (∀ i, z (a i) = z (b i)) ∧ z s = z (a i₀) ∧ z t = z (a i₁) := by
  classical
  constructor
  · intro h
    refine ⟨fun i => h _ _ (by simp [bridges]),?_,?_⟩
    · exact h _ _ (by simp [bridges])
    · exact h _ _ (by simp [bridges])
  · rintro ⟨e,e₀,e₁⟩ u v hm
    simp only [bridges,mem_union,mem_image,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq] at hm
    rcases hm with ⟨i,ha,hb⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha ▸ hb ▸ e i
    · exact e₀
    · exact e₁

theorem panels_semantics {A B : Finset V} {X Y : Finset (V×V)}
    (a : Panel r A X) (b : Panel r B Y) (ab : Disjoint A B) {s t : V} (st : s ≠ t)
    (sa : s ∉ A) (ta : t ∉ A) (sb : s ∉ B) (tb : t ∉ B) (i₀ i₁ : Fin r)
    (R Q : Partition (Fin r)) {red blue : Finset (V×V)}
    (rin : ∀ p ∈ red, p.1 ∈ A ∧ p.2 ∈ A) (bin : ∀ p ∈ blue, p.1 ∈ B ∧ p.2 ∈ B)
    (rs : ∀ z : V → Bool, respects red z → ∀ i j, R.1 i j → z (a.pin i) = z (a.pin j))
    (bs : ∀ z : V → Bool, respects blue z → ∀ i j, Q.1 i j → z (b.pin i) = z (b.pin j))
    (rc : ∀ z : Fin r → Bool, (∀ i j, R.1 i j → z i = z j) → ∃ col : V → Bool, (∀ i, col (a.pin i) = z i) ∧ respects red col)
    (bc : ∀ z : Fin r → Bool, (∀ i j, Q.1 i j → z i = z j) → ∃ col : V → Bool, (∀ i, col (b.pin i) = z i) ∧ respects blue col) :
    (∃ col : V → Bool, col s ≠ col t ∧ respects ((red ∪ blue) ∪ bridges s t i₀ i₁ a.pin b.pin) col) ↔ separated R Q i₀ i₁ := by
  classical
  rw [separated,separate_colors]
  constructor
  · rintro ⟨z,ne,h⟩
    have redok : respects red z := fun u v h' => h u v (mem_union_left _ (mem_union_left _ h'))
    have blueok : respects blue z := fun u v h' => h u v (mem_union_left _ (mem_union_right _ h'))
    obtain ⟨pin,atS,atT⟩ := (bridges_ok ..).mp (fun u v h' => h u v (mem_union_right _ h'))
    refine ⟨fun i => z (a.pin i),fun eq => ne (atS.trans (eq.trans atT.symm)),?_⟩
    intro u v rel
    rcases rel with h | h
    · exact rs z redok u v h
    · exact (pin u).trans ((bs z blueok u v h).trans (pin v).symm)
  · rintro ⟨z,ne,h⟩
    obtain ⟨za,pa,ra⟩ := rc z (fun i j h' => h i j (Or.inl h'))
    obtain ⟨zb,pb,rb⟩ := bc z (fun i j h' => h i j (Or.inr h'))
    let f (v : V) := if v ∈ A then za v else if v ∈ B then zb v else if v = s then z i₀ else z i₁
    have af {v} (hv : v ∈ A) : f v = za v := by simp [f,hv]
    have bf {v} (hv : v ∈ B) : f v = zb v := by
      have na : v ∉ A := fun ha => disjoint_left.mp ab ha hv
      simp [f,hv,na]
    have fs : f s = z i₀ := by simp [f,sa,sb]
    have ft : f t = z i₁ := by simp [f,ta,tb,st.symm]
    refine ⟨f,by simpa only [fs,ft] using ne,?_⟩
    have bridge := (bridges_ok s t i₀ i₁ a.pin b.pin f).mpr (by
      simp only [af (a.pins _),bf (b.pins _),pa,pb,fs,ft,and_self,implies_true])
    intro u v hm
    rcases mem_union.mp hm with hh | hh
    · rcases mem_union.mp hh with hh | hh
      · simpa only [af (rin _ hh).1,af (rin _ hh).2] using ra u v hh
      · simpa only [bf (bin _ hh).1,bf (bin _ hh).2] using rb u v hh
    · exact bridge u v hh

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

noncomputable def around (p : V → V → V × V) (T : Finset (V × V)) (u : V) : Finset V := by
  classical exact univ.filter (fun v => p u v ∈ T)

private theorem matching_around {I : Type} [Fintype I] (a b : I → V) (ha : Function.Injective a) (hb : Function.Injective b) (u : V) :
    let T := univ.image fun j => (a j,b j)
    (around Prod.mk T u).card ≤ 1 ∧ (around (fun v w => (w,v)) T u).card ≤ 1 := by
  classical
  constructor <;> apply card_le_one.mpr <;> intro v hv w hw
  · obtain ⟨i,_,h⟩ := mem_image.mp (mem_filter.mp hv).2
    obtain ⟨j,_,h'⟩ := mem_image.mp (mem_filter.mp hw).2
    have eq := ha ((Prod.mk.inj h).1.trans (Prod.mk.inj h').1.symm)
    subst j
    exact (Prod.mk.inj h).2.symm.trans (Prod.mk.inj h').2
  · obtain ⟨i,_,h⟩ := mem_image.mp (mem_filter.mp hv).2
    obtain ⟨j,_,h'⟩ := mem_image.mp (mem_filter.mp hw).2
    have eq := hb ((Prod.mk.inj h).2.trans (Prod.mk.inj h').2.symm)
    subst j
    exact (Prod.mk.inj h).1.symm.trans (Prod.mk.inj h').1

private theorem around_union (p : V → V → V × V) (A B : Finset (V×V)) (u : V) :
    around p (A ∪ B) u = around p A u ∪ around p B u := by classical ext; simp [around]

theorem sparse_union (hr : 0 < r) (s t : V) (st : s ≠ t) (i₀ i₁ : Fin r) (ne : i₀ ≠ i₁) (a b : Fin r ↪ V)
    (A B : Finset V) (ab : Disjoint A B) (red blue : Finset (V × V))
    (rin : ∀ p ∈ red, p.1 ∈ A ∧ p.2 ∈ A) (bin : ∀ p ∈ blue, p.1 ∈ B ∧ p.2 ∈ B)
    (rc : red.card ≤ 148*r) (bc : blue.card ≤ 148*r)
    (rd : ∀ u, (around Prod.mk red u).card ≤ 4 ∧ (around (fun v w => (w,v)) red u).card ≤ 4)
    (bd : ∀ u, (around Prod.mk blue u).card ≤ 4 ∧ (around (fun v w => (w,v)) blue u).card ≤ 4) :
    let total := (red ∪ blue) ∪ bridges s t i₀ i₁ a b
    total.card ≤ 680*r ∧ ∀ u, (around Prod.mk total u).card ≤ 6 ∧ (around (fun v w => (w,v)) total u).card ≤ 6 := by
  classical
  let joins := univ.image fun i => (a i,b i)
  let ends : Finset (V×V) := {(s,a i₀),(t,a i₁)}
  have bridge : bridges s t i₀ i₁ a b = joins ∪ ends := rfl
  have paircap : ends.card ≤ 2 := card_le_two ..
  have joincap : joins.card ≤ r := by simpa [joins] using (card_image_le (s := (univ : Finset (Fin r))) (f := fun i => (a i,b i)))
  have ej (j : Bool) : (cond j s t, cond j (a i₀) (a i₁)) ∈ ends := by cases j <;> simp [ends]
  have endsEq : ends = univ.image (fun j : Bool => (cond j s t,cond j (a i₀) (a i₁))) := by
    ext p
    constructor
    · rintro h
      rcases mem_insert.mp h with eq | eq
      · exact mem_image.mpr ⟨true,mem_univ _,eq.symm⟩
      · exact mem_image.mpr ⟨false,mem_univ _,(mem_singleton.mp eq).symm⟩
    · rintro h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ej j
  have sa : Function.Injective (fun j : Bool => cond j s t) := by intro i j; cases i <;> cases j <;> simp [st,st.symm]
  have ta : Function.Injective (fun j : Bool => cond j (a i₀) (a i₁)) := by intro i j; cases i <;> cases j <;> simp [ne,ne.symm]
  dsimp only
  rw [bridge]
  constructor
  · have h₁ := card_union_le red blue
    have h₂ := card_union_le joins ends
    have h₃ := card_union_le (red ∪ blue) (joins ∪ ends)
    omega
  · intro u
    have jc := matching_around a b a.injective b.injective u
    have ec := matching_around _ _ sa ta u
    change (around _ joins _).card ≤ 1 ∧ (around _ joins _).card ≤ 1 at jc
    rw [←endsEq] at ec
    have bound (p : V → V → V×V) (center : ∀ v, (p u v).1 = u ∨ (p u v).2 = u)
        (rdeg : (around p red u).card ≤ 4) (bdeg : (around p blue u).card ≤ 4)
        (jdeg : (around p joins u).card ≤ 1) (edeg : (around p ends u).card ≤ 1) :
        (around p ((red ∪ blue) ∪ (joins ∪ ends)) u).card ≤ 6 := by
      have single (pool : Finset V) (side : Finset (V×V)) (h : ∀ q ∈ side, q.1 ∈ pool ∧ q.2 ∈ pool) (out : u ∉ pool) : around p side u = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hh := h _ (mem_filter.mp hv).2
        rcases center v with eq | eq <;> aesop
      have either : around p red u = ∅ ∨ around p blue u = ∅ := by
        by_cases x : u ∈ A
        · exact Or.inr (single B blue bin (fun y => disjoint_left.mp ab x y))
        · exact Or.inl (single A red rin x)
      simp only [around_union]
      have dynBound : (around p red u ∪ around p blue u).card ≤ 4 := by
        rcases either with x | x
        · simpa [x] using bdeg
        · simpa [x] using rdeg
      have c₁ := card_union_le (around p joins u) (around p ends u)
      have c₂ := card_union_le (around p red u ∪ around p blue u) (around p joins u ∪ around p ends u)
      omega
    exact ⟨bound _ (fun _ => Or.inl rfl) (rd u).1 (bd u).1 jc.1 ec.1,
      bound _ (fun _ => Or.inr rfl) (rd u).2 (bd u).2 jc.2 ec.2⟩

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Arc (V : Type) := {p : V×V // p.1 ≠ p.2}

def wire (T : Finset (V×V)) (e : Arc V) : Bool := decide (e.val ∉ T)

def active (x : Arc V → Bool) (a b : V) := ∃ e : Arc V, e.val = (a,b) ∧ x e = false

def target (s t : V) (x : Arc V → Bool) := ∃ f : Option V → Equiv.Perm (ZMod 3),
  TrianglePorts.link f none (some s) 0 ∧ TrianglePorts.link f none (some t) 1 ∧
  ∀ e, x e = false → TrianglePorts.link f (some e.val.1) (some e.val.2) 0

open Classical in
def sparse (r : ℕ) (x : Arc V → Bool) := (univ.filter (fun e => x e = false)).card ≤ 680*r ∧
  ∀ a, (univ.filter (active x a)).card ≤ 6 ∧ (univ.filter (fun b => active x b a)).card ≤ 6

omit [Fintype V] in
theorem wire_target (T : Finset (V × V)) (s t : V) :
    target s t (wire T) ↔ ∃ col : V → Bool, col s ≠ col t ∧ respects T col := by
  classical
  let R (u v : V) := (u,v) ∈ T
  change _ ↔ ∃ col : V → Bool, col s ≠ col t ∧ ∀ u v, R u v → col u = col v
  rw [← separate_colors R]
  rw [← TrianglePorts.target_iff R]
  constructor
  · rintro ⟨f,h₁,h₂,edges⟩
    refine ⟨f,h₁,h₂,?_⟩
    intro u v h
    by_cases ne : u = v
    · subst v; exact (TrianglePorts.link_iff ..).mpr rfl
    · exact edges ⟨(u,v),ne⟩ (by simpa [wire,R] using h)
  · rintro ⟨f,h₁,h₂,edges⟩
    refine ⟨f,h₁,h₂,?_⟩
    intro e h
    exact edges _ _ (by simpa [wire,R] using h)

theorem wire_sparse (r : ℕ) (T : Finset (V × V)) (cap : T.card ≤ 680*r)
    (degrees : ∀ u, (around Prod.mk T u).card ≤ 6 ∧ (around (fun v w => (w,v)) T u).card ≤ 6) : sparse r (wire T) := by
  classical
  have sub {u v : V} (h : active (wire T) u v) : (u,v) ∈ T := by
    obtain ⟨e,eq,h⟩ := h
    simpa [wire,eq] using h
  constructor
  · let L := univ.filter (fun e : Arc V => wire T e = false)
    have lift : L.image Subtype.val ⊆ T := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      simpa [wire] using (mem_filter.mp he).2
    change L.card ≤ _
    rw [←card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card lift).trans cap
  · intro u
    constructor
    · apply le_trans (card_le_card ?_) (degrees u).1
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hv).2⟩
    · apply le_trans (card_le_card ?_) (degrees u).2
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hv).2⟩

end SparseRouting

namespace SparseRouting
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

abbrev Table (r : ℕ) := {R : Finset (Fin r × Fin r) // Equivalence (fun i j => (i,j) ∈ R)}

def asPart (R : Table r) : Partition (Fin r) := ⟨fun i j => (i,j) ∈ R.val,R.property⟩

def splice (U : Finset (Arc V)) (x y : Arc V → Bool) (e : Arc V) := if e ∈ U then x e else y e

structure CutModel (r : ℕ) (s t : V) (z o : Fin r) (U : Finset (Arc V)) where
  left : Table r → Arc V → Bool
  right : Table r → Arc V → Bool
  promised : ∀ R Q, sparse r (splice U (left R) (right Q))
  correct : ∀ R Q, target s t (splice U (left R) (right Q)) ↔
    ¬Relation.EqvGen (fun i j => (i,j) ∈ R.val ∨ (i,j) ∈ Q.val) z o

private theorem assemble (hr : 0 < r) (s t : V) (st : s ≠ t) (z o : Fin r) (ne : z ≠ o)
    (U : Finset (Arc V)) (A B : Finset V) (ab : Disjoint A B)
    (sa : s ∉ A) (ta : t ∉ A) (sb : s ∉ B) (tb : t ∉ B)
    (a : Panel r A (U.image Subtype.val)) (b : Panel r B (univ \ U.image Subtype.val)) : Nonempty (CutModel r s t z o U) := by
  classical
  choose red rsub rin rsize rdeg rs rc using (fun R : Table r => a.realize (asPart R).1 R.2)
  choose blue bsub bin bsize bdeg bs bc using (fun Q : Table r => b.realize (asPart Q).1 Q.2)
  let F := bridges s t z o a.pin b.pin
  let left (R : Table r) := wire (red R ∪ F)
  let right (Q : Table r) := wire (blue Q ∪ F)
  have merge (R Q : Table r) : splice U (left R) (right Q) = wire ((red R ∪ blue Q) ∪ F) := by
    funext e
    by_cases he : e ∈ U
    · have pos : e.val ∈ U.image Subtype.val := mem_image_of_mem _ he
      have no : e.val ∉ blue Q := fun h => (mem_sdiff.mp (bsub Q h)).2 pos
      simp [splice,he,left,wire,no]
    · have no : e.val ∉ red R := by
        intro h
        obtain ⟨f,hf,eq⟩ := mem_image.mp (rsub R h)
        exact he ((Subtype.ext eq : f = e) ▸ hf)
      simp [splice,he,right,wire,no]
  refine ⟨⟨left,right,?_,?_⟩⟩
  · intro R Q
    rw [merge]
    obtain ⟨sz,degree⟩ := sparse_union hr s t st z o ne a.pin b.pin A B ab (red R) (blue Q)
      (rin R) (bin Q) (rsize R) (bsize Q) (fun u => ⟨(rdeg R u).2,(rdeg R u).1⟩)
      (fun u => ⟨(bdeg Q u).2,(bdeg Q u).1⟩)
    exact wire_sparse r _ sz degree
  · intro R Q
    rw [merge,wire_target]
    exact panels_semantics a b ab st sa ta sb tb z o (asPart R) (asPart Q) (rin R) (bin Q) (rs R) (bs Q) (rc R) (bc Q)

theorem physical (r : ℕ) (hr : 0 < r) (s t : V) (st : s ≠ t) (z o : Fin r) (ne : z ≠ o)
    (room : 4096*r+3 ≤ Fintype.card V) : ∃ W : Finset (Arc V), W.card = 2*(2048*r)*(2048*r-1) ∧
    ∀ U : Finset (Arc V), W.card ≤ 3*(U ∩ W).card → W.card ≤ 3*(W \ U).card → Nonempty (CutModel r s t z o U) := by
  classical
  obtain ⟨A,B,ab,sa,ta,sb,tb,ha,hb⟩ := pools_exist s t room
  let F := A.offDiag ∪ B.offDiag
  let val : Arc V ↪ V×V := ⟨Subtype.val,Subtype.val_injective⟩
  let W := univ.filter (fun e : Arc V => e.val ∈ F)
  have mapW : W.map val = F := by
    ext p
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp he).2
    · intro hp
      have hn : p.1 ≠ p.2 := by
        rcases mem_union.mp hp with h | h <;> exact (mem_offDiag.mp h).2.2
      exact mem_map.mpr ⟨⟨p,hn⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have size : W.card = 2*(2048*r)*(2048*r-1) := by
    have dis : Disjoint A.offDiag B.offDiag := disjoint_left.mpr fun _ hp hq => disjoint_left.mp ab (mem_offDiag.mp hp).1 (mem_offDiag.mp hq).1
    rw [← card_map val,mapW,show F = A.offDiag ∪ B.offDiag from rfl,card_union_of_disjoint dis,offDiag_card,offDiag_card,ha,hb]
    have identity (q : ℕ) : q*q-q = q*(q-1) := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    rw [identity]
    ring
  refine ⟨W,size,?_⟩
  intro U L H
  let X := U.map val
  have hX : X = U.image Subtype.val := map_eq_image val U
  have wl : F.card ≤ 3*(F ∩ X).card := by simpa only [←mapW,X,←map_inter,card_map,inter_comm] using L
  have wr : F.card ≤ 3*(F \ X).card := by simpa only [←mapW,X,←Finset.map_sdiff,card_map] using H
  obtain ⟨⟨a⟩,⟨b⟩⟩ | ⟨⟨a⟩,⟨b⟩⟩ := panels_of_balance hr A B ab ha hb X wl wr
  · rw [hX] at a b
    exact assemble hr s t st z o ne U A B ab sa ta sb tb a b
  · rw [hX] at a b
    exact assemble hr s t st z o ne U B A ab.symm sb tb sa ta a b

end SparseRouting

namespace CutCounting
open Finset
variable {N S X Y : Type} [Fintype N] [DecidableEq N] [Fintype S]

abbrev Inner (D : Finset N) (c : N) := {n : N // n ∈ D ∧ n ≠ c}
abbrev Outer (D : Finset N) := {n : N // n ∉ D}

def paste (D : Finset N) (c : N) (q : S) (a : Inner D c → S) (b : Outer D → S) (n : N) : S :=
  if eq : n = c then q else if h : n ∈ D then a ⟨n,h,eq⟩ else b ⟨n,h⟩

def split (D : Finset N) (c : N) (hc : c ∈ D) : (N → S) ≃ S × (Inner D c → S) × (Outer D → S) where
  toFun x := (x c,fun n => x n.1,fun n => x n.1)
  invFun z := paste D c z.1 z.2.1 z.2.2
  left_inv x := by funext n; by_cases eq : n = c <;> by_cases h : n ∈ D <;> simp [paste,eq,h]
  right_inv := by
    rintro ⟨q,a,b⟩
    apply Prod.ext (by simp [paste])
    apply Prod.ext
    · funext n; rcases n with ⟨n,hn,hc⟩; simp [paste,hn,hc]
    · funext n; rcases n with ⟨n,hn⟩
      have ne : n ≠ c := fun eq => hn (eq ▸ hc)
      simp [paste,hn,ne]

omit [Fintype N] [Fintype S] in
theorem agree_in (D : Finset N) (c : N) (q : S) (a : Inner D c → S) (b : Outer D → S) {n : N} (hn : n ∈ D) :
    paste D c q a b n = paste D c q a (fun _ => q) n := by by_cases eq : n = c <;> simp [paste,eq,hn]

omit [Fintype N] [Fintype S] in
theorem agree_out (D : Finset N) (c : N) (q : S) (a : Inner D c → S) (b : Outer D → S) {n : N} (hn : n ∉ D ∨ n = c) :
    paste D c q a b n = paste D c q (fun _ => q) b n := by
  rcases hn with h | rfl
  · by_cases eq : n = c <;> simp [paste,eq,h]
  · simp [paste]

noncomputable def ind (p : Prop) : ℕ := by classical exact if p then 1 else 0
private theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by classical by_cases a : p <;> by_cases b : q <;> simp [ind,a,b]

open Classical in
theorem filter_factor (D : Finset N) (c : N) (hc : c ∈ D) (P : X → Y → (N → S) → Prop)
    (L : X → S → (Inner D c → S) → Prop) (R : Y → S → (Outer D → S) → Prop)
    (iff' : ∀ x y q a b, P x y (paste D c q a b) ↔ L x q a ∧ R y q b) :
    ∃ A : X → S → ℕ, ∃ B : S → Y → ℕ, ∀ x y, (univ.filter (P x y)).card = ∑ q, A x q * B q y := by
  classical
  refine ⟨fun x q => ∑ a, ind (L x q a),fun q y => ∑ b, ind (R y q b),?_⟩
  intro x y
  let e := split (S := S) D c hc
  calc
    _ = ∑ lab : N → S, ind (P x y lab) := (sum_boole (R := ℕ) _ _).symm
    _ = ∑ z : S × (Inner D c → S) × (Outer D → S), ind (P x y (e.symm z)) := (e.symm.sum_comp _).symm
    _ = ∑ q, ∑ a, ∑ b, ind (L x q a) * ind (R y q b) := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl; intro q _; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      change ind (P x y (paste D c q a b)) = _
      rw [propext (iff' ..),ind_and]
    _ = _ := by
      simp only [sum_mul,mul_sum]
      apply sum_congr rfl; intro q _; rw [sum_comm]

end CutCounting

namespace CutCounting
open Finset
variable {N E S X Y : Type} [Fintype N] [DecidableEq N] [DecidableEq E] [Fintype S]

def localOk (leaf : N → Option E) (left right : N → N) (read : N → Bool → S → Prop)
    (join : N → S → S → S → Prop) (x : E → Bool) (lab : N → S) (u : N) :=
  (∀ e, leaf u = some e → read u (x e) (lab u)) ∧ (leaf u = none → join u (lab (left u)) (lab (right u)) (lab u))

omit [Fintype N] [DecidableEq N] [DecidableEq E] [Fintype S] in
private theorem same_local (leaf : N → Option E) (left right : N → N) (read : N → Bool → S → Prop)
    (join : N → S → S → S → Prop) (x x' : E → Bool) (lab lab' : N → S) (u : N)
    (center : lab u = lab' u) (input : ∀ e, leaf u = some e → x e = x' e)
    (children : leaf u = none → lab (left u) = lab' (left u) ∧ lab (right u) = lab' (right u)) :
    localOk leaf left right read join x lab u ↔ localOk leaf left right read join x' lab' u := by
  unfold localOk
  rw [center]
  apply and_congr
  · exact forall_congr' fun e => imp_congr_right fun he => by rw [input e he]
  · exact imp_congr_right fun he => by rw [(children he).1,(children he).2]

open Classical in
theorem subtree_factor (leaf : N → Option E) (left right : N → N) (root cut : N) (D : Finset N) (U : Finset E)
    (inCut : cut ∈ D) (leaf_side : ∀ n e, leaf n = some e → (n ∈ D ↔ e ∈ U))
    (closed : ∀ n ∈ D, leaf n = none → left n ∈ D ∧ right n ∈ D)
    (boundary : ∀ n ∉ D, leaf n = none → (left n ∉ D ∨ left n = cut) ∧ (right n ∉ D ∨ right n = cut))
    (x : X → E → Bool) (y : Y → E → Bool)
    (read : N → Bool → S → Prop) (join : N → S → S → S → Prop) (accept : S → Prop) :
    ∃ A : X → S → ℕ, ∃ B : S → Y → ℕ, ∀ i j,
      (univ.filter (fun lab : N → S => accept (lab root) ∧ ∀ u,
        localOk leaf left right read join (fun e => if e ∈ U then x i e else y j e) lab u)).card = ∑ q, A i q * B q j := by
  classical
  let test := localOk leaf left right read join
  let L (i : X) (q : S) (a : Inner D cut → S) :=
    let f := paste D cut q a (fun _ => q)
    (root ∈ D → accept (f root)) ∧ ∀ n ∈ D, test (x i) f n
  let R (j : Y) (q : S) (b : Outer D → S) :=
    let f := paste D cut q (fun _ => q) b
    (root ∉ D → accept (f root)) ∧ ∀ n ∉ D, test (y j) f n
  let P (i : X) (j : Y) (lab : N → S) := accept (lab root) ∧ ∀ u, test (fun e => if e ∈ U then x i e else y j e) lab u
  suffices iff' : ∀ i j q a b, P i j (paste D cut q a b) ↔ L i q a ∧ R j q b by
    obtain ⟨A,B,h⟩ := filter_factor D cut inCut P L R iff'
    refine ⟨A,B,fun i j => ?_⟩
    rw [← h]
    apply congrArg Finset.card
    ext lab
    simp [P,test]
  intro i j q a b
  let mixed (e : E) := if e ∈ U then x i e else y j e
  let f := paste D cut q a b
  let fi := paste D cut q a (fun _ => q)
  let fo := paste D cut q (fun _ => q) b
  have leftLab {u} (hu : u ∈ D) : f u = fi u := agree_in D cut q a b hu
  have rightLab {u} (hu : u ∉ D ∨ u = cut) : f u = fo u := agree_out D cut q a b hu
  have lnode (u) (hu : u ∈ D) : test mixed f u ↔ test (x i) fi u := by
    apply same_local _ _ _ _ _ _ _ _ _ _ (leftLab hu)
    · intro e he; simp [mixed,(leaf_side u e he).mp hu]
    · intro he; exact ⟨leftLab (closed u hu he).1,leftLab (closed u hu he).2⟩
  have rnode (u) (hu : u ∉ D) : test mixed f u ↔ test (y j) fo u := by
    apply same_local _ _ _ _ _ _ _ _ _ _ (rightLab (Or.inl hu))
    · intro e he
      have outside : e ∉ U := fun h => hu ((leaf_side u e he).mpr h)
      simp [mixed,outside]
    · intro he; exact ⟨rightLab (boundary u hu he).1,rightLab (boundary u hu he).2⟩
  change (accept (f root) ∧ ∀ n, test mixed f n) ↔
    ((root ∈ D → accept (fi root)) ∧ ∀ n ∈ D, test (x i) fi n) ∧
      ((root ∉ D → accept (fo root)) ∧ ∀ n ∉ D, test (y j) fo n)
  constructor
  · rintro ⟨acc,nodes⟩
    exact ⟨⟨fun h => leftLab h ▸ acc,fun n h => (lnode n h).mp (nodes n)⟩,
      ⟨fun h => rightLab (Or.inl h) ▸ acc,fun n h => (rnode n h).mp (nodes n)⟩⟩
  · rintro ⟨⟨ai,ni⟩,⟨ao,no⟩⟩
    constructor
    · by_cases h : root ∈ D
      · simpa only [leftLab h] using ai h
      · simpa only [rightLab (Or.inl h)] using ao h
    · intro n
      by_cases h : n ∈ D
      · exact (lnode n h).mpr (ni n h)
      · exact (rnode n h).mpr (no n h)

end CutCounting

namespace HierarchyCut
open Finset

variable {E : Type*} {d : ℕ}
variable (leaf : Fin d → Option E) (left right : Fin d → Fin d)

abbrev Child (u v : Fin d) : Prop := leaf v = none ∧ (left v = u ∨ right v = u)

def Below (u v : Fin d) : Prop := Relation.ReflTransGen (Child leaf left right) u v

noncomputable def leafSet [Fintype E] (a : Fin d) : Finset E := by
  classical
  exact univ.filter (fun e => ∃ u, leaf u = some e ∧ Below leaf left right u a)

theorem mem_leafSet [Fintype E] (a : Fin d) (e : E) :
    e ∈ leafSet leaf left right a ↔ ∃ u, leaf u = some e ∧ Below leaf left right u a := by
  classical
  simp [leafSet]

theorem child_lt (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
    {u v : Fin d} (step : Child leaf left right u v) : u < v := by
  obtain ⟨branch,hl | hr⟩ := step
  · exact hl ▸ (indices v branch).1
  · exact hr ▸ (indices v branch).2.1

theorem below_root [DecidableEq E] (root : Fin d)
    (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
    (parents : ∀ a, (univ.filter (fun p => Child leaf left right a p)).card = if a = root then 0 else 1)
    (u : Fin d) : Below leaf left right u root := by
  classical
  refine (measure (fun a : Fin d => d-a.val)).wf.induction
    (C := fun a => Below leaf left right a root) u ?_
  intro a ih
  by_cases same : a = root
  · subst a
    exact Relation.ReflTransGen.refl
  · let parentSet := univ.filter (fun p => Child leaf left right a p)
    have hc : parentSet.card = 1 := by simpa [parentSet,same] using parents a
    obtain ⟨p,hp⟩ := card_eq_one.mp hc
    have hp_mem : p ∈ parentSet := by rw [hp]; exact mem_singleton_self p
    have step : Child leaf left right a p := (mem_filter.mp hp_mem).2
    have lt := child_lt leaf left right indices step
    have smaller : d-p.val < d-a.val := by have hi := p.isLt; omega
    exact (ih p smaller).head step

theorem leafSet_branch [Fintype E] [DecidableEq E] {a : Fin d} (ha : leaf a = none) :
    leafSet leaf left right a = leafSet leaf left right (left a) ∪ leafSet leaf left right (right a) := by
  classical
  ext e
  simp only [mem_leafSet,mem_union]
  constructor
  · rintro ⟨u,hval,hu⟩
    rcases Relation.ReflTransGen.cases_tail hu with h | ⟨v,uv,step⟩
    · rw [← h,ha] at hval
      contradiction
    · rcases step.2 with hl | hr
      · exact Or.inl ⟨u,hval,hl ▸ uv⟩
      · exact Or.inr ⟨u,hval,hr ▸ uv⟩
  · rintro (⟨u,hval,uv⟩ | ⟨u,hval,uv⟩)
    · exact ⟨u,hval,uv.tail ⟨ha,Or.inl rfl⟩⟩
    · exact ⟨u,hval,uv.tail ⟨ha,Or.inr rfl⟩⟩

theorem leafSet_single [Fintype E] [DecidableEq E] {a : Fin d} {e₀ : E}
    (ha : leaf a = some e₀) : leafSet leaf left right a = {e₀} := by
  classical
  ext e
  simp only [mem_leafSet,mem_singleton]
  constructor
  · rintro ⟨u,hval,hu⟩
    rcases Relation.ReflTransGen.cases_tail hu with h | ⟨_,_,step⟩
    · rw [← h,ha] at hval
      exact (Option.some.inj hval).symm
    · have impossible := step.1
      rw [ha] at impossible
      contradiction
  · rintro rfl
    exact ⟨a,ha,Relation.ReflTransGen.refl⟩

theorem balanced [Fintype E] [DecidableEq E] (root : Fin d)
    (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
    (parents : ∀ a, (univ.filter (fun p => Child leaf left right a p)).card = if a = root then 0 else 1)
    (covers : ∀ e : E, ∃ a, leaf a = some e) (W : Finset E) (large : 3 ≤ W.card) :
    ∃ a, W.card ≤ 3*(leafSet leaf left right a ∩ W).card ∧
      W.card ≤ 3*(W \ leafSet leaf left right a).card := by
  classical
  let weight (p : Fin d) := (leafSet leaf left right p ∩ W).card
  have rootSet : leafSet leaf left right root = univ := by
    apply eq_univ_of_forall
    intro e
    obtain ⟨u,hu⟩ := covers e
    exact (mem_leafSet leaf left right root e).mpr ⟨u,hu,below_root leaf left right root indices parents u⟩
  let good := univ.filter (fun p => W.card ≤ 3*weight p)
  have root_heavy : W.card ≤ 3*weight root := by
    simp [weight,rootSet]
    omega
  have good_nonempty : good.Nonempty :=
    ⟨root,mem_filter.mpr ⟨mem_univ _,root_heavy⟩⟩
  let a := good.min' good_nonempty
  have heavy : W.card ≤ 3*weight a := (mem_filter.mp (min'_mem good good_nonempty)).2
  have light (p : Fin d) (lt : p < a) : 3*weight p < W.card := by
    by_contra! hp
    have mem : p ∈ good := mem_filter.mpr ⟨mem_univ _,hp⟩
    exact (not_le_of_gt lt) (min'_le good p mem)
  have complement : (W \ leafSet leaf left right a).card + weight a = W.card := by
    simp [weight,inter_comm]
  refine ⟨a,heavy,?_⟩
  cases ha : leaf a with
  | some e =>
    have small : weight a ≤ 1 := by
      unfold weight
      rw [leafSet_single leaf left right ha]
      exact (card_le_card inter_subset_left).trans (by simp)
    omega
  | none =>
    have left_light := light (left a) (indices a ha).1
    have right_light := light (right a) (indices a ha).2.1
    have split : leafSet leaf left right a ∩ W =
        (leafSet leaf left right (left a) ∩ W) ∪ (leafSet leaf left right (right a) ∩ W) := by
      rw [leafSet_branch leaf left right ha]
      ext e
      simp only [mem_union,mem_inter]
      tauto
    have bound : weight a ≤ weight (left a) + weight (right a) := by
      unfold weight
      rw [split]
      exact card_union_le _ _
    omega

end HierarchyCut

namespace CutCounting
open Finset HierarchyCut
variable {N E S X Y : Type} [Fintype E] [DecidableEq E] [Fintype S] {d : ℕ}

open Classical in
theorem tree_factor (leaf : Fin d → Option E) (left right : Fin d → Fin d) (root cut : Fin d)
    (parents : ∀ a, (univ.filter (fun p => Child leaf left right a p)).card = if a = root then 0 else 1)
    (unique : ∀ e : E, ∃! a, leaf a = some e) (x : X → E → Bool) (y : Y → E → Bool)
    (read : Fin d → Bool → S → Prop) (join : Fin d → S → S → S → Prop) (accept : S → Prop) :
    ∃ A : X → S → ℕ, ∃ B : S → Y → ℕ, ∀ i j,
      (univ.filter (fun lab : Fin d → S => accept (lab root) ∧ ∀ u,
        localOk leaf left right read join (fun e => if e ∈ leafSet leaf left right cut then x i e else y j e) lab u)).card = ∑ q, A i q * B q j := by
  classical
  let D := univ.filter (fun n => Below leaf left right n cut)
  have memD (n : Fin d) : n ∈ D ↔ Below leaf left right n cut := by simp [D]
  have same {n p q : Fin d} (hp : Child leaf left right n p) (hq : Child leaf left right n q) : p = q := by
    have cap : (univ.filter (fun b => Child leaf left right n b)).card ≤ 1 := by
      rw [parents]; split <;> decide
    exact (card_le_one.mp cap) p (mem_filter.mpr ⟨mem_univ _,hp⟩) q (mem_filter.mpr ⟨mem_univ _,hq⟩)
  have encl {a n} (hn : n ∈ D) (ch : Child leaf left right a n) : a ∈ D :=
    (memD a).mpr (Relation.ReflTransGen.head ch ((memD n).mp hn))
  have frontier {a n} (hn : n ∉ D) (ch : Child leaf left right a n) : a ∉ D ∨ a = cut := by
    by_cases ha : a ∈ D
    · right
      rcases Relation.ReflTransGen.cases_head ((memD a).mp ha) with eq | ⟨p,hp,lo⟩
      · exact eq
      · exact (hn ((memD n).mpr (same hp ch ▸ lo))).elim
    · exact Or.inl ha
  let U := leafSet leaf left right cut
  have side (n : Fin d) (e : E) (h : leaf n = some e) : n ∈ D ↔ e ∈ U := by
    dsimp only [U]
    rw [memD,mem_leafSet]
    constructor
    · exact fun h' => ⟨n,h,h'⟩
    · rintro ⟨v,hv,hbelow⟩
      exact (unique e).unique hv h ▸ hbelow
  have closed (n : Fin d) (hn : n ∈ D) (h : leaf n = none) : left n ∈ D ∧ right n ∈ D := by
    exact ⟨encl hn ⟨h,Or.inl rfl⟩,encl hn ⟨h,Or.inr rfl⟩⟩
  have boundary (n : Fin d) (hn : n ∉ D) (h : leaf n = none) : (left n ∉ D ∨ left n = cut) ∧ (right n ∉ D ∨ right n = cut) := by
    exact ⟨frontier hn ⟨h,Or.inl rfl⟩,frontier hn ⟨h,Or.inr rfl⟩⟩

  obtain ⟨A,B,h⟩ := subtree_factor leaf left right root cut D U ((memD cut).mpr .refl) side closed boundary x y read join accept
  refine ⟨A,B,fun i j => ?_⟩
  rw [← h]
  apply congrArg Finset.card
  ext lab
  simp [U]

end CutCounting

namespace Sep3207
noncomputable section
open Finset Function
variable {α β : Type}
noncomputable abbrev partType [Finite α] : Fintype (Setoid α) := by
  classical
  have inject : Injective (fun P : Setoid α => (fun x y : α => decide (P.r x y))) := by
    intro P Q h; ext x y; have hxy := congrFun (congrFun h x) y; simpa only [decide_eq_decide] using hxy
  letI := Finite.of_injective _ inject
  exact Fintype.ofFinite _
def blocks (P : Setoid α) := Nat.card (Quotient P)
def weight (b : ℕ) : ℤ := (-1 : ℤ)^(b-2) * (b-2).factorial

theorem weight_step {b : ℕ} (hb : 2 ≤ b) : weight (b+1) + b * weight b = weight b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp [weight,show 2+k+1-2=k+1 by omega,show 2+k-2=k by omega,Nat.factorial_succ,pow_succ]
  ring

def alone (p : Setoid α) : Option α → Option (Quotient p) := Option.map (Quotient.mk p)
def attached (p : Setoid α) (q : Quotient p) : Option α → Quotient p := Option.elim' q (Quotient.mk p)
def extend (p : Setoid α) : Option (Quotient p) → Setoid (Option α)
  | none => Setoid.ker (alone p)
  | some q => Setoid.ker (attached p q)

theorem extend_some (p : Setoid α) (s : Option (Quotient p)) (x y : α) :
    (extend p s).r (some x) (some y) ↔ p.r x y := by
  cases s with
  | none => change some (Quotient.mk p x) = some (Quotient.mk p y) ↔ _; simp only [Option.some.injEq,Quotient.eq]
  | some _ => exact Quotient.eq

theorem extend_none (p : Setoid α) (q : Option (Quotient p)) (x : α) :
    (extend p q).r none (some x) ↔ q=some (Quotient.mk p x) := by
  cases q with
  | none => exact Iff.rfl
  | some q => exact Option.some_inj.symm

theorem extend_count_none [Finite α] (p : Setoid α) : blocks (extend p none)=blocks p+1 := by
  classical
  let := Fintype.ofFinite (Quotient p)
  have onto : Surjective (alone p) := by
    intro q; cases q with
    | none => exact ⟨none,rfl⟩
    | some q => obtain ⟨a,rfl⟩ := Quotient.mk_surjective q; exact ⟨some a,rfl⟩
  have eq := Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ onto)
  simpa [blocks,extend,Nat.card_eq_fintype_card] using eq

theorem extend_count_some (p : Setoid α) (q : Quotient p) : blocks (extend p (some q))=blocks p := by
  apply Nat.card_congr (Setoid.quotientKerEquivOfSurjective (attached p q) ?_)
  intro t; obtain ⟨a,rfl⟩ := Quotient.mk_surjective t; exact ⟨some a,rfl⟩

def extendEquiv : (Σ p : Setoid α, Option (Quotient p)) ≃ Setoid (Option α) := by
  classical
  apply Equiv.ofBijective (fun t => extend t.1 t.2)
  constructor
  · rintro ⟨p,s⟩ ⟨q,t⟩ eq
    have h : p=q := by
      apply Setoid.ext; intro a b
      rw [← extend_some p s, ← extend_some q t]
      exact (Setoid.ext_iff.mp eq) (some a) (some b)
    subst q
    have hx (a : α) : (s=some (Quotient.mk p a)) ↔ (t=some (Quotient.mk p a)) :=
      (extend_none p s a).symm.trans (((Setoid.ext_iff.mp eq) none (some a)).trans (extend_none p t a))
    have hq (a : Quotient p) : (s=some a) ↔ (t=some a) := Quotient.inductionOn a hx
    have st : s=t := by
      cases s with
      | none => cases t with
                | none => rfl
                | some v => have contra := (hq v).mpr rfl; cases contra
      | some v => exact ((hq v).mp rfl).symm
    cases st; rfl
  · intro P
    let p := Setoid.comap some P
    by_cases ex : ∃ a : α, P.r none (some a)
    · obtain ⟨a,ha⟩ := ex
      refine ⟨⟨p,some (Quotient.mk p a)⟩,?_⟩
      apply Setoid.ext; intro i j
      cases i with
      | none =>
        cases j with
        | none => exact iff_of_true ((extend _ _).refl _) (P.refl _)
        | some b =>
          rw [extend_none,Option.some.injEq,Quotient.eq]
          exact ⟨fun h => P.trans ha h,fun h => P.trans (P.symm ha) h⟩
      | some b =>
        cases j with
        | none =>
          change (Quotient.mk p b = Quotient.mk p a) ↔ P.r (some b) none
          rw [Quotient.eq]; exact ⟨fun h => P.trans h (P.symm ha),fun h => P.trans h ha⟩
        | some c => exact extend_some ..
    · refine ⟨⟨p,none⟩,?_⟩
      apply Setoid.ext; intro i j
      cases i with
      | none =>
        cases j with
        | none => exact iff_of_true ((extend p none).refl _) (P.refl _)
        | some b => exact iff_of_false (by intro h; cases (extend_none p none b).mp h) (fun h => ex ⟨b,h⟩)
      | some a =>
        cases j with
        | none => exact iff_of_false (fun h => by cases (extend_none p none a).mp ((extend p none).symm h))
                    (fun h => ex ⟨a,P.symm h⟩)
        | some b => exact extend_some ..

end
end Sep3207

namespace Sep3207
noncomputable section
open Finset Function
variable {α β : Type}
open Classical in
def value (P : Setoid α) (z o : α) : ℤ := if P.r z o then 0 else weight (blocks P)
def total [Finite α] (z o : α) : ℤ :=
  letI : Fintype (Setoid α) := partType
  ∑ P : Setoid α, value P z o

theorem two_le_blocks [Finite α] (P : Setoid α) {z o : α} (hne : ¬ P.r z o) : 2 ≤ blocks P := by
  let := Fintype.ofFinite (Quotient P)
  have h : Quotient.mk P z ≠ Quotient.mk P o := fun e => hne (Quotient.exact e)
  have hb := (Fintype.one_lt_card_iff_nontrivial.mpr ⟨_,_,h⟩)
  rw [blocks,Nat.card_eq_fintype_card]; omega

theorem option_total [Finite α] (z o : α) : total (some z) (some o) = total z o := by
  classical
  let : Fintype (Setoid α) := partType
  let : Fintype (Setoid (Option α)) := partType
  let (p : Setoid α) := Fintype.ofFinite (Quotient p)
  unfold total
  rw [← extendEquiv.sum_comp (fun t : Setoid (Option α) => value t (some z) (some o)),Fintype.sum_sigma]
  apply sum_congr rfl; intro p hp
  rw [Fintype.sum_option]
  change value (extend p none) (some z) (some o) +
    ∑ q : Quotient p, value (extend p (some q)) (some z) (some o) = _
  by_cases h : p.r z o
  · simp [value,extend_some,h]
  · have hb : Fintype.card (Quotient p) = blocks p := Nat.card_eq_fintype_card.symm
    simpa [value,extend_some,h,extend_count_none,extend_count_some,nsmul_eq_mul,hb] using weight_step (two_le_blocks p h)

def partCongr (e : α ≃ β) : Setoid α ≃ Setoid β where
  toFun := Setoid.comap e.symm
  invFun := Setoid.comap e
  left_inv p := by ext a b; change p.r (e.symm (e a)) (e.symm (e b)) ↔ _; simp
  right_inv p := by ext a b; change p.r (e (e.symm a)) (e (e.symm b)) ↔ _; simp

theorem total_congr [Finite α] [Finite β] (e : α ≃ β) (z o : α) : total (e z) (e o) = total z o := by
  classical
  let : Fintype (Setoid α) := partType
  let : Fintype (Setoid β) := partType
  unfold total
  rw [← (partCongr e).sum_comp (fun t : Setoid β => value t (e z) (e o))]
  apply sum_congr rfl; intro p hp
  have hr (x y : α) : ((partCongr e) p).r (e x) (e y) ↔ p.r x y := by
    change p.r (e.symm (e x)) (e.symm (e y)) ↔ _; simp
  have hb : blocks p = blocks ((partCongr e) p) := Nat.card_congr (Quotient.congr e (fun x y => (hr x y).symm))
  simp [value,hr,hb]

theorem total_two [Finite α] {z o : α} (hne : z ≠ o) (only : ∀ x : α, x=z ∨ x=o) : total z o=1 := by
  classical
  let : Fintype (Setoid α) := partType
  let := Fintype.ofFinite α
  have hu : (univ : Finset α) = {z,o} := by ext x; simp [only x]
  have hb : blocks (⊥ : Setoid α) = 2 := by
    rw [blocks,Nat.card_congr Setoid.quotientBotEquiv,Nat.card_eq_fintype_card,Fintype.card,hu]
    simp [hne]
  have unique (p : Setoid α) (h : ¬p.r z o) : p=⊥ := by
    apply Setoid.ext; intro a b; change p.r a b ↔ a=b
    rcases only a with rfl|rfl <;> rcases only b with rfl|rfl
    all_goals first | exact iff_of_true (p.refl _) rfl | exact iff_of_false h hne |
      exact iff_of_false (fun hr => h (p.symm hr)) (Ne.symm hne)
  calc
    total z o = ∑ p : Setoid α, (if p=⊥ then (1:ℤ) else 0) := by
      apply sum_congr rfl; intro p hp
      by_cases h : p.r z o
      · have hnep : p ≠ ⊥ := fun e => hne (e ▸ h : (⊥ : Setoid α).r z o)
        simp [value,h,hnep]
      · specialize unique p h
        subst p; simp [value,hne,hb,weight]
    _ = 1 := by simp

theorem total_one [Finite α] {z o : α} (hne : z≠o) : total z o=1 := by
  classical
  suffices claim : ∀ n : ℕ, ∀ (γ : Type) [Fintype γ], Fintype.card γ = n →
      ∀ z o : γ, z≠o → total z o=1 by
    let := Fintype.ofFinite α
    exact claim _ α rfl z o hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ inst hc z o hzo
    by_cases hx : ∃ a : γ, a ≠ z ∧ a ≠ o
    · obtain ⟨a,haz,hao⟩ := hx
      let δ := {b : γ // b≠a}
      let z' : δ := ⟨z, Ne.symm haz⟩
      let o' : δ := ⟨o, Ne.symm hao⟩
      have hlt : Fintype.card δ < n := by
        rw [← hc]
        apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : δ → γ) Subtype.val_injective
        intro onto; obtain ⟨b,hb⟩ := onto a; exact b.property hb
      exact (total_congr (Equiv.optionSubtypeNe a) (some z') (some o')).trans
        ((option_total z' o').trans (ih _ hlt δ rfl z' o' (fun e => hzo (congrArg Subtype.val e))))
    · apply total_two hzo
      intro x; by_contra! hx'; exact hx ⟨x,hx'⟩

end
end Sep3207

namespace Sep3207
noncomputable section
open Finset Function
variable {α : Type}

theorem blocks_correspondence (P : Setoid α) (U : {s : Setoid α // P ≤ s}) :
    blocks (Setoid.correspondence P U) = blocks U.1 := by
  have e : Setoid.correspondence P U = Setoid.ker (Quot.mapRight U.2) := by
    apply Setoid.ext; intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ x y => exact (Quotient.eq (r := U.1)).symm
  rw [e]; exact Nat.card_congr (Setoid.quotientQuotientEquivQuotient P U.1 U.2)

open Classical in
theorem separation_sum [Finite α] (R T : Setoid α) (z o : α) :
    letI : Fintype (Setoid α) := partType
    (if (R ⊔ T).r z o then (0 : ℤ) else 1) =
      ∑ U : Setoid α, if R ≤ U ∧ T ≤ U ∧ ¬ U.r z o then weight (blocks U) else 0 := by
  classical
  let P := R ⊔ T
  let : Fintype (Setoid α) := partType
  let : Fintype (Setoid (Quotient P)) := partType
  let z' := Quotient.mk P z
  let o' := Quotient.mk P o
  calc
    _ = total z' o' := by
      by_cases h : P.r z o
      · have he : z'=o' := Quotient.sound h
        simp only [show (R⊔T).r z o from h,ite_true,he,total]
        simp [value,Setoid.refl]
      · have he : z'≠o' := fun e => h (Quotient.exact e)
        simp only [show ¬ (R⊔T).r z o from h,ite_false,total_one he]
    _ = ∑ U : {s : Setoid α // P ≤ s}, value U.1 z o := by
      unfold total
      rw [← (Setoid.correspondence P).toEquiv.sum_comp (fun t : Setoid (Quotient P) => value t z' o')]
      apply sum_congr rfl; intro u hu
      have h : (Setoid.correspondence P u).r z' o' ↔ u.1.r z o := Iff.rfl
      simp [value,h,blocks_correspondence]
    _ = ∑ U ∈ univ.filter (P ≤ ·), value U z o := by
      symm; apply sum_subtype; simp
    _ = _ := by
      rw [sum_filter]; apply sum_congr rfl; intro u hu
      simp only [P,sup_le_iff,value]
      split_ifs <;> tauto

theorem blocks_antitone [Finite α] {P Q : Setoid α} (h : P≤Q) : blocks Q ≤ blocks P := by
  apply Nat.card_le_card_of_surjective (Quot.mapRight h)
  intro q; obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
  exact ⟨Quotient.mk P a,rfl⟩

end
end Sep3207

namespace Sep3207
noncomputable section
open Finset IncidenceAlgebra
variable {I K : Type} [Fintype I] [PartialOrder I] [CommRing K]

open Classical in
def inclMatrix (I K : Type) [PartialOrder I] [Zero K] [One K] : Matrix I I K :=
  fun a b => if a ≤ b then 1 else 0

theorem incl_inverse [DecidableEq I] : ∃ N : Matrix I I K, N * inclMatrix I K = 1 := by
  classical
  let : LocallyFiniteOrder I := Fintype.toLocallyFiniteOrder
  let f := mu K (α := I)
  refine ⟨Matrix.of (fun a b => f a b), ?_⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.of_apply]
  calc
    _ = ∑ k ∈ Icc i j, f i k * zeta K k j := by
      symm
      apply sum_subset (subset_univ _)
      intro k hk hk'
      by_cases h : i ≤ k
      · have hj : ¬ k ≤ j := fun e => hk' (mem_Icc.mpr ⟨h,e⟩)
        simp [zeta_apply,hj]
      · simp [apply_eq_zero_of_not_le h f]
    _ = (mu K * zeta K : IncidenceAlgebra K I) i j := rfl
    _ = _ := by rw [mu_mul_zeta,IncidenceAlgebra.one_apply]

theorem factor_diagonal {J : Type} [Fintype J] [DecidableEq I]
    (d : I → K) (A : Matrix I J K) (B : Matrix J I K)
    (h : A * B = inclMatrix I K * Matrix.diagonal d * (inclMatrix I K).transpose) :
    ∃ (C : Matrix I J K) (D : Matrix J I K), C * D = Matrix.diagonal d := by
  obtain ⟨N,hN⟩ := incl_inverse (I := I) (K := K)
  have hNt : (inclMatrix I K).transpose * N.transpose = 1 := by
    rw [← Matrix.transpose_mul,hN,Matrix.transpose_one]
  refine ⟨N * A, B * N.transpose, ?_⟩
  calc
    (N * A) * (B * N.transpose) = N * (A * B) * N.transpose := by simp [Matrix.mul_assoc]
    _ = (N * inclMatrix I K) * Matrix.diagonal d * ((inclMatrix I K).transpose * N.transpose) := by
      rw [h]; simp [Matrix.mul_assoc]
    _ = _ := by rw [hN,hNt,Matrix.one_mul,Matrix.mul_one]

end
end Sep3207

namespace Sep3207
noncomputable section
open Finset Function
variable {α : Type} [Fintype α]

abbrev Row (z o : α) (h : ℕ) := {p : Setoid α // ¬p.r z o ∧ blocks p ≤ h+1}
noncomputable abbrev rowType (z o : α) (h : ℕ) : Fintype (Row z o h) := by
  classical
  let : Fintype (Setoid α) := partType
  infer_instance

open Classical in
def graph (p : Setoid α) : Finset (α × α) := univ.filter (fun v => p.r v.1 v.2)

@[simp] theorem mem_graph (p : Setoid α) (a b : α) : (a,b) ∈ graph p ↔ p.r a b := by
  classical
  simp [graph]

open Classical in
def postedBlocks (R : Finset (α × α)) :=
  (univ.image (fun a : α => univ.filter (fun b : α => (a,b) ∈ R))).card

theorem postedBlocks_graph (p : Setoid α) : postedBlocks (graph p) = blocks p := by
  classical
  let f := fun a : α => univ.filter (fun b : α => (a,b) ∈ graph p)
  have key (a b : α) : f a = f b ↔ p.r a b := by
    constructor
    · intro h; have ha : b ∈ f b := by simp [f]
      rw [← h] at ha
      simpa [f] using ha
    · intro h; ext c
      simp only [f,mem_filter,mem_univ,true_and,mem_graph]
      exact ⟨fun e => p.trans (p.symm h) e,fun e => p.trans h e⟩
  let g : α → ↥(univ.image f) := fun a => ⟨f a,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  have hg : Surjective g := by
    intro q; obtain ⟨a,_,ha⟩ := mem_image.mp q.2; exact ⟨a,Subtype.ext ha⟩
  have hp : p = Setoid.ker g := by
    apply Setoid.ext; intro a b
    change p.r a b ↔ g a=g b
    rw [← key,Subtype.ext_iff]
  have card := Nat.card_congr (Setoid.quotientKerEquivOfSurjective g hg)
  calc
    _ = Nat.card ↥(univ.image f) := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; rfl
    _ = blocks (Setoid.ker g) := card.symm
    _ = blocks p := congrArg blocks hp.symm

open Classical in
def postedRows (z o : α) (h : ℕ) :=
  (univ.filter (fun R : Finset (α × α) => Equivalence (fun i j => (i,j) ∈ R))).filter
    (fun R => (z,o) ∉ R ∧ postedBlocks R ≤ h+1)

theorem postedRows_card (z o : α) (h : ℕ) :
    letI : Fintype (Row z o h) := rowType z o h
    (postedRows z o h).card = Fintype.card (Row z o h) := by
  classical
  let : Fintype (Row z o h) := rowType z o h
  let f : Row z o h → ↥(postedRows z o h) := fun p => ⟨graph p.1,by
    simpa [postedRows,postedBlocks_graph] using And.intro p.1.iseqv p.2⟩
  have inj : Injective f := by
    intro p q e; apply Subtype.ext
    apply Setoid.ext; intro a b
    have e' : graph p.1 = graph q.1 := congrArg Subtype.val e
    simp only [← mem_graph,e']
  have onto : Surjective f := by
    rintro ⟨R,hR⟩
    simp only [postedRows,mem_filter,mem_univ,true_and] at hR
    let p : Setoid α := ⟨_,hR.1⟩
    have hgraph : graph p = R := by
      ext x; rcases x with ⟨a,b⟩; exact mem_graph p a b
    refine ⟨⟨p,hR.2.1,?_⟩,Subtype.ext hgraph⟩
    rw [← postedBlocks_graph,hgraph]; exact hR.2.2
  simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm
end
end Sep3207

namespace Sep3207
noncomputable section
open Finset Function
variable {α : Type} [Fintype α]
open Classical in
theorem row_sum (z o : α) (h : ℕ) (r t : Row z o h) :
    letI : Fintype (Row z o h) := rowType z o h
    (if (r.1 ⊔ t.1).r z o then (0 : ℤ) else 1) =
      ∑ u : Row z o h, if r ≤ u ∧ t ≤ u then weight (blocks u.1) else 0 := by
  classical
  let : Fintype (Setoid α) := partType
  let : Fintype (Row z o h) := rowType z o h
  rw [separation_sum]
  let good := fun p : Setoid α => ¬p.r z o ∧ blocks p ≤ h+1
  let term := fun u : Setoid α => if r.1≤u ∧ t.1≤u then weight (blocks u) else 0
  calc
    _ = ∑ u ∈ univ.filter good, term u := by
      rw [sum_filter]; apply sum_congr rfl; intro u hu
      by_cases hr : r.1 ≤ u
      · have hb : blocks u ≤ h+1 := (blocks_antitone hr).trans r.2.2
        simp [term,hr,hb]; split_ifs <;> tauto
      · simp [term,hr]
    _ = _ := by
      change (∑ u ∈ univ.filter good, term u) = ∑ u : {p // good p}, term u.1
      apply sum_subtype
      intro u
      simp [good]

open Classical in
theorem separation_rank (z o : α) {h m w : ℕ} (nonzero : ¬m ∣ (h-1).factorial)
    (A : Setoid α → Fin w → ZMod m) (B : Fin w → Setoid α → ZMod m)
    (factor : ∀ r t, ∑ j, A r j * B j t = if (r ⊔ t).r z o then 0 else 1) :
    (postedRows z o h).card ≤ w := by
  classical
  rw [postedRows_card]
  let I := Row z o h
  let : Fintype I := rowType z o h
  let c (i : I) := weight (blocks i.1)
  let a : Matrix I (Fin w) (ZMod m) := Matrix.of fun i j => A i.1 j
  let b : Matrix (Fin w) I (ZMod m) := Matrix.of fun j i => B j i.1
  let d := fun i : I => (c i : ZMod m)
  have mat : a * b = inclMatrix I (ZMod m) * Matrix.diagonal d * (inclMatrix I (ZMod m)).transpose := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    change (∑ k, A i.1 k * B k j.1) = _
    rw [factor]
    have ht := congrArg (fun k : ℤ => (k : ZMod m)) (row_sum z o h i j)
    simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_one] at ht
    rw [ht]; apply sum_congr rfl; intro u hu
    rw [Matrix.mul_diagonal]
    simp only [inclMatrix,Matrix.transpose_apply,d,c]
    split_ifs <;> simp_all
  obtain ⟨C,D,hCD⟩ := factor_diagonal d a b mat
  apply CompositeRank.diagonal_factor nonzero c _ C D
  · intro i j
    simpa only [Matrix.mul_apply,Matrix.diagonal_apply] using congrFun (congrFun hCD i) j
  · intro i
    have hle : blocks i.1 - 2 ≤ h-1 := by have := i.2.2; omega
    change (-1:ℤ) ^ _ * _ ∣ _
    apply (IsUnit.mul_left_dvd (isUnit_neg_one.pow _)).mpr
    exact_mod_cast Nat.factorial_dvd_factorial hle
end
end Sep3207

namespace HierarchyLower
open Finset SparseRouting CutCounting HierarchyCut

open Classical in
noncomputable def asTable {r : ℕ} (R : Setoid (Fin r)) : Table r :=
  ⟨Sep3207.graph R,by simpa only [Sep3207.mem_graph] using R.iseqv⟩

open Classical in
theorem full_factor {n r d w m : ℕ} (hr : 0 < r) (s t : Fin n) (st : s ≠ t) (zero one : Fin r) (ne : zero ≠ one)
    (room : 4096*r+3 ≤ n) (root : Fin d) (leaf : Fin d → Option (Arc (Fin n))) (left right : Fin d → Fin d)
    (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
    (parents : ∀ a, (univ.filter (fun p => Child leaf left right a p)).card = if a = root then 0 else 1)
    (unique : ∀ e, ∃! a, leaf a = some e)
    (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop)
    (fits : ∀ x, sparse r x → (univ.filter (fun lab : Fin d → Fin w => accept (lab root) ∧
        ∀ a, localOk leaf left right read join x lab a)).card % m = if target s t x then 1 else 0) :
    ∃ A : Setoid (Fin r) → Fin w → ZMod m, ∃ B : Fin w → Setoid (Fin r) → ZMod m,
      ∀ R T, ∑ j, A R j * B j T = if ¬(R ⊔ T).r zero one then 1 else 0 := by
  classical
  obtain ⟨W,size,physical⟩ := SparseRouting.physical r hr s t st zero one ne (by simpa using room)
  have enough : 3 ≤ W.card := by
    rw [size]
    have pos : 1 ≤ 2048*r-1 := by omega
    calc
      _ ≤ 2*(2048*r)*1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ pos
  obtain ⟨cut,l,h⟩ := balanced leaf left right root indices parents (fun e => (unique e).exists) W enough
  let U := leafSet leaf left right cut
  obtain ⟨model⟩ := physical U l h
  obtain ⟨A,B,factor⟩ := tree_factor leaf left right root cut parents unique model.left model.right read join accept
  refine ⟨fun R j => A (asTable R) j,fun j Q => B j (asTable Q),?_⟩
  intro R T
  let run := splice U (model.left (asTable R)) (model.right (asTable T))
  have result := fits run (model.promised (asTable R) (asTable T))
  have eq := factor (asTable R) (asTable T)
  let count := (univ.filter (fun lab : Fin d → Fin w => accept (lab root) ∧ ∀ a, localOk leaf left right read join run lab a)).card
  have counts_eq : count = ∑ j, A (asTable R) j * B j (asTable T) := by
    rw [← eq]
    apply congrArg Finset.card
    ext lab
    simp only [mem_filter,mem_univ,true_and]
    have same : run = (fun e => if e ∈ leafSet leaf left right cut then model.left (asTable R) e else model.right (asTable T) e) := by
      funext e
      by_cases he : e ∈ leafSet leaf left right cut <;> simp [run,SparseRouting.splice,U,he]
    rw [same]
  have yes : target s t run ↔ ¬ (R ⊔ T).r zero one := by
    rw [Setoid.sup_eq_eqvGen]
    change target s t run ↔ ¬Relation.EqvGen (fun a b => R.r a b ∨ T.r a b) zero one
    simpa [run,asTable] using model.correct (asTable R) (asTable T)
  have casted := congrArg (fun u : ℕ => (u : ZMod m)) result
  change ((count % m : ℕ) : ZMod m) = _ at casted
  rw [ZMod.natCast_mod,counts_eq] at casted
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,yes] using casted

end HierarchyLower

namespace Upper3207
open Finset Function
open scoped Classical
noncomputable section
variable {E : Type} {d w : ℕ} (root : Fin d)
 (leaf : Fin d → Option E) (left right : Fin d → Fin d)
abbrev Run (read : Fin d → Bool → Fin w → Prop)
    (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop)
    (x : E → Bool) (lab : Fin d → Fin w) :=
  accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
    (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))

def runCount (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop)
    (accept : Fin w → Prop) (x : E → Bool) : ℕ :=
  (@Finset.filter _ (Run root leaf left right read join accept x) (fun _ => Classical.propDecidable _) univ).card

variable (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
variable (parents : ∀ a, (univ.filter (fun p => leaf p = none ∧ (left p = a ∨ right p = a))).card =
    if a = root then 0 else 1)

include parents in
theorem root_is_not_child {p : Fin d} (hp : leaf p = none) :
    left p ≠ root ∧ right p ≠ root := by
  classical
  have empty := parents root
  simp only [ite_true,card_eq_zero] at empty
  constructor <;> intro eq
  · have mem : p ∈ univ.filter (fun a => leaf a = none ∧ (left a = root ∨ right a = root)) :=
      mem_filter.mpr ⟨mem_univ _,hp,Or.inl eq⟩
    simp [empty] at mem
  · have mem : p ∈ univ.filter (fun a => leaf a = none ∧ (left a = root ∨ right a = root)) :=
      mem_filter.mpr ⟨mem_univ _,hp,Or.inr eq⟩
    simp [empty] at mem

include indices parents

theorem every_node {P : Fin d → Prop} (start : P root)
    (down : ∀ a, leaf a = none → P a → P (left a) ∧ P (right a)) (a : Fin d) : P a := by
  classical
  refine (measure (fun i : Fin d => d-i.val)).wf.induction (C := P) a ?_
  intro i ih
  by_cases hr : i=root
  · simpa [hr] using start
  have nonzero := parents i
  simp only [hr,ite_false] at nonzero
  obtain ⟨p,mp⟩ := card_pos.mp (show 0 < _ by omega : 0 < (univ.filter (fun p => leaf p=none ∧ (left p=i ∨ right p=i))).card)
  obtain ⟨hp,eq | eq⟩ := (mem_filter.mp mp).2
  · have lt : i < p := eq ▸ (indices p hp).1
    have earlier : d-p.val < d-i.val := by have := p.isLt; omega
    exact eq ▸ (down p hp (ih p earlier)).1
  · have lt : i < p := eq ▸ (indices p hp).2.1
    have earlier : d-p.val < d-i.val := by have := p.isLt; omega
    exact eq ▸ (down p hp (ih p earlier)).2

theorem root_branch (covers : ∀ e : E, ∃ a, leaf a = some e) [Nontrivial E] : leaf root = none := by
  classical
  by_contra h
  have same := every_node root leaf left right indices parents (P := fun i => i=root) rfl
    (fun i hi eq => (h (eq ▸ hi)).elim)
  obtain ⟨e,f,ne⟩ := exists_pair_ne E
  obtain ⟨u,hu⟩ := covers e
  obtain ⟨v,hv⟩ := covers f
  exact ne (Option.some.inj ((same u ▸ hu).symm.trans (same v ▸ hv)))

theorem weighted_protocol [Fintype E] [Nontrivial E] (covers : ∀ e : E, ∃ a, leaf a = some e)
    {P : Type} [Fintype P] (enc : P ↪ Fin w) (mass : P → ℕ) (small : ∀ p, mass p ≤ w)
    (test : E → Bool → P → Prop) :
    ∃ (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop), ∀ x : E → Bool,
      runCount root leaf left right read join accept x =
        ∑ p : P, if ∀ e, test e (x e) p then mass p else 0 := by
  classical
  let read (a : Fin d) (b : Bool) (v : Fin w) := ∀ e, leaf a = some e →
    ∃ p, enc p = v ∧ test e b p
  let join (a : Fin d) (l r v : Fin w) := if a=root then
      ∃ p, l=enc p ∧ r=enc p ∧ v.val < mass p else l=v ∧ r=v
  let accept (_ : Fin w) := True
  refine ⟨read,join,accept,?_⟩
  intro x
  let good (p : P) := ∀ e, test e (x e) p
  let D := Σ p : P, Fin (if good p then mass p else 0)
  let fill (i : D) (a : Fin d) : Fin w := if a = root then
    ⟨i.2.val,by have hi := i.2.isLt; by_cases h : good i.1 <;> simp [h] at hi
                exact hi.trans_le (small _)⟩ else enc i.1
  have rootB := root_branch root leaf left right indices parents covers
  have avoids := fun (a : Fin d) (ha : leaf a=none) => root_is_not_child root leaf left right parents ha
  have hg (i : D) : good i.1 := by
    by_contra h
    have hi := i.2.isLt
    simp [h] at hi
  have runs (i : D) : Run root leaf left right read join accept x (fill i) := by
    refine ⟨True.intro,fun a => ⟨?_,?_⟩⟩
    · intro e he f hf
      have nr : a ≠ root := by rintro rfl; rw [rootB] at he; contradiction
      obtain rfl := Option.some.inj (he.symm.trans hf)
      exact ⟨i.1,by simp [fill,nr],hg i _⟩
    · intro ha
      obtain ⟨al,ar⟩ := avoids a ha
      by_cases hr : a = root
      · subst a
        simp only [join,fill,al,ar,ite_false,ite_true]
        exact ⟨i.1,rfl,rfl,by simpa [hg i] using i.2.isLt⟩
      · simp [join,hr,fill,al,ar]
  let into (i : D) : {lab // Run root leaf left right read join accept x lab} := ⟨fill i,runs i⟩
  have bij : Bijective into := by
    constructor
    · rintro ⟨p,j⟩ ⟨q,k⟩ eq
      have node := congrFun (congrArg Subtype.val eq) (left root)
      have eqp : p=q := enc.injective (by simpa [into,fill,(avoids root rootB).1] using node)
      subst q
      have top := congrFun (congrArg Subtype.val eq) root
      have eqj : j=k := Fin.ext (by simpa [into,fill] using congrArg Fin.val top)
      subst k; rfl
    · rintro ⟨lab,hl⟩
      have hrs := (hl.2 root).2 rootB
      obtain ⟨p,lp,rp,jp⟩ := (show ∃ p, lab (left root)=enc p ∧ lab (right root)=enc p ∧
        (lab root).val < mass p by simpa [join] using hrs)
      have uniform : ∀ a, a≠root → lab a=enc p := by
        intro a
        apply every_node root leaf left right indices parents (P := fun i => i≠root → lab i=enc p) _ _ a
        · simp
        · intro a ha ih
          by_cases hr : a = root
          · subst a; exact ⟨fun _ => lp,fun _ => rp⟩
          · have hj : lab (left a)=lab a ∧ lab (right a)=lab a := by
              simpa [join,hr] using (hl.2 a).2 ha
            exact ⟨fun _ => hj.1.trans (ih hr),fun _ => hj.2.trans (ih hr)⟩
      have gp : good p := by
        intro e
        obtain ⟨a,ha⟩ := covers e
        have nr : a ≠ root := by rintro rfl; rw [rootB] at ha; contradiction
        obtain ⟨q,eq,hq⟩ := (hl.2 a).1 e ha e ha
        exact enc.injective (eq.trans (uniform a nr)) ▸ hq
      refine ⟨⟨p,⟨(lab root).val,by simpa [gp] using jp⟩⟩,Subtype.ext ?_⟩
      funext a
      by_cases hr : a=root
      · subst a; simp [into,fill]
      · simpa [into,fill,hr] using (uniform a hr).symm
  unfold runCount
  rw [← Fintype.card_subtype,← Fintype.card_congr (Equiv.ofBijective into bij)]
  simp [D,good,Fintype.card_sigma]

end
end Upper3207

namespace Upper3207
open Finset Function
open scoped Classical
noncomputable section
variable {n q : ℕ}
abbrev Bounded (n q : ℕ) := {p : Setoid (Fin n) // Sep3207.blocks p ≤ q}
def labelClass (p : Bounded n q) : Quotient p.1 ↪ Fin q := by
  classical
  letI := Fintype.ofFinite (Quotient p.1)
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa [Sep3207.blocks,Nat.card_eq_fintype_card] using p.2))
def codeWord : Bounded n q ↪ (Fin n → Fin q) where
  toFun p i := labelClass p (Quotient.mk _ i)
  inj' := by
    intro p r eq
    apply Subtype.ext; apply Setoid.ext; intro i j
    have hi := congrFun eq i
    have hj := congrFun eq j
    change labelClass p (Quotient.mk p.1 i) = labelClass r (Quotient.mk r.1 i) at hi
    change labelClass p (Quotient.mk p.1 j) = labelClass r (Quotient.mk r.1 j) at hj
    rw [←Quotient.eq,←Quotient.eq,←(labelClass p).injective.eq_iff,←(labelClass r).injective.eq_iff,hi,hj]
def encode : Bounded n q ↪ Fin (2*q^n) := by
  classical
  exact codeWord.trans ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp; omega)))
theorem cap_all (p : Setoid (Fin n)) : Sep3207.blocks p ≤ n := by
  simpa [Sep3207.blocks] using (Nat.card_le_card_of_surjective (Quotient.mk p) Quotient.mk_surjective)
def encodeAll : Setoid (Fin n) ↪ Fin (2*n^n) :=
  (⟨fun p => ⟨p,cap_all p⟩,fun _ _ eq => congrArg Subtype.val eq⟩ : Setoid (Fin n) ↪ Bounded n n).trans encode
end
end Upper3207

namespace Upper3207
open Finset Function
open scoped Classical
noncomputable section
abbrev Edge (n : ℕ) := SparseRouting.Arc (Fin n)
variable {n : ℕ}
abbrev arc (x : Edge n → Bool) (a b : Fin n) := SparseRouting.active x a b
def edgePart (e : Edge n) (b : Bool) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (fun i j => e.val=(i,j) ∧ b=false)
abbrev components (x : Edge n → Bool) := Relation.EqvGen.setoid (arc x)
theorem components_le (x : Edge n → Bool) (p : Setoid (Fin n)) :
    components x ≤ p ↔ ∀ e, x e=false → p.r e.1.1 e.1.2 := by
  constructor
  · intro h e he
    exact h (Relation.EqvGen.rel _ _ ⟨e,rfl,he⟩)
  · intro h
    apply Setoid.eqvGen_le
    rintro i j ⟨e,he,hx⟩
    simpa [he] using h e hx

theorem all_edgePart (x : Edge n → Bool) : univ.sup (fun e => edgePart e (x e))=components x := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr; intro e _
    apply Setoid.eqvGen_le
    rintro a b ⟨he,hx⟩
    exact Relation.EqvGen.rel _ _ ⟨e,he,hx⟩
  · apply (components_le ..).mpr; intro e he
    have h := le_sup (f := fun e => edgePart e (x e)) (mem_univ e)
    apply h
    exact Relation.EqvGen.rel _ _ ⟨rfl,he⟩
end
end Upper3207

namespace Upper3207
open Finset Function
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {d w : ℕ} (root : Fin d)
 (leaf : Fin d → Option E) (left right : Fin d → Fin d)
theorem deterministic_protocol
    (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
    (parents : ∀ a, (univ.filter (fun p => HierarchyCut.Child leaf left right a p)).card =
      if a=root then 0 else 1)
    (covers : ∀ e : E, ∃ a, leaf a=some e)
    {P : Type} [SemilatticeSup P] [OrderBot P] (enc : P ↪ Fin w)
    (part : E → Bool → P) (test : P → Prop) :
    ∃ (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop)
      (accept : Fin w → Prop), ∀ x : E → Bool,
      runCount root leaf left right read join accept x =
        if test (univ.sup fun e => part e (x e)) then 1 else 0 := by
  classical
  let read (a : Fin d) (b : Bool) (v : Fin w) := ∀ e, leaf a=some e → v=enc (part e b)
  let join (_ : Fin d) (l r v : Fin w) := ∃ p q, l=enc p ∧ r=enc q ∧ v=enc (p ⊔ q)
  let accept (v : Fin w) := ∃ p, v=enc p ∧ test p
  refine ⟨read,join,accept,?_⟩
  intro x
  let val (a : Fin d) := (HierarchyCut.leafSet leaf left right a).sup (fun e => part e (x e))
  have vLeaf {a : Fin d} {e : E} (he : leaf a = some e) : val a = part e (x e) := by
    simp [val,HierarchyCut.leafSet_single leaf left right he]
  have vBranch {a : Fin d} (ha : leaf a = none) : val a = val (left a) ⊔ val (right a) := by
    simp [val,HierarchyCut.leafSet_branch leaf left right ha,Finset.sup_union]
  have vRoot : val root = univ.sup (fun e => part e (x e)) := by
    have full : HierarchyCut.leafSet leaf left right root = univ := by
      apply eq_univ_of_forall; intro e
      obtain ⟨a,ha⟩ := covers e
      exact (HierarchyCut.mem_leafSet leaf left right root e).mpr
        ⟨a,ha,HierarchyCut.below_root leaf left right root indices parents a⟩
    simp [val,full]
  let fill (a : Fin d) := enc (val a)
  have characterization (lab : Fin d → Fin w) :
      Run root leaf left right read join accept x lab ↔ lab=fill ∧ test (val root) := by
    constructor
    · intro run
      have allEq (a : Fin d) : lab a=fill a := by
        refine (measure (fun i : Fin d => i.val)).wf.induction (C := fun i => lab i=fill i) a ?_
        intro i ih
        cases h : leaf i with
        | some e => simpa [fill,vLeaf h] using (run.2 i).1 e h e h
        | none =>
          obtain ⟨p,q,lp,rq,v⟩ := (run.2 i).2 h
          have pl := enc.injective (lp.symm.trans (ih _ (indices i h).1))
          have qr := enc.injective (rq.symm.trans (ih _ (indices i h).2.1))
          simpa [fill,pl,qr,vBranch h] using v
      obtain ⟨p,hp,ok⟩ := run.1
      exact ⟨funext allEq,enc.injective (hp.symm.trans (allEq root)) ▸ ok⟩
    · rintro ⟨rfl,ok⟩
      refine ⟨⟨_,rfl,ok⟩,fun a => ⟨?_,?_⟩⟩
      · intro e he f hf
        obtain rfl := Option.some.inj (he.symm.trans hf)
        simp [fill,vLeaf he]
      · intro ha
        exact ⟨_,_,rfl,rfl,congrArg enc (vBranch ha)⟩
  unfold runCount
  split_ifs with good
  · apply card_eq_one.mpr
    refine ⟨fill,?_⟩
    ext a; simp only [mem_filter,mem_univ,true_and,mem_singleton,characterization,vRoot,good,and_true]
  · apply card_eq_zero.mpr
    ext a; simp only [mem_filter,mem_univ,notMem_empty,characterization,vRoot,good,and_false]
end
end Upper3207

namespace Upper3207
open Finset Function
open scoped Classical
noncomputable section
theorem modular_mass {n m h : ℕ} (hm : 2 ≤ m) (div : m ∣ h.factorial)
    (R : Setoid (Fin n)) (s t : Fin n) :
    letI : Fintype (Setoid (Fin n)) := Sep3207.partType
    (∑ p : Bounded n (h+1), if R ≤ p.1 ∧ ¬p.1.r s t then
      ((Sep3207.weight (Sep3207.blocks p.1) : ℤ) : ZMod m).val else 0) % m =
      (if R.r s t then 0 else 1) := by
  classical
  let : Fintype (Setoid (Fin n)) := Sep3207.partType
  let : NeZero m := ⟨by omega⟩
  let term (u : Setoid (Fin n)) := if R ≤ u ∧ ¬u.r s t then Sep3207.weight (Sep3207.blocks u) else 0
  have signed : (if R.r s t then (0 : ℤ) else 1) = ∑ u, term u := by
    have hr := Sep3207.separation_sum R R s t
    rw [sup_idem] at hr
    simpa [term,and_assoc] using hr
  have vanishes (u : Setoid (Fin n)) (hu : ¬ Sep3207.blocks u ≤ h+1) :
      (term u : ZMod m)=0 := by
    have hd := div.trans (Nat.factorial_dvd_factorial (show h ≤ Sep3207.blocks u - 2 by omega))
    have fact : ((Sep3207.blocks u - 2).factorial : ZMod m)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simp [term,Sep3207.weight,apply_ite,Int.cast_mul,fact]
  have cut : ∑ u : Bounded n (h+1), (term u.1 : ZMod m) = ∑ u, (term u : ZMod m) := by
    calc
      _ = ∑ u ∈ univ.filter (fun u => Sep3207.blocks u ≤ h+1), (term u : ZMod m) := by
        symm; apply sum_subtype; simp
      _ = _ := sum_subset (filter_subset ..) (by intro u hu off; exact vanishes u (by simpa using off))
  have eq : ((∑ p : Bounded n (h+1), if R ≤ p.1 ∧ ¬p.1.r s t then
      ((Sep3207.weight (Sep3207.blocks p.1) : ℤ) : ZMod m).val else 0 : ℕ) : ZMod m) =
      (if R.r s t then 0 else 1) := by
    calc
      _ = ∑ u : Bounded n (h+1), (term u.1 : ZMod m) := by
        rw [Nat.cast_sum]; apply sum_congr rfl; intro u _
        by_cases h : R ≤ u.1 ∧ ¬u.1.r s t <;> simp [term,h]
      _ = _ := cut
      _ = ((∑ u, term u : ℤ) : ZMod m) := (Int.cast_sum ..).symm
      _ = _ := by rw [←signed]; split_ifs <;> simp
  have result := congrArg ZMod.val eq
  rw [ZMod.val_natCast] at result
  split_ifs at result ⊢ <;> simp_all [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < m by omega)]
end
end Upper3207

namespace Upper3207
open Finset Function
open scoped Classical
noncomputable section
variable {n m h d : ℕ}

abbrev Target (s t : Fin n) (x : Edge n → Bool) := SparseRouting.target s t x

theorem target_components (s t : Fin n) (x : Edge n → Bool) :
    Target s t x ↔ ¬(components x).r s t := by
  change Target s t x ↔ ¬Relation.EqvGen (arc x) s t
  rw [←TrianglePorts.target_iff (arc x) s t]
  constructor
  · rintro ⟨f,a,b,ok⟩; refine ⟨f,a,b,?_⟩
    rintro i j ⟨e,he,hx⟩
    simpa [he] using ok e hx
  · rintro ⟨f,a,b,ok⟩; exact ⟨f,a,b,fun e he => ok _ _ ⟨e,rfl,he⟩⟩

theorem protocol_upper (hm : 2 ≤ m) (div : m ∣ h.factorial) (s t : Fin n) (st : s≠t)
    (root : Fin d) (leaf : Fin d → Option (Edge n)) (left right : Fin d → Fin d)
    (indices : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
    (parents : ∀ a, (univ.filter (fun p => leaf p=none ∧ (left p=a ∨ right p=a))).card =
      if a=root then 0 else 1)
    (covers : ∀ e : Edge n, ∃ a, leaf a=some e) :
    let w := 2*(min n (h+1))^n
    ∃ (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop)
      (accept : Fin w → Prop), ∀ x : Edge n → Bool,
      runCount root leaf left right read join accept x % m =
        if Target s t x then 1 else 0 := by
  classical
  let : Fintype (Setoid (Fin n)) := Sep3207.partType
  dsimp only
  by_cases big : n ≤ h+1
  · rw [min_eq_left big]
    obtain ⟨read,join,accept,run⟩ := deterministic_protocol root leaf left right indices parents covers
      encodeAll edgePart (fun p : Setoid (Fin n) => ¬p.r s t)
    refine ⟨read,join,accept,fun x => ?_⟩
    rw [run,all_edgePart]
    simp only [target_components]
    split_ifs <;> simp_all [Nat.mod_eq_of_lt (show 1 < m by omega)]
  · rw [min_eq_right (by omega : h+1 ≤ n)]
    let : Nontrivial (Edge n) := ⟨⟨⟨(s,t),st⟩,⟨(t,s),st.symm⟩,fun eq =>
      st (congrArg (fun a : Edge n => a.1.1) eq)⟩⟩
    let : NeZero m := ⟨by omega⟩
    let mass (p : Bounded n (h+1)) := if ¬p.1.r s t then
      ((Sep3207.weight (Sep3207.blocks p.1) : ℤ) : ZMod m).val else 0
    have small (p : Bounded n (h+1)) : mass p ≤ 2*(h+1)^n := by
      have hmle : m ≤ h.factorial := Nat.le_of_dvd (Nat.factorial_pos _) div
      have hh := Nat.factorial_le_pow h
      have hb : h^h ≤ (h+1)^h := Nat.pow_le_pow_left (by omega) _
      have he : (h+1)^h ≤ (h+1)^n := Nat.pow_le_pow_right (by omega) (by omega)
      have hv := (((Sep3207.weight (Sep3207.blocks p.1) : ℤ) : ZMod m)).val_lt
      unfold mass; split_ifs <;> omega
    obtain ⟨read,join,accept,run⟩ := weighted_protocol root leaf left right indices parents covers
      encode mass small (fun e b p => b=false → p.1.r e.1.1 e.1.2)
    refine ⟨read,join,accept,fun x => ?_⟩
    rw [run]
    simp only [target_components]
    trans (if (components x).r s t then 0 else 1)
    · refine Eq.trans ?_ (modular_mass hm div (components x) s t)
      apply congrArg (fun v : ℕ => v % m)
      apply sum_congr rfl
      intro p _
      simp only [components_le]
      unfold mass
      split_ifs <;> tauto
    · split_ifs <;> tauto
end
end Upper3207

end PEqualNP.Outside.L_lib_3207_aux

open PEqualNP.Outside.L_lib_3207_aux in
theorem PEqualNP.Outside.L_lib_3207 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k n : Nat), 4096*(k+2)+3 ≤ n →
  let r := k+2
  let I := Fin r
  let zero : I := 0
  let one : I := 1
  let V := Fin n
  let E := {e : V × V // e.1 ≠ e.2}
  let parts := (Finset.univ : Finset (Finset (I × I))).filter
    (fun R => Equivalence (fun i j : I => (i,j) ∈ R))
  let arcOf := fun (x : E → Bool) (a b : V) => ∃ e : E, e.val = (a,b) ∧ x e = false
  let sparse := fun (x : E → Bool) =>
    ((Finset.univ : Finset E).filter (fun e => x e = false)).card ≤ 680*r ∧
    ∀ a : V, ((Finset.univ : Finset V).filter (arcOf x a)).card ≤ 6 ∧
      ((Finset.univ : Finset V).filter (fun b => arcOf x b a)).card ≤ 6
  let blocks := fun (R : Finset (I × I)) =>
    ((Finset.univ : Finset I).image (fun i => (Finset.univ : Finset I).filter
      (fun j => (i,j) ∈ R))).card
  ∀ (m h : Nat), 2 ≤ m → m ∣ h.factorial → (∀ j < h, ¬ m ∣ j.factorial) →
  ∀ s t : V, s ≠ t →
    let link := fun (f : Option V → Equiv.Perm (ZMod 3)) (i j : Option V) (a : ZMod 3) =>
      ∀ b : ZMod 3, b ≠ 0 → f i a ≠ f j b
    let target := fun (x : E → Bool) => ∃ f : Option V → Equiv.Perm (ZMod 3),
      link f none (some s) 0 ∧ link f none (some t) 1 ∧
      ∀ e : E, x e = false → link f (some e.val.1) (some e.val.2) 0
    ∀ (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (left right : Fin d → Fin d),
      (∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a) →
      (∀ a, ((Finset.univ : Finset (Fin d)).filter (fun b =>
        leaf b = none ∧ (left b = a ∨ right b = a))).card = (if a = root then 0 else 1)) →
      (∀ e : E, ∃! a, leaf a = some e) →
      let counts := fun (w : Nat) (read : Fin d → Bool → Fin w → Prop)
        (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop) (x : E → Bool) =>
        ((Finset.univ : Finset (Fin d → Fin w)).filter (fun lab =>
          accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a)))).card
      let fits := fun (w : Nat) (promised : Bool) =>
        ∃ (read : Fin d → Bool → Fin w → Prop)
          (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop),
          ∀ x, (promised = true → sparse x) →
            (counts w read join accept x) % m = (if target x then 1 else 0)
      (∀ w : Nat, fits w true →
        (parts.filter (fun R => (zero,one) ∉ R ∧ blocks R ≤ h+1)).card ≤ w) ∧
        fits (2*(min n (h+1))^n) false) := by
  classical
  intro k n room r I zero one V E parts arcOf sparse blocks m h hm div least s t st link target d root leaf left right indices parents unique counts fits
  constructor
  · intro w fit
    obtain ⟨read,join,accept,correct⟩ := fit
    have pos : 0 < h := by
      by_contra! no
      have eq : h = 0 := by omega
      rw [eq,Nat.factorial_zero] at div
      have := Nat.eq_one_of_dvd_one div
      omega
    have nz : ¬ m ∣ (h-1).factorial := least _ (by omega)
    have distinct : zero ≠ one := by
      change (0 : Fin (k+2)) ≠ 1
      exact Fin.zero_ne_one
    obtain ⟨A,B,factor⟩ := HierarchyLower.full_factor (m := m) (r := r) (show 0 < r by dsimp [r]; omega)
      s t st zero one distinct room root leaf left right indices (by
        intro a
        convert! parents a using 2
        ext p
        simp [HierarchyCut.Child]) unique read join accept (by
        intro x hx
        have hs : sparse x := by
          dsimp only [sparse,arcOf]
          unfold SparseRouting.sparse SparseRouting.active at hx
          convert! hx using 8
        have h := correct x (fun _ => hs)
        dsimp only [counts,target,link] at h
        unfold CutCounting.localOk SparseRouting.target TrianglePorts.link
        convert! h using 6)
    have hb := Sep3207.separation_rank zero one nz A B (fun R T => by
      rw [factor]
      by_cases eq : (R ⊔ T).r zero one <;> simp [eq])
    dsimp only [parts,blocks]
    unfold Sep3207.postedRows Sep3207.postedBlocks at hb
    convert! hb using 7
    funext a
    ext b
    simp
  · obtain ⟨read,join,accept,checked⟩ := Upper3207.protocol_upper hm div s t st root leaf left right
      indices (by
        intro a
        convert! parents a using 2
        ext p
        simp) (fun e => (unique e).exists)
    refine ⟨read,join,accept,fun x _ => ?_⟩
    dsimp only [counts,target,link]
    unfold Upper3207.runCount Upper3207.Run Upper3207.Target SparseRouting.target TrianglePorts.link at checked
    convert! checked x using 6
