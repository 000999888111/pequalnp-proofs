import PEqualNP.CircuitLowerBounds.CliqueUniversal.Reverse

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open Finset PEqualNP.CircuitLowerBounds EdgeBalance97
open CliqueParity.ParityBlocks CliqueWindow.UniformCliqueLayer
open scoped Classical

theorem fixedBit {I : Type} (p : Prop) : signed (fun _ : Finset I => p) := by
  by_cases h : p
  · exact Or.inl (fun _ => h)
  · exact Or.inr (Or.inl (fun _ => h))

theorem oneBit {I : Type} [DecidableEq I] (i : I) (f : Bool → Prop) :
    signed (fun X : Finset I => f (decide (i∈X))) := by
  by_cases z : f false <;> by_cases o : f true
  · exact Or.inl (fun X => by by_cases h : i∈X <;> simp [h,o,z])
  · exact Or.inr (Or.inr (Or.inr ⟨i,fun X => by by_cases h : i∈X <;> simp [h,o,z]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i,fun X => by by_cases h : i∈X <;> simp [h,o,z]⟩))
  · exact Or.inr (Or.inl (fun X => by by_cases h : i∈X <;> simp [h,o,z]))

variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable def make (R : V → V → Prop) : E V :=
  (edgeSet V).filter (fun e => ∀ a∈e, ∀ b∈e, a≠b → R a b)

theorem pair {R : V → V → Prop} (sym : ∀ a b, R a b → R b a) (a b : V) (ne : a≠b) :
    ({a,b} : Finset V)∈make R ↔ R a b := by
  constructor
  · intro h
    exact (mem_filter.mp h).2 a (by simp) b (by simp) ne
  · intro ok
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩,?_⟩
    intro x hx y hy dif
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | contradiction | exact ok | exact sym _ _ ok

theorem makeSigned {I : Type} (R : Finset I → V → V → Prop) (sym : ∀ X a b, R X a b → R X b a)
    (localRule : ∀ a b, signed (fun X => R X a b)) : signedEdges (fun X => make (R X)) := by
  intro e
  by_cases h : e.card=2
  · obtain ⟨a,b,d,rfl⟩ := card_eq_two.mp h
    exact signedCongr (fun X => (pair (sym X) a b d).symm) (localRule a b)
  · exact Or.inr (Or.inl (fun X he => h ((mem_powersetCard.mp (mem_filter.mp he).1).2)))

theorem select {J D : Type} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]
    (R : J×D → J×D → Prop) (sym : ∀ p q,R p q → R q p) (apart : ∀ p q,R p q → p.1≠q.1) :
    clan (make R) (Fintype.card J) ↔ ∃ s : J → D, ∀ i j, i≠j → R (i,s i) (j,s j) := by
  rw [pairClique]
  constructor
  · rintro ⟨K,sz,cl⟩
    have inj : Set.InjOn Prod.fst (K : Set (J×D)) := by
      intro p hp q hq eq
      by_contra ne
      exact apart p q ((pair sym p q ne).mp (cl p hp q hq ne)) eq
    have full : K.image Prod.fst=univ := eq_univ_of_card _ (by rw [card_image_of_injOn inj,sz])
    have has (i : J) : ∃ d : D, (i,d)∈K := by
      obtain ⟨⟨j,b⟩,mem,eq⟩ := mem_image.mp (show i∈K.image Prod.fst from full ▸ mem_univ _)
      exact ⟨b,eq ▸ mem⟩
    choose s mem using has
    refine ⟨s,fun i j dif => ?_⟩
    have ne : (i,s i)≠(j,s j) := fun h => dif (congrArg Prod.fst h)
    exact (pair sym _ _ ne).mp (cl _ (mem i) _ (mem j) ne)
  · rintro ⟨s,ok⟩
    let f (i : J) := (i,s i)
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    refine ⟨univ.image f,by simp [card_image_of_injective _ inj],?_⟩
    intro p hp q hq dif
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact (pair sym _ _ dif).mpr (ok i j (fun h => dif (congrArg f h)))

#print axioms select
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
