import PEqualNP.CircuitLowerBounds.RegularParity.Padding
import PEqualNP.CircuitLowerBounds.RegularParity.Cycle
import PEqualNP.CircuitLowerBounds.RegularParity.Thresholds

namespace PEqualNP.CircuitLowerBounds.RegularParity.Embedding
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Reduction EdgeBalance97 PEqualNP.CircuitLowerBounds.RegularParity.Sensitivity
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical

theorem symOverlay {V : Type} (R B : V → V → Prop)
    (sR : ∀ a b, R a b → R b a) (sB : ∀ a b, B a b → B b a) :
    ∀ u v, overlay R B u v → overlay R B v u := by
  rintro (a|(_|a)) (b|(_|b)) <;> try exact id
  · exact sR _ _
  · exact fun h => ⟨h.1.symm,fun g => h.2 (sB _ _ g)⟩
theorem irrOverlay {V : Type} (R B : V → V → Prop) (irr : ∀ v, ¬R v v) :
    ∀ u, ¬overlay R B u u := by
  rintro (a|(_|a))
  · exact irr _
  · exact id
  · exact fun h => h.1 rfl

noncomputable def builder (m : Nat) (hm : 11≤m) : RegularParity m := by
  classical
  let a := Classical.choose (blocksExist hm)
  let spec := Classical.choose_spec (blocksExist hm)
  let b := Classical.choose spec
  have param : 5*a+6*b=2*m ∧ a+2*b+1<m := Classical.choose_spec spec
  let V := Block a b
  let W := V ⊕ Option V
  have size : Fintype.card V=2*m := by simp [V,Block]; omega
  let e : V ≃ Fin m × Bool := Fintype.equivOfCardEq (by simp [size]; omega)
  let f : Fin (4*m+1) ≃ W := Fintype.equivOfCardEq (by simp [W,size]; omega)
  let R := fun (s : Finset (Fin m)) (i j : V) => links s (e i) (e j)
  let T := fun s (i j : Fin (4*m+1)) => overlay (R s) B (f i) (f j)
  let G := fun s => PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make (T s)
  have sym s (i j : Fin (4*m+1)) : T s i j → T s j i :=
    symOverlay _ _ (fun u v => symLinks s (e u) (e v)) bSym _ _
  have irr s (i : Fin (4*m+1)) : ¬T s i i :=
    irrOverlay _ _ (fun _ h => h.1 rfl) _
  have col4 (i : V) : (∑ j, if B j i then (1:ℤ) else 0)=4 := by
    have eq (j : V) : B j i ↔ B i j := ⟨bSym _ _,bSym _ _⟩
    simp_rw [eq]; exact bDegree i
  have degT s (i : Fin (4*m+1)) : degree (T s) i=(2:ℤ)*m := by
    change degree (fun u v => overlay (R s) B (f u) (f v)) i=_
    rw [degreeRename]
    have cr (u : V) : degree (R s) u=(Fintype.card V:ℤ)-4 := by
      change degree (fun u v => links s (e u) (e v)) u=_
      rw [degreeRename,linkDegree (by omega),size]; push_cast; ring
    calc
      _ = (Fintype.card V : ℤ) := deg 4 bIrr cr bDegree col4 (f i)
      _ = _ := by exact_mod_cast size
  refine ⟨G,?_,?_,?_,?_⟩
  · intro s
    refine mem_powersetCard.mpr ⟨PEqualNP.CircuitLowerBounds.CliqueInnerProduct.legalMake _,?_⟩
    have hh := handshake _ (sym s) (irr s) _ (degT s)
    rw [Fintype.card_fin] at hh
    have hn : 2*(G s).card=(4*m+1)*(2*m) := by exact_mod_cast hh
    rw [Nat.choose_two_right]
    have eq : (4*m+1)*(4*m)=2*((4*m+1)*(2*m)) := by ring
    simp only [Nat.add_sub_cancel]
    omega
  · intro s i
    exact_mod_cast (incidence _ (sym s) (irr s) i).trans (degT s i)
  · rintro ⟨edge,mem⟩
    obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp mem).2
    apply signedCongr (fun s => (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair (sym s) u v ne).symm)
    change signed (fun s => overlay (R s) B (f u) (f v))
    cases f u with
    | inl p =>
      cases f v with
      | inl q => exact litLinks (by omega) (e p) (e q)
      | inr q => exact PEqualNP.CircuitLowerBounds.CliqueInnerProduct.fixedBit _
    | inr p =>
      cases f v with
      | inl q => exact PEqualNP.CircuitLowerBounds.CliqueInnerProduct.fixedBit _
      | inr q => exact PEqualNP.CircuitLowerBounds.CliqueInnerProduct.fixedBit _
  · intro s
    change clan (G s) m ↔ _
    rw [completeMake _ (sym s)]
    change (∃ S : Finset _, S.card=m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (fun u v => overlay (R s) B (f u) (f v)) S) ↔ _
    rw [renameComplete]
    let k := Fintype.card (Color a b)
    have hk : k+1<m := by simp [k,Color]; omega
    have keep := preserves (R:=R s) (B:=B) (m:=m) (by omega) hk bDegree col4
      (fun v => Fintype.equivFin (Color a b) (col v))
      (fun x y ne off eq => bColor x y ne off ((Fintype.equivFin (Color a b)).injective eq))
    rw [keep]
    change (∃ S : Finset _, S.card=m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (fun u v => links s (e u) (e v)) S) ↔ _
    rw [renameComplete,←completeMake _ (symLinks s),selected (by omega),labelsParity (by omega)]

#print axioms builder
end PEqualNP.CircuitLowerBounds.RegularParity.Embedding
