import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61323
abbrev Cell := Fin 5 × Fin 5
abbrev Table := Set Cell
abbrev Gate := Table × Table × Bool
def value (g : Gate) := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set Table) (g : Gate) : Set Table :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = value g}
def preserve (s : Finset Table) (x y : Cell) := ∀ u ∈ s, x∈u → y∈u

theorem sources (gs : List Gate) (A : Set Table) (s : Finset Table)
    (available : ∀ u∈s,u∈gs.foldl step A) :
    ∃ l : Finset Table, l.card ≤ s.card+gs.length ∧ (∀ u∈l,u∈A) ∧
      ∀ x y,preserve l x y → preserve s x y := by
  classical
  induction gs generalizing A s with
  | nil => exact ⟨s,by simp,available,fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨l,size,avail,order⟩ := ih (step A g) s available
    by_cases old : ∀ u∈l,u∈A
    · exact ⟨l,by simp only [List.length_cons]; omega,old,order⟩
    push Not at old
    obtain ⟨t,ht,absent⟩ := old
    obtain here|⟨a,b,eq⟩ := avail t ht
    · exact (absent here).elim
    let rest := l.erase t
    let roots := insert g.1 (insert g.2.1 rest)
    have root (u : Table) (hu : u ∈ rest) : u∈A := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
      obtain h|⟨_,_,e⟩ := avail u mem
      · exact h
      · exact (ne (e.trans eq.symm)).elim
    refine ⟨roots,?_,?_,?_⟩
    · have h := Finset.card_erase_add_one ht
      have h₁ := Finset.card_insert_le g.1 (insert g.2.1 rest)
      have h₂ := Finset.card_insert_le g.2.1 rest
      change roots.card ≤ s.card+(gs.length+1)
      dsimp only [roots,rest] at *
      omega
    · simpa [roots,Finset.forall_mem_insert] using And.intro a (And.intro b root)
    · intro x y pr
      apply order
      intro u hu hx
      by_cases same : u=t
      · have ma := pr g.1 (by simp [roots])
        have mb := pr g.2.1 (by simp [roots])
        rw [same,eq] at hx ⊢
        unfold value at hx ⊢
        split at hx <;> rename_i h
        · rw [ite_eq_left h]; exact ⟨ma hx.1,mb hx.2⟩
        · rw [ite_eq_right h]; exact hx.elim (fun k => Or.inl (ma k)) (fun k => Or.inr (mb k))
      · exact pr u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hu⟩))) hx

abbrev Side := Set (Fin 5)
def sides : Set Table := {t | (∃ a : Side, t = {p | p.1 ∈ a}) ∨ (∃ a : Side,t={p|p.2∈a})}
def respects (l : List Side) (x y : Fin 5) := ∀ a∈l,x∈a → y∈a

theorem splitSides (l : List Table) (src : ∀ t∈l,t∈sides) :
    ∃ r c : List Side, r.length+c.length=l.length ∧
      ∀ x y : Cell, respects r x.1 y.1 → respects c x.2 y.2 → ∀ t∈l,x∈t → y∈t := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨r,c,size,ord⟩ := ih (fun t ht => src t (List.mem_cons_of_mem _ ht))
    obtain ⟨a,rfl⟩|⟨a,rfl⟩ := src u List.mem_cons_self
    · refine ⟨a::r,c,by simp; omega,?_⟩
      intro x y hr hc t ht h
      rcases List.mem_cons.mp ht with e|e
      · subst t; exact hr a List.mem_cons_self h
      · exact ord x y (fun b hb => hr b (List.mem_cons_of_mem _ hb)) hc t e h
    · refine ⟨r,a::c,by simp; omega,?_⟩
      intro x y hr hc t ht h
      rcases List.mem_cons.mp ht with e|e
      · subst t; exact hc a List.mem_cons_self h
      · exact ord x y hr (fun b hb => hc b (List.mem_cons_of_mem _ hb)) t e h

abbrev Pat := Bool × Bool × Bool
def inc (p q : Pat) := (!p.1 || q.1) && (!p.2.1 || q.2.1) && (!p.2.2 || q.2.2)

set_option maxRecDepth 10000 in
theorem cube : ∀ a b c d : Pat, ∃ i j : Fin 4, i≠j ∧ inc (![a,b,c,d] i) (![a,b,c,d] j) = true := by decide +kernel

theorem comparable (ts : List Side) (small : ts.length≤3) (pick : Fin 4 → Fin 5) :
    ∃ i j : Fin 4, i≠j ∧ respects ts (pick i) (pick j) := by
  classical
  let b (i : Fin 4) (k : Nat) := decide (pick i ∈ ts.getD k ∅)
  let p (i : Fin 4) : Pat := (b i 0,b i 1,b i 2)
  obtain ⟨i,j,ne,hi⟩ := cube (p 0) (p 1) (p 2) (p 3)
  have eq : ![p 0,p 1,p 2,p 3] = p := by funext i; fin_cases i <;> rfl
  rw [eq] at hi
  simp [inc,p,b] at hi
  refine ⟨i,j,ne,?_⟩
  intro a ha hx
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
  have bound : k<3 := by omega
  interval_cases k
  · rcases hi.1.1 with no|yes
    · exact (no (by simpa [hk] using hx)).elim
    · simpa [hk] using yes
  · rcases hi.1.2 with no|yes
    · exact (no (by simpa [hk] using hx)).elim
    · simpa [hk] using yes
  · rcases hi.2 with no|yes
    · exact (no (by simpa [hk] using hx)).elim
    · simpa [hk] using yes

def target : Table := {p | Nat.testBit 30124225 (5*p.1.val+p.2.val) = true}
def rp : Fin 4 → Fin 5 := ![0,1,2,4]
def cp : Fin 4 → Fin 5 := ![0,1,2,3]

theorem rowSep : ∀ i j : Fin 4, i≠j → ∃ c : Fin 5,
    Nat.testBit 30124225 (5*(rp i).val+c.val)=true ∧
    Nat.testBit 30124225 (5*(rp j).val+c.val)=false := by decide +kernel
theorem colSep : ∀ i j : Fin 4, i≠j → ∃ r : Fin 5,
    Nat.testBit 30124225 (5*r.val+(cp i).val)=true ∧
    Nat.testBit 30124225 (5*r.val+(cp j).val)=false := by decide +kernel

theorem lower (gs : List Gate) (hit : target∈gs.foldl step sides) : 7≤gs.length := by
  classical
  obtain ⟨s,count,src,ord⟩ := sources gs sides {target} (by simpa using hit)
  obtain ⟨r,c,sz,separate⟩ := splitSides s.toList (by simpa using src)
  simp only [Finset.length_toList] at sz
  simp only [Finset.card_singleton] at count
  have growth (x y : Cell) (hr : respects r x.1 y.1) (hc : respects c x.2 y.2) :
      x∈target → y∈target := by
    apply ord x y _ target (by simp)
    intro u hu
    exact separate x y hr hc u (by simpa using hu)
  have rbig : 4≤r.length := by
    by_contra! h
    obtain ⟨i,j,ne,le⟩ := comparable r (by omega) rp
    obtain ⟨k,on,off⟩ := rowSep i j ne
    have z := growth (rp i,k) (rp j,k) le (fun _ _ h => h) on
    exact Bool.noConfusion (z.symm.trans off)
  have cbig : 4≤c.length := by
    by_contra! h
    obtain ⟨i,j,ne,le⟩ := comparable c (by omega) cp
    obtain ⟨k,on,off⟩ := colSep i j ne
    have z := growth (k,cp i) (k,cp j) (fun _ _ h => h) le on
    exact Bool.noConfusion (z.symm.trans off)
  omega
end PEqualNP.Outside.L_meta_61323

theorem PEqualNP.Outside.L_meta_61323 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30124225 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,budget,hit⟩
  have lo := PEqualNP.Outside.L_meta_61323.lower gs hit
  omega
