import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_415_aux

open PEqualNP.MetaComplexity

def W (gs : List BinaryGate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) x

theorem W_concat (gs : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op ((W gs x).getD g.left false) ((W gs x).getD g.right false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List BinaryGate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List BinaryGate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op ((W (A ++ B) x).getD g.left false) ((W (A ++ B) x).getD g.right false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op ((W A x).getD g.left false) ((W A x).getD g.right false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

abbrev Fn (n : Nat) := (Fin n → Bool) → Bool

def val {n : Nat} (A : List BinaryGate) (j : Nat) : Fn n :=
  fun x => (W A (List.ofFn x)).getD j false

theorem val_input {n : Nat} (A : List BinaryGate) (i : Fin n) (x : Fin n → Bool) :
    val A i.val x = x i := by
  rw [val, W_input _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem val_old {n : Nat} (A B : List BinaryGate) (j : Nat) (h : j < n + A.length)
    (x : Fin n → Bool) : val (A ++ B) j x = val A j x :=
  W_getD_prefix _ _ _ _ (by simpa using h)

theorem val_new {n : Nat} (A : List BinaryGate) (g : BinaryGate) (x : Fin n → Bool) :
    val (A ++ [g]) (n+A.length) x = g.op (val A g.left x) (val A g.right x) := by
  simpa only [val, List.length_ofFn] using W_last A g (List.ofFn x)

theorem val_missing {n : Nat} (A : List BinaryGate) (j : Nat) (h : n + A.length ≤ j)
    (x : Fin n → Bool) : val A j x = false := by
  rw [val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [W_length] using h)]
  rfl

def reads (i : Nat) (g : BinaryGate) : Bool := decide (g.left = i ∨ g.right = i)

def firstGates (g : Nat → BinaryGate) (m : Nat) := (List.range m).map g

theorem prefix_succ (g : Nat → BinaryGate) (m : Nat) :
    firstGates g (m+1) = firstGates g m ++ [g m] := by simp [firstGates, List.range_succ]

theorem prefix_len (g : Nat → BinaryGate) (m : Nat) : (firstGates g m).length = m := by simp [firstGates]

def dummy : BinaryGate := ⟨fun _ _ => false, 0, 0⟩

def gateAt (Q : List BinaryGate) (k : Nat) := Q.getD k dummy

theorem gateAt_eq (Q : List BinaryGate) (k : Fin Q.length) : gateAt Q k.val = Q.get k := by
  simp [gateAt, List.getD_eq_getElem?_getD, k.isLt]

theorem prefix_full (Q : List BinaryGate) : firstGates (gateAt Q) Q.length = Q := by
  apply List.ext_getElem (by simp [firstGates])
  intro k hk hq
  simp [firstGates, gateAt, List.getD_eq_getElem?_getD, hq]

theorem compareSeq {n : Nat} (a b : Nat → BinaryGate) (x y : Fin n → Bool)
    (S : Nat → Prop) (m : Nat) (hx : ∀ i : Fin n, ¬S i.val → x i = y i)
    (hs : ∀ k < m, ¬S (n+k) →
      (∀ i, ¬S i → val (firstGates a k) i x = val (firstGates b k) i y) →
      (a k).op (val (firstGates a k) (a k).left x) (val (firstGates a k) (a k).right x) =
      (b k).op (val (firstGates b k) (b k).left y) (val (firstGates b k) (b k).right y)) :
    ∀ i, ¬S i → val (firstGates a m) i x = val (firstGates b m) i y := by
  induction m with
  | zero =>
    intro i hi
    by_cases h : i < n
    · exact (val_input _ ⟨i,h⟩ x).trans ((hx ⟨i,h⟩ hi).trans (val_input _ ⟨i,h⟩ y).symm)
    · rw [val_missing, val_missing] <;> simp [prefix_len] <;> omega
  | succ m ih =>
    have hh := ih (fun k hk => hs k (by omega))
    intro i hi
    rw [prefix_succ,prefix_succ]
    rcases lt_trichotomy i (n+m) with h | rfl | h
    · rw [val_old _ _ _ (by simpa [prefix_len] using h), val_old _ _ _ (by simpa [prefix_len] using h)]
      exact hh i hi
    · have ha := val_new (firstGates a m) (a m) x
      have hb := val_new (firstGates b m) (b m) y
      rw [prefix_len] at ha hb
      rw [ha,hb]
      exact hs m (by omega) hi hh
    · rw [val_missing,val_missing] <;> simp [prefix_len] <;> omega

def edge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) : Bool :=
  decide (∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)

theorem edge_single {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    edge G (fun j => decide (j = i)) = false := by
  simp [edge]

theorem countReaders {α : Type} (Q : List α) (p : α → Bool) :
    (Q.filter p).length = (Finset.univ.filter (fun k : Fin Q.length => p (Q.get k) = true)).card := by
  have eq (L : List α) : (L.filter p).length = (L.map (fun a => if p a then 1 else 0)).sum := by
    induction L with
    | nil => rfl
    | cons a l ih => cases h : p a <;> simp [h,ih]; omega
  rw [eq,Finset.card_filter]
  conv_lhs => rw [← List.ofFn_get Q,List.map_ofFn,List.sum_ofFn]
  rfl

def near {n : Nat} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0)

def cycleG (n : Nat) (hn : 5 ≤ n) : SimpleGraph (Fin n) where
  Adj a b := near a b ∨ near b a
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun a => by simp [near]; omega⟩

abbrev cycleDec (n : Nat) (hn : 5 ≤ n) : DecidableRel (cycleG n hn).Adj :=
  fun a b => inferInstanceAs (Decidable
    ((a.val+1=b.val ∨ a.val+1=n ∧ b.val=0) ∨ (b.val+1=a.val ∨ b.val+1=n ∧ a.val=0)))

theorem near_iff {n : Nat} (a b : Fin n) : near a b ↔ (a.val+1) % n = b.val := by
  by_cases h : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    unfold near
    omega
  · have he : a.val + 1 = n := by omega
    simp [near,he,show n ≠ b.val by omega,eq_comm]

theorem cycle_eq {n : Nat} (hn : 5 ≤ n) (x : Fin n → Bool) :
    @edge n (cycleG n hn) (cycleDec n hn) x = decide (∃ i j : Fin n,
      (i.val+1) % n = j.val ∧ x i = true ∧ x j = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,decide_eq_true_eq]
  change (∃ i j, (near i j ∨ near j i) ∧ _) ↔ _
  simp only [near_iff]
  grind

theorem privateNbr {n : Nat} (hn : 5 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    ∃ v, (cycleG n hn).Adj a v ∧ v ≠ b ∧ ¬(cycleG n hn).Adj b v := by
  let l : Fin n := ⟨if a.val = 0 then n-1 else a.val-1,by split <;> omega⟩
  let r : Fin n := ⟨if a.val+1 = n then 0 else a.val+1,by split <;> omega⟩
  have hn' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  change ∃ v, (near a v ∨ near v a) ∧ v ≠ b ∧ ¬(near b v ∨ near v b)
  have choose : ((near a l ∨ near l a) ∧ l ≠ b ∧ ¬(near b l ∨ near l b)) ∨
      ((near a r ∨ near r a) ∧ r ≠ b ∧ ¬(near b r ∨ near r b)) := by
    simp only [near,l,r]
    have ha := a.isLt
    have hb := b.isLt
    split <;> split <;> simp only [ne_eq,Fin.ext_iff] <;> grind
  exact choose.elim (fun h => ⟨l,h⟩) (fun h => ⟨r,h⟩)
theorem edge_pair {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) :
    edge G (fun k => decide (k=a ∨ k=b)) = decide (G.Adj a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,hu,h₁ | h₁,h₂ | h₂⟩ <;> subst u <;> subst v
    · exact (G.loopless.irrefl _ hu).elim
    · exact hu
    · exact hu.symm
    · exact (G.loopless.irrefl _ hu).elim
  · intro h
    exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

theorem collision {n : Nat} (C : BinaryCircuit) (i j : Fin n) (t : Fin C.gates.length)
    (hl : (C.gates.get t).left = i.val) (hr : (C.gates.get t).right = j.val)
    (ho : C.output ≠ i.val ∧ C.output ≠ j.val)
    (hu : ∀ k : Fin C.gates.length, k ≠ t →
      ((C.gates.get k).left ≠ i.val ∧ (C.gates.get k).left ≠ j.val) ∧
      ((C.gates.get k).right ≠ i.val ∧ (C.gates.get k).right ≠ j.val))
    (x y : Fin n → Bool) (hx : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (hop : (C.gates.get t).op (x i) (x j) = (C.gates.get t).op (y i) (y j)) :
    val C.gates C.output x = val C.gates C.output y := by
  let a := gateAt C.gates
  have hh := compareSeq a a x y (fun s => s=i.val ∨ s=j.val) C.gates.length
    (fun k hk => hx k (fun e => hk (Or.inl (congrArg Fin.val e))) (fun e => hk (Or.inr (congrArg Fin.val e))))
    (by
      intro k hk _ ih
      let z : Fin C.gates.length := ⟨k,hk⟩
      have eq : a k = C.gates.get z := gateAt_eq _ z
      rw [eq]
      by_cases he : z = t
      · rw [he,hl,hr,val_input,val_input,val_input,val_input]
        exact hop
      · obtain ⟨⟨p,q⟩,u,v⟩ := hu z he
        rw [ih _ (by tauto : ¬ ((C.gates.get z).left = i.val ∨ (C.gates.get z).left = j.val)),
          ih _ (by tauto : ¬ ((C.gates.get z).right = i.val ∨ (C.gates.get z).right = j.val))])
    C.output (by tauto)
  simpa only [a,prefix_full] using hh

theorem distinctRows {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n)
    (hij : i ≠ j) (hi : ∃ v, G.Adj i v ∧ v ≠ j ∧ ¬G.Adj j v)
    (hj : ∃ v, G.Adj j v ∧ v ≠ i ∧ ¬G.Adj i v) (op : Bool → Bool → Bool)
    (h : ∀ x y : Fin n → Bool, (∀ k, k ≠ i → k ≠ j → x k = y k) →
      op (x i) (x j) = op (y i) (y j) → edge G x = edge G y) : False := by
  obtain ⟨a,ia,aj,na⟩ := hi
  obtain ⟨b,jb,bi,nb⟩ := hj
  have sep (v : Fin n) (vi : v ≠ i) (vj : v ≠ j) :
      (op false false = op true false → ¬G.Adj i v) ∧
      (op false false = op false true → ¬G.Adj j v) ∧
      (op true false = op false true → (G.Adj i v ↔ G.Adj j v)) := by
    let z := fun k : Fin n => decide (k=v)
    let p := fun k : Fin n => decide (k=i ∨ k=v)
    let q := fun k : Fin n => decide (k=j ∨ k=v)
    have hp (k : Fin n) (hi : k ≠ i) : p k = z k := by simp [p,z,hi]
    have hq (k : Fin n) (hj : k ≠ j) : q k = z k := by simp [q,z,hj]
    have eqs := h z p (fun k hi _ => (hp k hi).symm)
    have eqt := h z q (fun k _ hj => (hq k hj).symm)
    have equ := h p q (fun k hi hj => (hp k hi).trans (hq k hj).symm)
    simp only [z,p,q,edge_single,edge_pair] at eqs eqt equ
    simpa [vi.symm,vj.symm,hij,hij.symm,iff_comm] using And.intro eqs (And.intro eqt equ)
  obtain ⟨h₁,_,h₃⟩ := sep a ia.ne.symm aj
  have h₂ := (sep b bi jb.ne.symm).2.1
  have p : op false false ≠ op true false := fun e => h₁ e ia
  have q : op false false ≠ op false true := fun e => h₂ e jb
  have r : op true false ≠ op false true := fun e => na ((h₃ e).mp ia)
  cases x : op false false <;> cases y : op true false <;> cases z : op false true <;> simp_all

theorem paired {n : Nat} (C : BinaryCircuit) (hn : 5 ≤ n)
    (hf : ∀ x, val C.gates C.output x = @edge n (cycleG n hn) (cycleDec n hn) x)
    (g : BinaryGate) (hg : g ∈ C.gates) (i j : Fin n) (hij : i ≠ j)
    (hl : g.left = i.val) (hr : g.right = j.val) :
    2 ≤ (C.gates.filter (reads i.val)).length ∨ 2 ≤ (C.gates.filter (reads j.val)).length := by
  let := cycleDec n hn
  obtain ⟨t,ht⟩ := List.mem_iff_get.mp hg
  have unique (u : Fin n) (hu : reads u.val g = true) (hh : (C.gates.filter (reads u.val)).length < 2)
      (k : Fin C.gates.length) (hk : k ≠ t) : (C.gates.get k).left ≠ u.val ∧ (C.gates.get k).right ≠ u.val := by
    let S := Finset.univ.filter (fun a : Fin C.gates.length => reads u.val (C.gates.get a))
    have hS : S.card ≤ 1 := by rw [← countReaders]; omega
    have ht' : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht ▸ hu⟩
    have hnot : k ∉ S := fun e => hk (Finset.card_le_one.mp hS k e t ht')
    simpa [S,reads] using hnot
  by_contra! hh
  have ui := unique i (by simp [reads,hl]) hh.1
  have uj := unique j (by simp [reads,hr]) hh.2
  have ho (u : Fin n) : C.output ≠ u.val := by
    intro h
    have eq := hf (fun k => decide (k=u))
    rw [h,val_input,edge_single] at eq
    simp at eq
  apply distinctRows _ i j hij (privateNbr hn i j hij) (privateNbr hn j i hij.symm) (C.gates.get t).op
  intro x y hx hop
  rw [← hf,← hf]
  apply collision C i j t (ht ▸ hl) (ht ▸ hr) ⟨ho i,ho j⟩ _ x y hx hop
  intro k hk
  exact ⟨⟨(ui k hk).1,(uj k hk).1⟩,(ui k hk).2,(uj k hk).2⟩

end PEqualNP.Outside.L_meta_415_aux

theorem PEqualNP.Outside.L_meta_415 :
∀ (n : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit), 5 ≤ n → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = decide (∃ i j : Fin n, (i.val + 1) % n = j.val ∧ x i = true ∧ x j = true)) → ∀ g ∈ C.gates, ∀ i j : Fin n, i ≠ j → g.left = i.val → g.right = j.val → 2 ≤ (C.gates.filter (fun h => decide (h.left = i.val ∨ h.right = i.val))).length ∨ 2 ≤ (C.gates.filter (fun h => decide (h.left = j.val ∨ h.right = j.val))).length := by
  intro n C hn hf g hg i j hij hl hr
  exact PEqualNP.Outside.L_meta_415_aux.paired C hn (fun x => (hf x).trans
    (PEqualNP.Outside.L_meta_415_aux.cycle_eq hn x).symm) g hg i j hij hl hr
