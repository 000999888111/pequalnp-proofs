import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128242__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0x5555555555555555,0xffff0000ffff,0xffffffff00000000,0x3333333333333333,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xf0f00000f0f00000,0xfff0fff0fff0fff0,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xeeeeeeeeeeeeeeee],[0xffffff00ffffff00,0xcccc0000cccc0000,0xffffccccffffcccc,0xaa00aa00aa00aa00,0xffccffccffccffcc,0xccccffffccccffff,0xff00ff00f000f000,0x5050505050505050,0xffaaffaaffaaffaa,0xfafaaaaafafaaaaa,0xff00ff0fff0fff,0xf0f0fffff0f0ffff,0xfcfcccccfcfccccc,0xf0f00000f0f0000,0xffffffff,0x5555ffff5555ffff],[0xf000f000f000f000,0x3300330033003300,0xf0fffff0f0fffff,0xfafafafafafafafa,0x5555000055550000,0xfcfcfcfcfcfcfcfc,0xeeeecccceeeecccc,0x3333330033333300,0xeeee0000eeee0000,0xcc00cc00cc00cc00,0xc0c0c0c0c0c0c0c0,0xf000f000f000f,0xfefeeeeefefeeeee,0x505555505055555,0xfffff0f0fffff0f0,0xccffccffccffccff],[0x303333303033333,0xfff0ff00fff0ff00,0xfffffffff0f0f0f0,0x55ff55ff55ff55ff,0x1111111111111111,0xc0c00000c0c0000,0x3030303030303030,0x8888888888888888,0x5500550055005500,0xff000000ff00,0xff000000ff000000,0xfcfcf0f0fcfcf0f0,0xa0a0a0a0a0a0a0a0,0x5555550055555500,0xfcccfcccfcccfccc,0xffaaffaafaaafaaa],[0xaa88aa88aa88aa88,0xeecceecceecceecc,0x5050000050500000,0x33003300330033,0xdcdcdcdcdcdcdcdc,0xf0f0ffff00000000,0xff000000f0000000,0xffeeffeeffeeffee,0xfaf0faf0faf0faf0,0xf0f0c0c0f0f0c0c0,0xaaaaffffaaaaffff,0x1111ffff1111ffff,0xffccff00fcccf000,0xcfcfcfcfcfcfcfcf,0x3330333033303330,0xee00ee00ee00ee00],[0xff55ff55ff55ff55,0xaaffaaffaaffaaff,0xfffaffaafffaffaa,0xccc0ccc0ccc0ccc0,0xc0c0c0c0c0c0c0c,0x3000300030003000,0xffff0000f0f00000,0xffff000000000000,0xfffcfffcfffcfffc,0xaaa0aaa0aaa0aaa0,0xf0f0a0a0f0f0a0a0,0xfafaeaeafafaeaea,0xffffffccffffffcc,0x333300003333,0xfffcffccfffcffcc,0xffffaa00ffffaa00],[0xee00cc00ee00cc00,0xaa000000aa000000,0xf0fcf0fcfcfcfcfc,0xcc00cc0ccc0ccc,0xffff0f0fffff,0xafafaaaaafafaaaa,0xf0f0f0f000000000,0x5050ffff5050ffff,0xaaaaffaaaaaaffaa,0x5555444455554444,0xfefef0f0fefef0f0,0xfff0fff0fff0fff,0xccff00ffccff00ff,0xff00aa0fff0aaa,0xfffff0f0f0f0f0f0,0x3f3f3f3f3f3f3f3f],[0xcceecceecceeccee,0xaa00aa00aa00aa,0x1111110011111100,0x5454444454544444,0x5550550055505500,0x3030300030303000,0xcc00ff00cc00ff00,0xccccffccccccffcc,0x5544554455445544,0xddccddccddccddcc,0xff55ff00ff55ff00,0xeeeeffffeeeeffff,0x88aa88aa88aa88aa,0xfaaaf000faaaf000,0x5050f0f05050f0f0,0xff00fffff000ffff],[0xf0f0ffff0000ffff,0xf0f0f0f0f0f,0xffffff00fffff000,0x1133113311331133,0xff54ff54ff54ff54,0xfa00fa00fa00fa,0x5454545454545454,0xfc00fc00fc00fc,0x5550555055505550,0xdddddddddddddddd,0xababbbbbababbbbb,0xcdcdddddcdcddddd,0x8888aaaa8888aaaa,0xa8a88888a8a88888,0xfcfcececfcfcecec,0x505151505051515],[0xf0f3f3f0f0f3f3f,0x5555554455555544,0xffff5050ffff5050,0xdcdc0000dcdc0000,0xffff5500ffff5500,0xddddccccddddcccc,0x5577557755775577,0xfcf0fcf0fcf0fcf0,0xff33ff33ff33ff33,0xa0a0a0a0a0a0a0a,0x1133ffff1133ffff,0xdcdcfcfcdcdcfcfc,0xeecc0000eecc0000,0x1111333311113333,0xeecccccceecccccc,0x3030f0f03030f0f],[0xff00000fff0000,0xffffaaaafafaaaaa,0xa8a8a8a8a8a8a8a8,0xf8f8f8f8f8f8f8f8,0xc8c8c8c8c8c8c8c8,0x303030303030303,0xfefefefefefefefe,0xfffafffafffafffa,0x55005500550055,0xe0e0e0e0e0e0e0e0,0x3332332233323322,0xafaaffaaafaaffaa,0xabaabbaaabaabbaa,0xcfccffcccfccffcc,0xbababaaabababaaa,0xcfcfcfffcfcfcfff],[0x3333110033331100,0xfffeffeefffeffee,0x101111101011111,0xeeeeffeeeeeeffee,0xcc88ffaacc88ffaa,0x303131303031313,0x5050404050504040,0x500550005005500,0x300330003003300,0xdcdcccccdcdccccc,0xf5f05500f5f05500,0x2222220022222200,0x2323232323232323,0xeeaaffaaeeaaffaa,0x5555005555550055,0xf0f0e0e0f0f0e0e0],[0x1111000011110000,0xffffeeeeffffeeee,0xaaaa8888aaaa8888,0x11ff11ff11ff11ff,0x5f5f5f5f5f5f5f5f,0xfffefff0fffefff0,0x1010f0f01010f0f,0xddddffffddddffff,0xffeeff00ffeeff00,0xeee0eee0eee0eee0,0x555f555f555f555f,0x333f333f333f333f,0xf3f0f3f0f3f0f3f0,0xffa0ffa0ffa0ffa0,0xcc00cc00cc00cc,0xfffffaf0fffffaf0],[0x55ff000055ff,0xaeaeaeaeaeaeaeae,0x55ff000055ff0000,0x33ff33ff33ff33ff,0xf0fc0000fcfc0000,0xf030f0303030303,0xffeeffaafeeefaaa,0x3300ff03330fff,0xf0f0aaaaf0f0aaaa,0xffaaaaaafaaaaaaa,0xffffff0fffffff,0xffff00ffffff0fff,0xc0cffff0c0cffff,0xffffffff0000ffff,0xffffffffffff0000]]

def s0_T : Nat := 10995706271387654296
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [1,2,4,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,4,1,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 224 [0x1b90e2,0x311c9,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x83810]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 11212726789901884315
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8,16,128]
def s1_QM : List Nat := [4,32,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_2 : List (List Nat) := decSt W_tab 224 [0x183]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelNA s1_T 2 s1_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := decSt W_tab 224 [0xc5fd,0x1d18e2,0x310e6,0x311c9,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 1) (nx := s1_x_2) (decHints s1_P 1 [0]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 11140386617063807642
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16,128]
def s2_QM : List Nat := [1,4,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,8,4,5,6,9,10,7,11,12,13,15,14],[16,17,18,19]]
def s2_d_2 : List (List Nat) := decSt W_tab 224 [0x1f7,0x4442,0x577,0x4446]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 224 [0x7d90e2,0x3a062,0x335a6,0x31230,0x20edcb,0x1d18e6,0x1d19c9,0xc666,0x310e2,0x31549,0xc94b,0xc5f7,0x19017,0x311f7,0x1f7,0x18feb,0x35442,0x3bb9cb,0x3bb8e2,0x4442]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 10 [0x881888080]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 20 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 224 [0x2aec5f8,0x2ba40e2,0x2aec5fd,0x182110e2,0x2aee9a2,0x335a2,0x197810e2,0x1d18e2,0x2aec5c6,0x310e6,0x2aec5c9,0x311c9,0x2aec5cb,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 20) (nx := s2_x_3) (decHints s2_P 29 [0xb488bb584b84884b788846288888880,0x3b]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 14 = s2_d_4.length := by decide +kernel
def s2_d_5 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 14) (nx := s2_x_4) (decHints s2_P 14 [0x88888888888880]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 6 := lowSearchA s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,5,2]]
def s3_d_3 : List (List Nat) := decSt W_tab 224 [0x31e01,0x310e6,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 3 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 5 [0x43210]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 11077335260193266106
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (1085102592571150095,6,[0,1,3]) := mkSliceA (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SlicePropA s4_R s4_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(1085102592571150095,6,[0,1,3]),(3689348814741910323,5,[2,0,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,0,3)]),(1,[(2,2,0),(1,3,1)]),(1,[]),(1,[(2,0,0)]),(2,[(1,0,2)]),(0,[]),(0,[(2,0,0)]),(0,[(2,2,0)]),(0,[(0,0,2)]),(0,[(1,1,2)]),(2,[(1,1,0)]),(0,[(2,1,0)]),(2,[]),(1,[(0,0,2)]),(2,[(2,1,0)]),(2,[(2,2,0)]),(1,[(1,1,2)]),(1,[(1,1,2),(2,0,0)]),(1,[(1,1,2),(2,3,0)]),(1,[(2,2,0)]),(1,[(2,1,0)]),(1,[(2,0,0),(2,1,0)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,1,0),(2,2,0)]),(1,[(1,0,1)]),(1,[(1,0,2)])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,3,4,5,7,8,11,12,15],[0,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,128,256,2048,4096,32768]
def s4_QM : List Nat := [1,4,64,512,1024,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 26 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[5,12,2,3,19,6,7,15,16,9,14,4,30,8,20,26],[29,31,32,10,11,0,27,33,34,28,36,38,41,42,46,50],[52,63,64,66,69,1,35,37,40,49,53,54,55,56,57,59],[61,68,39,13,43,45,47,48,51,60,65,67,70,22,71,72],[44,17,58,18,62,21,23,77,78,81,82,83,84,85,89,90],[94,95,96,97,98,24,25,73,74,75,76,79,80,86,87,88],[91,92,93,99,100,101,102,103,104,105]]
def s4_d_3 : List (List Nat) := decSt W_tab 224 [0x8b64644,0x199cf,0x65d4e2,0x65d4e6,0x2518f,0x1cd2a,0xa56e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 7 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 224 [0x8f2c0e2,0x2ba6a02,0x21e1121,0xe2d1121,0xe2d10e6,0x181ec604,0x21e1549,0x181ec94a,0x181f8fea,0x2034646,0x1842c0e2,0xad1146,0x8e808e2,0x1c4dec644,0x8b645f4,0x8b65586,0x8b71989,0x10c29121,0x2034647,0x20349c7,0x1975c94a,0x2034648,0xad1148,0x8b64601,0x8c594e6,0x8b64604,0xe14ba02,0x303f1121,0x3ba04601,0x3baf94e6,0x3ba04604,0x2aec984,0x2d2c204,0x8f384e2,0x2034649,0x8f384e6,0x20349c9,0x8b7d149,0x8b6494a,0x24e0f,0x8b70fea,0x8b64632,0x8da40e2,0x2b29fea,0x2d2c0e6,0x205f2e2,0x30485ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 7) (nx := s4_x_3) (decHints s4_P 24 [0x490e93949382880ed981ad987979d9d9,0xa98998]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 47 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 224 [0x1da5a40e2,0x2321cc0e2,0x1c51b40e2,0x2a368590e2,0x7a0dec0e2,0x1c4ea40e6,0x1c4dec5f5,0x262f8c5ca,0x1da4ec5d4,0xea9ae10e2,0xc516e10e2,0xe2d10e2,0x1da4ec5c6,0x21e10e6,0x21e11c9,0x1da4ec5ca,0x181ec5ca,0x1c51088e2,0x1f31845d4,0xeaa3ec5d4,0xea99590f4,0x1dba5c5d4,0xc51fec5d4,0x7a0d345d4,0x8b645d4,0x1c4dec5f4,0x1c4ded586,0x1c4df9989,0x258ed198a,0xea9af98e2,0xc601290e2,0x7af91cce2,0x628b41cce2,0xea99590e6,0xea99591c9,0xeaa3ec5ca,0x1c4dec669,0x1dba5c5c6,0x21f98e6,0x1dba5c5ca,0x1975c5ca,0x1c4dec601,0x7ace3cce2,0x8c594e2,0x3439a3cce2,0xc515590e6,0xc51fec5ca,0x1c4dec604,0xc51fec601,0x2a429490e2,0x3baf94e2,0xc51fec5c6,0xe1490e6,0xc51fec604,0x2aec604,0x7a0d345c6,0x8b7cce6,0x8b7cdc9,0x7a0d345ca,0x8b645ca,0x1c547a8e2,0x1c4dec5f9,0x2f7d1590e2,0x1c4df8d49,0x258ed0d4a,0x1c547a8e6,0x1c4dec979,0x2f7d1590e6,0x2059549,0x1c4dec94a,0x2aec94a,0x1c4df8fea,0x2af8fea,0x1c4dec632,0x1c4df0bc2,0x1c502c0e2,0x258ed1132,0x2592a49ca,0x27868c5ca,0x2d2c0e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 47) (nx := s4_x_4) (decHints s4_P 253 [0x19b94919b9890191a086e92807907900,0x82a680ac9a928b9b9f93a92549528299,0x800d0e593a5981b059b0d83a1068f926,0x581d263b80119c0d065ac94a500d2598,0x4bdbeb10676a26f0d7686a5ab2529d0d,0xd26098a57a1901d397acb2ab391910d0,0x5b1950d3940d1930d1920d820d891901,0xbb1b70b50d098a60d1b0b140d2991dcb,0x3939589a2557a880d54a870d1b760d17,0x40baa266624831d2c91b9a2c95a21d5b,0x139a5b299b380d6b53cb4ab69270d102,0x76b7ba6951dca436a51d51d4baa3ca7b,0x6b4da462b90d28a231d061de1dca410a,0xda1741dda777b]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 80 = s4_d_5.length := by decide +kernel
def s4_d_6 : List (List Nat) := decSt W_tab 224 [0x1c4ea40e2,0x21e10e2,0x1c4dec5d4,0xea99590e2,0x21f98e2,0xc515590e2,0xe1490e2,0x8b7cce2,0x1c4dec5c6,0x20590e6,0x20591c9,0x1c4dec5ca,0x2aec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 80) (nx := s4_x_5) (decHints s4_P 268 [0x86bebb97bd2da918881a00e92111cb11,0x81d2c0d184a0000db983a00082a3b000,0x7b88bea30db0d888810db0d8889b0a00,0xe0d00011880de2d870d0a1d0260dfb18,0x111899b6bab2a821d001189a0001116b,0xfa092b11871d2b161d041d02890d092b,0xd4939833d092b118823d092b111803d,0x3d1008832d39812d1e0890d390005b81,0x6b2bcb2b5bbba0d33a3fb29863d02235,0x22d335b61d29aa33893d33383d2972d3,0xd69695bbb00d696b5e1892d3382dab23,0xbbb4a0224d3d1888b2d69693b62d2132,0x97444804d78e3d40b8b842d4471d72b5,0x44c2d74b72d24ba445a44f]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 13 = s4_d_6.length := by decide +kernel
def s4_d_7 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelNA s4_T 7 s4_d_7 := levelStepA_fast (nl := 13) (nx := s4_x_6) (decHints s4_P 24 [0x8fa222a188f9228991492288e922cb1]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 8 := lowSearchA s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_2 : List (List Nat) := decSt W_tab 224 [0x94c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 224 [0x31e01,0x3111d,0x310e6,0x311c9,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3399988123389603631
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,2,4,8,32]
def s7_QM : List Nat := [16,64,128]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 4 := lowSearchA s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 791519712142691068
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SlicePropA s8_R s8_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceDA := [(3689348814741910323,5,[0,2,3]),(1085102592571150095,4,[0,1,3]),(14757395258967641292,4,[0,2,3]),(12297829382473034410,5,[1,2,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[]),(3,[(2,1,0)]),(0,[(2,1,0)]),(0,[]),(3,[(2,2,0)]),(0,[(2,2,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s8_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 11 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[5,1,8,2,13,14,16,17,9,11,12,15,18,4,19,20],[22,10,0,3,21,6,7]]
def s8_d_4 : List (List Nat) := decSt W_tab 224 [0x205c9d4,0x23a6781,0x21f9b94,0xe13cf94,0x2059114,0x203558b,0x2aed58a,0x197811ca,0xe13cdcb,0xe1491ca,0x205913a,0xad11aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 12 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 224 [0x20590f4,0x21f9b82,0xe13cf82,0x7a0d590e2,0x20345cb,0x1c4dec5ca,0x2aec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 47 [0x938db0b33559eb8188141186a9888819,0xab82b07b098091b720db8801b6113c]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 7 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 7) (nx := s8_x_5) (decHints s8_P 20 [0x88cb12200514222b2204b3e0]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 795741901218843403
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,2,8]
def s9_QM : List Nat := [4,16,32,64,128]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 4 := lowSearchA s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 11000772898279037098
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (17361641481138401520,6,[0,1,3]) := mkSliceA (w := 4) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceDA := [(17361641481138401520,6,[0,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[1,3,5,7,11,12,15],[0,2,4,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,128,2048,4096,32768]
def s10_QM : List Nat := [1,4,16,64,256,512,1024,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7fe0]) s10_cfg (LevelNA_nil s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 48414434739880108
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s11_B s9_B s9_L (by decide +kernel)
def s11_Z : List SliceDA := [(71777214294589695,4,[0,1,2]),(14757395258967641292,4,[0,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 2 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4]]
def s11_d_4 : List (List Nat) := decSt W_tab 224 [0x205911d,0x20590e6,0x20345cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 3 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 9 [0x41301802]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 11005558045898676411
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (6148914691236517205,4,[2,3,1]) := mkSliceA (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (3689348814741910323,4,[2,0,3]) := mkSliceA (w := 0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(6148914691236517205,4,[2,3,1]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,4,[2,0,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,0)]),(2,[(2,0,0)]),(3,[]),(0,[(2,1,0)]),(2,[(2,1,0)]),(2,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,1,3,4,5,7,11,12,15],[2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,8,16,32,128,2048,4096,32768]
def s12_QM : List Nat := [4,64,256,512,1024,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,7,1,3,8,4,2,5,6,9,10]]
def s12_d_4 : List (List Nat) := decSt W_tab 224 [0x2059549]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 224 [0x1c4ea40e2,0x20590e6,0x20591c9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 17 [0x87408858864038880]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 3 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 3) (nx := s12_x_5) (decHints s12_P 24 [0x11004b56b80101110001100042]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 7 := lowSearchA s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 10055284024492657547
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceDA := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [1,2,8,128]
def s13_QM : List Nat := [4,16,32,64]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 4 := lowSearchA s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9852337469565601978
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,2048,32768]
def s14_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_3 : List (List Nat) := decSt W_tab 224 [0x2aec604]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelNA s14_T 3 s14_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
def s14_d_4 : List (List Nat) := decSt W_tab 224 [0xe1490e2,0x20590e6,0x20591c9,0x2aec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 1 [1]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 4 = s14_d_4.length := by decide +kernel
def s14_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 8 [0x40820800]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 10995744831604046762
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,16,20),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (17361641481138401520,8,[0,1,3,4]) := mkSliceA (w := 4) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (67555025218437360,6,[0,1,4]) := mkSliceA (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (18374686483949813760,5,[0,1,2]) := mkSliceA (w := 24) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (3472328296227680304,5,[3,0,4]) := mkSliceA (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (3689348814741910323,7,[2,3,0,4]) := mkSliceA (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (6124988953138320640,4,[2,4,1]) := mkSliceA (w := 8) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (14355442858917939,5,[2,0,4]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (3674993371882992384,4,[2,0,4]) := mkSliceA (w := 8) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (71777214294589695,7,[0,1,2,4]) := mkSliceA (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (6148914691236517205,6,[2,3,4,1]) := mkSliceA (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (1080880403494997760,4,[0,1,4]) := mkSliceA (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (1229782938247303441,4,[2,3,4]) := mkSliceA (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceDA := [(71776119077928960,5,[0,1,2]),(17361641481138401520,8,[0,1,3,4]),(67555025218437360,6,[0,1,4]),(18374686483949813760,5,[0,1,2]),(3472328296227680304,5,[3,0,4]),(3689348814741910323,7,[2,3,0,4]),(17294086455919964160,5,[0,1,4]),(6124988953138320640,4,[2,4,1]),(14355442858917939,5,[2,0,4]),(3674993371882992384,4,[2,0,4]),(71777214294589695,7,[0,1,2,4]),(6148914691236517205,6,[2,3,4,1]),(18374966859414961920,7,[0,1,2,4]),(1085102592571150095,6,[0,1,3,4]),(1080880403494997760,4,[0,1,4]),(1229782938247303441,4,[2,3,4])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,2,3),(2,1,0),(0,5,4)]),(2,[]),(3,[(1,1,2)]),(0,[(1,1,2)]),(4,[]),(1,[(2,0,0),(2,3,0),(0,5,2)]),(5,[(0,0,3),(1,1,3)]),(6,[]),(3,[(2,1,0)]),(1,[(2,1,0),(2,3,0),(0,5,2)]),(1,[(1,2,3),(0,0,3),(2,5,0)]),(1,[(1,2,3),(2,0,0),(2,1,0),(0,6,4)]),(5,[(1,1,3),(2,2,0)]),(7,[]),(8,[]),(9,[]),(1,[(1,2,3),(2,1,0),(0,5,4),(2,3,0)]),(0,[(2,0,0)]),(1,[(1,0,2),(2,3,0)]),(3,[]),(1,[(1,0,1),(1,4,3)]),(1,[(1,0,1),(1,4,2),(2,3,0)]),(1,[]),(10,[]),(1,[(2,3,0)]),(11,[(0,0,2)]),(12,[(0,2,3),(1,0,4)]),(5,[(0,0,3),(1,2,4)]),(3,[(2,0,0)]),(13,[]),(14,[]),(1,[(1,2,3),(2,0,0)]),(1,[(1,2,3),(2,3,0)]),(10,[(2,0,0)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,0,0),(2,3,0)]),(12,[]),(13,[(2,3,0)]),(1,[(2,2,0),(2,3,0)]),(11,[]),(1,[(1,0,1),(2,3,0),(1,5,1)]),(11,[(2,2,0)]),(5,[]),(1,[(2,3,0),(0,4,2)]),(15,[]),(1,[(1,0,2),(1,1,3),(2,0,0)]),(3,[(1,0,2)]),(12,[(0,2,3),(1,1,4)]),(5,[(1,2,1),(0,0,3)]),(1,[(1,0,2),(1,1,3)]),(3,[(2,2,0)]),(12,[(2,0,0),(2,1,0)]),(1,[(1,0,2),(2,0,0),(2,1,0)]),(1,[(1,0,2),(2,0,0),(2,3,0)]),(5,[(1,2,1),(2,3,0)]),(1,[(1,0,2),(2,1,0),(2,3,0)]),(1,[(1,0,2),(2,3,0),(1,5,1)]),(0,[(1,0,2)]),(1,[(1,2,3),(2,1,0)]),(1,[(2,1,0),(2,2,0)]),(1,[(2,1,0),(2,3,0)]),(1,[(2,3,0),(1,4,1)]),(5,[(1,2,3),(0,0,4)]),(1,[(2,0,0)]),(13,[(2,0,0)]),(1,[(1,0,3),(2,1,0)]),(13,[(2,1,0)]),(8,[(0,0,2)]),(5,[(0,0,3),(2,2,0)]),(5,[(0,0,3),(2,4,0)]),(1,[(1,1,2),(2,3,0)]),(8,[(2,2,0)]),(1,[(1,1,2),(2,0,0),(2,3,0)]),(1,[(1,1,2),(2,0,0)]),(1,[(1,1,2),(2,0,0),(0,5,4)]),(5,[(2,2,0),(2,3,0)]),(13,[(1,1,3)]),(1,[(1,1,3),(2,0,0)]),(0,[(2,2,0)]),(1,[(1,1,3),(1,2,3),(2,0,0)]),(1,[(1,1,3),(2,4,0)]),(1,[(1,1,3),(1,2,4),(2,0,0)]),(1,[(1,1,3),(2,0,0),(2,2,0)]),(1,[(1,1,3),(2,0,0),(2,4,0)]),(1,[(1,1,3),(2,0,0),(0,5,2)]),(5,[(2,2,0),(2,1,0)]),(1,[(1,1,3),(1,2,4)]),(5,[(0,0,3),(1,4,1)]),(1,[(1,1,3),(1,2,3)]),(10,[(0,2,3),(1,1,4)]),(1,[(1,1,3),(2,2,0)]),(5,[(0,0,3),(2,1,0)]),(5,[(0,0,3),(2,3,0)]),(10,[(0,2,3),(2,1,0)]),(1,[(1,0,3),(2,4,0)]),(10,[(0,2,3),(2,4,0)]),(1,[(1,2,3),(2,0,0),(0,5,4)]),(1,[(1,2,3),(2,0,0),(2,1,0)]),(1,[(1,2,3),(2,0,0),(2,3,0)]),(5,[(1,1,3)]),(5,[(1,1,3),(2,3,0)]),(1,[(1,2,3),(2,1,0),(2,3,0)]),(1,[(1,2,3),(2,3,0),(1,5,1)]),(5,[(2,3,0),(0,4,1)]),(10,[(2,0,0),(0,4,2)]),(1,[(0,0,3),(2,4,0)]),(10,[(2,0,0),(2,1,0)]),(1,[(2,0,0),(2,1,0),(2,2,0)]),(10,[(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,2,0),(2,3,0)]),(5,[(2,3,0)]),(1,[(2,0,0),(2,3,0),(1,5,1)]),(1,[(2,0,0),(2,1,0)]),(1,[(2,0,0),(0,4,2),(1,5,1)]),(1,[(2,0,0),(0,4,2),(1,5,3)]),(1,[(2,0,0),(0,4,2),(2,1,0)]),(1,[(2,0,0),(0,4,2),(2,3,0)]),(5,[(2,1,0),(2,3,0)]),(1,[(2,1,0),(2,2,0),(2,3,0)]),(1,[(2,2,0),(2,3,0),(1,5,1)]),(1,[(2,3,0),(1,4,1),(0,4,2)]),(1,[(2,3,0),(1,4,1),(0,5,2)]),(1,[(2,3,0),(0,4,2),(1,5,0)]),(1,[(2,3,0),(0,4,2),(1,5,1)]),(12,[(1,0,1)]),(1,[(1,0,1),(1,0,2)]),(1,[(1,0,3)]),(1,[(1,0,1),(1,4,2)]),(1,[(1,0,1),(0,4,3)]),(5,[(0,0,3)]),(1,[(1,0,1),(1,2,3)]),(12,[(2,0,0)]),(1,[(1,0,1),(2,0,0)]),(1,[(1,0,1),(2,4,0)]),(1,[(1,0,1),(2,2,0)]),(1,[(1,0,1),(2,3,0)]),(5,[(1,2,1)]),(1,[(1,0,2),(2,0,0)]),(1,[(1,0,2),(2,1,0)]),(12,[(2,1,0)]),(1,[(0,0,3),(1,4,1)]),(1,[(0,0,3),(1,1,2)]),(1,[(0,0,3),(1,1,3)]),(1,[(0,0,3)]),(1,[(0,0,3),(1,2,3)]),(1,[(0,0,3),(2,1,0)]),(1,[(0,0,3),(2,2,0)]),(1,[(0,0,3),(2,3,0)]),(1,[(1,0,3),(2,0,0)]),(5,[(1,2,3)]),(5,[(2,2,0)]),(1,[(1,1,3)]),(1,[(1,1,3),(0,0,4)]),(1,[(2,0,0),(0,4,3)]),(1,[(2,0,0),(0,4,2)]),(1,[(2,3,0),(1,4,0)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(1,2,3)]),(1,[(2,1,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[1,3,5,7,8,11,12,13,19,20,28,31],[0,2,4,10,14,16,17,18,21,22,24,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,128,256,2048,4096,8192,524288,1048576,268435456,2147483648]
def s15_QM : List Nat := [1,4,16,1024,16384,65536,131072,262144,2097152,4194304,16777216,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 163 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,45,18,20,40,15,14,30,2,43,9,5,37,29,112,31],[23,24,64,8,25,27,26,131,58,42,133,28,34,47,100,36],[62,152,48,65,77,153,16,78,163,70,76,126,61,69,104,4],[67,141,32,35,52,164,169,170,175,87,114,128,173,3,179,13],[79,167,172,178,182,183,89,90,93,138,166,1,177,7,184,185],[187,188,19,38,193,81,88,165,168,174,176,181,186,33,39,44],[49,195,63,205,208,74,222,232,236,105,157,180,21,191,194,196],[197,55,200,59,60,206,210,212,214,216,217,220,221,226,228,234],[86,237,243,244,91,101,171,189,190,50,192,198,199,203,209,71],[211,213,215,218,219,223,227,233,235,239,240,249,250,271,284,96],[289,290,291,297,311,315,316,323,325,107,335,336,343,346,119,139],[140,145,41,201,202,204,207,224,230,231,238,241,242,245,247,248],[252,259,266,272,92,280,282,285,294,296,298,301,303,310,312,313],[319,324,328,329,340,341,347,348,349,137,151,156,159,161,6,66],[72,225,229,246,251,253,260,262,263,264,265,269,276,277,281,286],[287,94,299,300,302,304,97,306,307,308,309,314,318,320,321,322],[326,327,109,113,332,333,334,344,353,124,355,155,158,160,162,10],[51,57,254,255,256,257,258,261,267,268,270,273,274,275,278,283],[292,293,295,305,99,317,103,110,111,330,331,337,338,339,342,345],[350,351,352,121,122,354,123,132,136,150,356,357,358,359,380,381],[382,383,388,12,17,54,56,73,80,82,83,84,279,288,98,102],[108,116,118,120,125,146,148,149,360,361,362,366,367,368,369,372],[373,377,378,379,384,385,386,387,389,390,391,392,393,394,11,22],[46,53,68,75,85,95,106,115,117,127,129,130,134,135,142,143],[144,147,154,363,364,365,370,371,374,375,376,395,396,397,398,399]]
def s15_d_3 : List (List Nat) := decSt W_tab 224 [0x2beda33]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelNA s15_T 3 s15_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
def s15_d_4 : List (List Nat) := decSt W_tab 224 [0x2250742,0x1ca4ad9f5,0x258ed6ca7,0x9f9ced9f5,0x36ca554,0x36ca56b,0xcbd4682,0x36d6955,0x36d6a6b,0x36d691e,0x36d69e8,0x35adaae,0x218c746,0x35adb91,0x3deb9f1,0x21359f1,0x362b568,0x35b2b23,0x35b1d28,0x35e2d28,0xb6449a8,0x35e3b76,0x2b2bb07,0x3df7de8,0x3e041e8,0x1760747,0x35c95f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 2 [0xd00d]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 27 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := decSt W_tab 224 [0x2ff31f4e2,0xeaa4a5342,0x31eae74e2,0x2a373a5342,0x30ff174e2,0x365b174e2,0x9fa8bf4e2,0x2f074f4e6,0x2f0534673,0x30c7645ca,0x1e05645c7,0x190f36d3667,0x1ca465342,0x2f0fec633,0x8ba86ed3667,0x9f9ca5342,0x1c4ea5346,0x2924aeed9f5,0x1c4eed9f5,0x26308d9ca,0x26308d9fa,0x1c4ea53cd,0x263094022,0x26353e1c7,0x2d0d6c5c7,0x2ff2369c9,0x2ff1045ee,0x2ff25b56e,0x2ff25b4e6,0x2ff1045f1,0x2ff18b549,0x2ff104963,0x2ff111003,0xeaa429fe7,0xeaa4ed8e6,0x266fe6262,0x1c4fbef42,0x2f0667449,0x2f053506e,0x2f0ff9468,0x2f0bffce6,0x2f0534676,0x2f0983149,0x2fc7568e6,0x2fc6245ee,0x2fc624983,0x2f65ac9b9,0x2fc624963,0xc4ffd1d07,0xc50002d07,0x258f081e7,0xb254668e6,0xb253345ee,0xb25334983,0xb25334963,0x2f098f0e6,0x2f0534650,0xa03cb45d8,0xb25dec5fe,0xa03cb4958,0xb25dec97e,0xb2578f0e6,0xb25334650,0xb253349f7,0xb253349d1,0x36908b45d8,0xb25dec652,0x36908b4958,0xb25dec9d2,0xb23dd1d0a,0x1c2dd1d5e,0xb23e02d0a,0x1c2e02d5e,0x30fe2e8e6,0x30fe2e9c9,0x30fcfc5ee,0x3260cf4e2,0x325fe68e6,0x325fe69c9,0x325eb45ee,0x9fa7d68e6,0x9fa7d69c9,0x9fa6a45ee,0x2f0666905,0x2f0666d49,0x2f053496e,0x2ffbbc94a,0x1d39bc947,0x2f054100e,0x2ffbc8fea,0x1d39c8fe7,0x2f0bdb0e2,0x2eefd30f8,0x2eefd304a,0x1c2dd3047,0x1d3abd8e2,0x30fe534e6,0x30fcfc5f1,0x1d5a6c342,0x32e16f4e2,0x32e0ab4e6,0x32df545f1,0x9fa7fb4e6,0x9fa6a45f1,0x2f0534634,0x2f05349b4,0x301be4979,0x2f0534971,0x301be494a,0x1d59e4947,0x2f053bda2,0x2eefd3399,0x2eefd32ea,0x1c2dd32e7,0x218c742,0x2f65ac635,0x2f65ac9b5,0x30fd83549,0x2f65ac5fe,0x9fa6a4983,0x2f65ac97e,0x9fa72b549,0x9fa6a4963,0x362b1e8,0x9fa6b1003,0x2f0e0e8e6,0x2f05752a9,0x2ef0052aa,0x1c2e052a7,0x2f6b768e6,0x36b9fb0e6,0x2f65ec9e9,0x2ef004a03,0x2f0572003,0x2f65e9fea,0x1ca3e9fe7,0x2ef0036aa,0x1ca4ad8e6,0x2efae02aa,0x9fa9e54e2,0x9fa6b1d09,0x9f7bd1d07,0x2f0ffbe49,0x258ed3e47,0x2f0ff8d68,0x9fa9e54e6,0xa598b4958,0x9fa6e2d09,0x9f7c02d07,0x2f102ce49,0x258f04e47,0x35c9568,0x9f9c29fe7,0x9f9ced8e6,0x2f0ffabbc,0x35b2b76,0x2afab07,0x2f0c3d0e2,0x31c8a45ca,0x1f06a45c7,0x2efb967ea,0x1c39967e7,0x977968c7,0x1c2dd6307,0x1d0edc5d8,0x9779665a,0x2593be947,0x2f0c3d0e6,0x2f05349fd,0x31c8a494a,0x1f06a4947,0x2f26767ea,0x1c64767e7,0x9a2768c7,0x2f05349a8,0x1c2e07307,0x1d0edc958,0x9a27665a,0x2a9fbc947,0x575aac9549,0x25c70abe7,0x266fdc979,0x340b74983,0x25c4becc7,0x25c4bea5a,0x266fdc94a,0x266fdc97a,0x266fe2c26,0x2a8a4c947,0x29e990fe7,0x266fe1fe2,0x2d799d8e2,0x258edaf27]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 27) (nx := s15_x_4) (decHints s15_P 90 [0xde0d32d891d000bd0d8f2d88800d800d,0x3d6b91d0951d00d3be0d09888f0d8e0,0x5b0bf0d70db1d3901d51d851d00d886b,0x3d64f4b01d34d829861db941d52d86bd,0x32d72d72db1f8661dc1d71d88c1db1f3,0x72d05c1f92d2952b62dea82d7b52d43d,0x24bd1dc1f]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 193 = s15_d_5.length := by decide +kernel
def s15_d_6 : List (List Nat) := decSt W_tab 224 [0x29f35a640e2,0xcd500f8c5c7,0x2928532c0e2,0x2bac29640e2,0x24f052f8c5c7,0x292505964e2,0x8bb1f1d64e2,0x292f9b845ca,0x18c5db845c7,0x292c8dc40e2,0x29259a740e2,0x2926661c0e2,0x292665eb0e2,0x2f074f4e2,0x2addd3640e2,0x8bb246640e2,0x292504640e6,0x292503ac5f5,0x29252e8c5e3,0x2979978c5ca,0x190fd78c5c7,0x8bb1f0a40e6,0x8bb1efec5f5,0x8ba90f8c5c7,0x292e8f8c94a,0x18c4cf8c947,0x2924adec681,0x292deed366a,0x2400182ed3667,0x18c42ed3667,0x21699ad10c7,0x2924aea5342,0x2924b3cf0e2,0x18c4d08d9c7,0x1c4ea5342,0x18c9552c5c7,0x21699ad0e5a,0xb33f290e6,0x29f3f0430e2,0x2ff2368e2,0x29f4106b0e2,0x2ff25b4e2,0x2ff18b0e6,0x2ff18b1c9,0x2ff1045e3,0x2ff129549,0xeaa3ec947,0xeaa3f8fe7,0xeaa4ed8e2,0x2925057dce2,0x8bb1f1bdce2,0x292f86145ca,0x18c5c6145c7,0x29259a430ee,0x2f06668ee,0x2925b9e45ce,0x292503b9449,0x29248dd1463,0x8bb1eff9449,0x292dfa1bfea,0x18c43a1bfe7,0x18c50fdc5ce,0x2f0bffce2,0x2f0982ce6,0x2f0982dc9,0x7b482559549,0x29ce6c430e2,0x2fc7568e2,0x29cdd5ac5c6,0x2fc6ab0e6,0x2fc6245e3,0x2fc6245d8,0x29cd7fec5e5,0xac7beed0d47,0x2fc624958,0x2f0fec9b9,0x29cd7fec965,0xc51fec947,0x9c09da430e2,0xb254668e2,0x9c0943ac5c6,0xb253bb0e6,0xb253345e3,0x2f098f0e2,0x29279c3c5c6,0x2f08b28e6,0x8c353dec5c6,0xa03cd90e6,0x9c1ba5345d8,0x9c08edec5e5,0x2924adec62a,0x9c1ba534958,0x9c08edec965,0x2924adec9aa,0x9c0ca0aa8e2,0xb2578f0e2,0x9c0bdc3c5c6,0xb256b28e6,0xb25334651,0x2fbe7bdec5c6,0x36908d90e6,0xb253345d8,0x9c08edec62a,0x9c122ed0d4a,0x18c42ed0d9e,0xb25334958,0xb25dec979,0x9c08edec9aa,0xb25dec94a,0x1c4dec99e,0x2925bb168e2,0x30fe2e8e2,0x2c13ea430e2,0x8bb2dc430e2,0x29259a430e6,0x29259a431c9,0x292503ac5ee,0x29fcbaac5ca,0x1992faac5c7,0x292666968e2,0x325fe68e2,0x9fa7d68e2,0x2f06668e6,0x2f06669c9,0x292599bc5ee,0x2f05345ee,0x2ffbbc5ca,0x1d39bc5c7,0x30fe534e2,0x2c84966b0e2,0x8bb2fc6b0e2,0x2925ba6b0e6,0x292503ac5f1,0x2a18ddac5ca,0x19af1dac5c7,0x2925b9e464e,0x292666bb4e2,0x32e0ab4e2,0x9fa7fb4e2,0x2925b9e45c6,0x2f068b4e6,0x2925b9e45f1,0x2f05345f1,0x301be45ca,0x1d59e45c7,0x2addd2ac5c6,0x30fd830e6,0x30fd831c9,0x8bb245ac5c6,0x9fa72b0e6,0x9fa72b1c9,0x9fa6a45e3,0x292503ac5e5,0x292503b8d49,0x29248dd0d63,0x2978f6d0d4a,0x190f36d0d47,0x2f0534983,0x2f65ac979,0x292503ac965,0x2f05bb549,0x2f0534963,0x2f65ac94a,0x1ca3ac947,0x2f0541003,0x2f65b8fea,0x1ca3b8fe7,0x2eefd26aa,0x1ca4ad8e2,0x9fa6a45d8,0x8bb1efec5e5,0x2f0fec5fe,0x8bb1eff8d49,0x8ba86ed0d47,0x9fa6a4958,0x8bb1efec965,0x2f0fec97e,0x9fa6c9549,0x9f9bec947,0x35c91e8,0x9f9bf8fe7,0x9f9ced8e2,0x2f08754e2,0x2f0541d09,0x2eefd1d0a,0x29248dd1d07,0x1c2dd1d07,0x2924b50d8e2,0x29248dd28a3,0x2d8a25ec5e5,0x2924adfa869,0x292deed286a,0x18c42ed2867,0x292df9b9fea,0x18c439b9fe7,0x20dcf6ba0c7,0x2924adf05a6,0x18c4324f147,0x18c50fdc5c6,0x20dcf6b9e5a,0x292766a4958,0x2f08754e6,0x4b68ba534958,0x2f0572d09,0x2ef002d0a,0x29248e02d07,0x1c2e02d07,0x2f15b68e6,0x575aac90e6,0x2f102c9e9,0x258f049e7,0x2924b50d8e6,0x29248e038a3,0x2d8a25ec965,0x2924ae2b869,0x292def0386a,0x18c42f03867,0x2f1029fea,0x2924ae29fe7,0x1c4e29fe7,0x258f020c7,0x2924aeed8e6,0x18c50fdc947,0x1c4eed8e6,0x258f01e5a,0x2599decc7,0x2924b176dc9,0x18c74800fe7,0x2599dea5a,0x266fdc5ca,0x18c50fe05a2,0x266fdc5fa,0x18c50fdc64d,0x18c9562d8e2,0x266fe2c22,0x2593be5c7,0x2a8a4c5c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := levelStepA_fast (nl := 193) (nx := s15_x_5) (decHints s15_P 1641 [0xc9099909b9874f8f2d388a2dd0db900d,0xe0d8903d0e3a00db90bf2d4b44d4b383,0x98713d09859f0db9e0db991d88e5d3a8,0xa42d053d8823dfb6a0d13d341d1ba1d0,0x1d0b2d2b1b13d34d79495b8597a61d84,0xa8d62d01ad1dfb8890b1b01d04863d0c,0xc9c1da8d33d19bb22d0a8d72da8d0d0d,0xb9d9595981525911cb51873dd1d843d0,0x9aae95ad9892de9d9d909d95ad900de9,0x83d54daaaa16d09aa883d83d00d06d0b,0xd59598c2d0921e5954d092e951daa26d,0xed79091e7929290bc2d090e2992d0e83,0xd94f54c0dc2d52e1a2d79864d0979798,0xe2959d1f74d0459d1f021a259874dc0,0xd9ed3394d9edd0d29e1f74d05894d94d,0x46d5099949509391b3939ed594d84d36,0xd2b39aa390a0a8a4de99b5a5ae95a3c9,0xea3d51d838a46d298c4d5b4dc8d87a4,0x25956d2e970d70dd8da3d56d70d8951d,0xb3d72b3929291b0ea3d22bab3d72a99b,0xdd909d93a3a5ad9b9d9c0db3d292980d,0x595950d8c3d59d4da4f795ad9e8d3ad4,0xde4d097910d79091e0b5959e4d50d092,0x86d4b7986d61109611791097976d7910,0x8666d1e161f4d611d3d611c3d15988bd,0xf1f20d0120d8f4d25920d6c3d96db4f1,0xa0aa6d3a05d0a395a0e3a9b5a35a3959,0xca2225d50d3925959fa215d5905d0ca0,0x5b44d5a81d7b10d25d397b10d8ed391e,0xfa2ba59b6d070a0ac6d3ab6d0a895a3a,0x71d8e3d202f835d22ba50d722a99b259,0x594b5b73ca635d7ca2202f71d52eb1e2,0xa0e3a9b5a35a3916ba5915d6e3dba15d,0x9fa255d59f8d0ca0a0a9bd3af8d0a395,0x6d397b10d8ed391eca22e6d50d392595,0x12f71d52271d809d212f865d0b7b10de,0xf3d237b3ca8f3d113965d11ca139ca22,0x121875d11fa09d1155d15932f0f6d22f,0x2f85d51285d75d22595955d2c4f15221,0x9aaeb3926b20d015920d207d2220d222,0x5ad98804dd909d9095ad991d5ad9d98d,0x5ad917d35a090a29d092995d5904d7b9,0xdd9d99b5ad98827dd9d9b95ad9d917d,0xdbbde97e9d90a88a5dd90909d9d90ae,0x9dab92d0e3a88869d7a5da927d6bd4df,0xf5d898aed7ba49d0a7882b69d7b5d393,0x7d7090aa1d2e0a83b1b79d759d6b4bab,0xb1b47d75a5a41d5a0ac9eed0a0a2b1b3,0xd99de1de1d0911d098811daaaa91d0a2,0x9f1debd890925999d6b0351daaebde2,0xdaafbdaa3afbd06d39aa351d8939fed0,0xaae0d51daa1cde2d0cd11d11db911de2,0xda9d52d2cd11d09e1d0911daae1d70d,0xa90cd7b50d50d81fd54df0df1d0fdaa7,0x80d3fdd2d1cd39f1d7882fd50d72cdcb,0xfd10d2fd7a9d9b10d10d26d89d2d4fd7,0xd5fdc9d57d7c5d09c5d70da1d1ef1d85,0xd751d02d51d41d70d39c95cd02d70d70,0x595999d42fba5904d6fd770d4cd02db9,0x80dd9d09292995d0ee2d5959bad9d092,0xd22867d092222cd8e9d2a5d6cd792929,0x9090e7929291b67d0929b5d7cd0b0e52,0xbbdb977981d0bf9d09797981d7909097,0xd37dbb2b964d77dbad4fc2d69d9cd80d,0x88887d7bae9d6bc3de9ba52f5947d0b2,0x9d3b87d0e50d1b6b280ad09223cd6b28,0xf9d5be4dafda90eba79d881ad39a92bd,0x20bb7d09a9257d97d222597a1b1ad7a9,0xd10d27a2ad0a95959b9d2a7d2a92bcd,0xcd2940d3b1ad7398cd93d10d10d390e8,0x2b390e292bb7d093989dc9dc9d299cd9,0x90e77d792940d2ad0392929dbd02d02d,0xfed02d3eed01d81d0bacd09781d090e7,0x7979ccd097908a3902dbcd30898a30eb,0x45decd268b66496fb684ad6096635d66,0xbdcdc0d62f0b4ad8fcdecdbfd6496cd,0xe9d685ad6a0d66e3d662dde9d1dd2cfd,0xdc0d0e71d7adecd6ad667fdd6decd2e6,0xdeb22e7dc0dd7d62f86c0d67d0b5ad3d,0xea4dd32deadfd2cfdd7d06222cfd0bc7,0xb0dd495b297cd32d29c8d0e32dea6a6a,0x972f8ad29d5dd5d50e298ad6b32d32d5,0xd058efd00d5d0efdb1d2972fd7d05292,0x1186dd3911ccd5dd1118910efd5d5de7,0x97914d14d68f7d13944ad180d3980d1,0x8dddcdb2d14de4f0bf7d6094f3d796dd,0xbbd4b5b789adfbc9486d1a7ddc9b2d88,0xdd9ad82ff7d18dea35b5b6bea80d7979,0xbdd61d09dd6920b4aa900f08d2374d8a,0x2dd8820f171dd10f2e16bdaadbad084d,0x97dcdd14d14d68edd121d45ad187d111,0xaddd8840fc7da7d14d80bedd6b0d475d,0x66dadf4f61998fd62e1828d4b7a4f4d1,0xd40ad160f1116292f60f8b62266292f6,0xaa2f48d024a2f1adad2fdd248d05f518,0x18dc0dc0d59897d4ac0d87d70f70f16b,0xfb2ad18d21d58d82f861b7dedd85d85d,0xd258dffd69216b28d20d20deadffd20d,0xdebbcd4aa9200f58d02600f38d29b2fa,0xd080fbdd20d220d3b50f20d27a0bdbd,0xbdead0eb26bdcad20bd290f2fadbdd12,0x29add40d539b2f58d069588badd1e1b6,0xfc1d31e07edead05297ed60d0e29a0f,0x1d060d00ed08a69b0f568dfad00b68db,0xf08a62d38a0c0f560d0bd0c0f60dc0fd,0xe0f560d080fe0f60d060d0e0f72dd0,0xeda0f2edbad991ed1ed82d1ed8bd00ed,0xd60d90f998bd60dc2f843d060d060d01,0xc2f8b]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 237 = s15_d_6.length := by decide +kernel
def s15_d_7 : List (List Nat) := decSt W_tab 224 [0x29f304a40e2,0x6bdf20aea40e2,0x2babd3a40e2,0x2924afd64e2,0x57138acaea40e2,0x292504640e2,0x8bb1f0a40e2,0x2924aea40e6,0x2924adec5f5,0x292e8f8c5ca,0x240018cf8c5c7,0x18c4cf8c5c7,0xb33f290e2,0x2ff18b0e2,0x2ff1290e6,0x2ff1291c9,0xeaa3ec5c7,0x2924afbdce2,0x29cd7fec5ce,0x9c08edec5ce,0x292503ac5ce,0x8bb1efec5ce,0x2924adf9449,0x292deed144a,0x18c42ed1447,0x2f0982ce2,0x7b4825590e6,0x7b4825591c9,0x2fc6ab0e2,0x29cd7fec5c6,0x2fc6490e6,0xc51fec5c7,0xb253bb0e2,0x2f08b28e2,0xa03cd90e2,0x889830adec5c6,0x9c1ba5590e6,0x9c08edec683,0xb256b28e2,0x36908d90e2,0x9c08edec5c6,0xb253590e6,0xb25dec5ca,0x1c4dec61e,0x29259a430e2,0x2f06668e2,0x2925ba6b0e2,0x2f068b4e2,0x30fd830e2,0x9fa72b0e2,0x292503ac5c6,0x2f05bb0e6,0x2f05bb1c9,0x2f05345e3,0x2f65ac5ca,0x1ca3ac5c7,0x8bb1efec5c6,0x9fa6c90e6,0x9fa6c91c9,0x9f9bec5c7,0x2f05345d8,0x2924adec5e5,0x2924adf8d49,0x292deed0d4a,0x2400182ed0d47,0x18c42ed0d47,0x2f0534958,0x2f0fec979,0x2924adec965,0x2f0559549,0x2f0fec94a,0x2924adec947,0x1c4dec947,0x2f0ff8fea,0x2924adf8fe7,0x1c4df8fe7,0x258ed10c7,0x2924adf05a2,0x2924aeed8e2,0x18c4324edc7,0x18c50fdc5c7,0x1c4eed8e2,0x258ed0e5a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := levelStepA_fast (nl := 237) (nx := s15_x_6) (decHints s15_P 2299 [0xd15f11430d00d01494919909094e1444,0x1b9b93e15130df2d0191331d1b4d0d30,0x71114191111b491d30d25f11130d22d3,0x1d1344d8f0d35f111803d49491889891,0x3b922d098813d71ef900d41d393b30da,0x30d0e6a30df0f8688834df98842d003d,0x30db1d494930d30d0e0d0909f0f7930d,0xa9a93e1441b441930d43df0f72d6a62d,0x977141191882d45f11193b61d212a611,0x8806d55f11193b34d5e10f5dbb999918,0xd0f0d090901feb55501f5557b5994955,0x5d3c96953993d08c2d01f06d582d19c1,0xbd696946d1bd36d084d693b3b1bd1d0e,0xd6992d193391d0c9c91bd1bd6969d0d1,0x303e3512d12d503316d3b115c2d1bd26,0x8b8d7900d83d303316d16d12d5a4d100,0x83db3de90b9333b933033b93856d7903,0x12a6178d78d144994e4303b9e8d79d4d,0x78dc3d19942a62a78db3d78d62aa4d59,0x512d12d512d8512d12d5166d592a678d,0xb590dea888dd4d88dea90d29188d88d1,0x33086d3030e4d2990dea88d88dc3d17,0x6d1a9902e8a2da2d94d0ea2dd0d94d30,0x88989171e14441b4438a2da2de4d94d6,0x911119805d65f1148f4d19191149491,0x939111193375f1110331033149fb3509,0x98998d7f4d3b0085f111003103130353,0x8c6de9e900303b6d003815d4b3b93098,0xd2f45d663e0d2f000609096696d500,0x5f1140bc6d2911190dea1539392e1191,0xe2f00609096605d500099099498e3d9,0x91a1aa6d6900f8d1a01a00e2fe3d6640,0x7f2de90f2fd6d1a0b43f2f31a3030c9c,0xde90007891e70003009bd770030031d7,0x211f22125911f2442441e077e6da3d55,0x7bd191e2bd22211f65d42a26eb2a955d,0xbd65d490d29852b39e6d297bd2929129,0x33039f9f93b033b938abd79f9390e297,0xd791119303b9f6d79f939819d0b933b9,0x115912a611d3dd3d1e1007d495510975,0xa1117d129d6195dd3d1104d6d3d1619d,0x3d9a11912a62a59f3dd3d62a9a9a19a9,0xe76d696930033069303027d592a6d3dd,0x393376d76d69692b04d190330e693330,0xa5d0003003039dada3b00300839dcaf9,0x9da7700300bbd77f93b1e059dcaf9398,0xa51e077f939869d00077891e70039303,0xe1d6a5837d00997e056a6a52e00ee1d6,0xb2ba5d242159fa4dbd089d5cbd1e0e1d,0xd2fa2b5d2fa9a19a9a4ced1bed2aed60,0x3911119222fa9a192a264a47d222a979,0xdcaf93b00a5f11100310030311303539,0xf939899d0003003039dada3b003008de,0x58fbd3e06a6a52e00e11d6a51e0fedca,0xe102cd3551391cdca11191e011d11d6a,0xfa118a9dfa11b99d1121a4d5911fafa1,0x2ebdfa9b29a9a19a9a112fd13cd211fd,0xec5dae5b9d257d2fafa9a11910cd22,0x93e0693e0c5dc5d553ba9d1950005550,0x69693b0fd190003000e693000ed2d696,0x977ababd01d393fd7dbb8d7700d2dd2d,0x941de98842f7884cd01b3b95fd094fdd,0xa3a09dd93a23de9d3a31d25de9c8d8e,0x3af9de967dd90a31d8931d7fdd90a49d,0x9f97756d01de93fd797d0a87dd9887cd,0xd7f989fd00da1b3b98fd09a7daa77daf,0x9f9870dcbd8daaf1d23d82adf93988af,0xadaaf1ddada89dabcdaaf1ddadaf939f,0xfd7742de2d0dd70dfcdaa8dcdf939883,0xade2d81dd0b933033b93a7d77033b934,0x9fd7906b0006b4cd79b1d52d303b9775,0xe93b06b003dd797ad52d8c7d06b2e06b,0x6b5cde9e961de90d7d4b0909e9e977e9,0x50d8883b1b1ddab19dccd2e9b3d1b6b2,0x3d9b27b0ad50d27dde96dd2e95ddbae9,0xdbaf7d50d89a96ad222dd9b2b5d250df,0x39f9f939f9f939f9f939f98dd208d29a,0x29295ad2980d29bbd4d299cd6b6fd80d,0x98e7bad29aad299dd80d5be7d89397ad,0xb10df6d7910d81dbbe8d7977d33d10d8,0x910f799dd10d5bdfd8973dd7977d59d7,0x8b1ad79007bd9d79c1dc9d9e09c9c,0x890020f3e010f79aadc9d5b4dd890b,0x3003008bb7d02d3007b6cdb2dd1d02d0,0xdd09cddfb66500c9c9bad02d5b8ad890,0xda0d2a66626a0da0d6662d649edd660d,0x40f630fa0d871d638da0d28d6c7d6637,0x26ada0d2a62a2a47d271d0ea0d650f66,0x6a56a2a6dad2a0da0dcad71d8b662a2a,0xa90d2945d0eb4d560f90d6a856a6a56a,0xdb4d3b28d7b5ea90d90d297adb4d90de,0x53d43dd5d992e0fdd1e090dea48d29b4,0x3d48dd5d3b38d995e053d53dd5d0000e,0xbbcbd175d614e42e770f7789740053d5,0x77880f1b4288ead658d144897cdd614d,0xed40dddd7dfb07d3ed24444949a0f889,0x1110ed15513958d80d3e11918d0f3ed0,0x9821f21d428de7d65d1c3d5b1121d21d,0x682d60d0f09eadfb6650e4a666994964,0x1f44041fb0d21f44dda9dfb26b0db0d6,0x3f21a0fb8ad2bb597a02ed0fad4aa95,0x1a92d1a300fbc90bdb2d1a1a6923f7a8,0xb5f141f7a31f404d7a66d591a27a7a1a,0xf614dcbaed195d614e4d5f5ddba6ba8,0x4f5f64a64ae5f618843f633f144a9a93,0xd73f19944a626dd3bd3cd213bd3bd14e,0x1e42a626f4aa95ddba806f183f23bd3b,0xa9a118a3f3ed93f451feb7ddeb17d3ed,0x1d193f173f18d133f21d19a9a19a9a19,0xc0d21d21d19141cadc0d18d21df7d0e2,0x43fb0d685d4a2a62a64a2a662a68861f,0x85d8b646208db0d57d285d0eb0d6a3f6,0xf64aeb2a9a922c3f14291f2b0db0d61f,0xa71f0dad1e28dd27a220d597a2b3f253,0x1a63f7a1a20d2f3f27a7a28d3f21a227,0x7a81f20d00b429b227d9b20e5b5983f2,0x19529aadc4d29e3d0ec4d01fe591f27a,0x292904f11969a1f29c4dc4d61f21f7b5,0x9bad2940d29d6d2940d1e698552b3939,0x40d40d2914f290e692940d71f048d1e2,0x9692940de4d29add0e40d5e692924f29,0x8d8e034f4e0a1f2940d40d81f31f0691,0x68d91f41f0099063d63d68d0e63dc2d6,0x990898924d793d1901a324d63d63da1f,0x3d464d0024d04f451f000324d43bbb99,0x9bb9999089898a70006930690f8d38a9,0x44f1e08a1969c3ffdd1e020f08a196,0xed03f0324d1e0c9c924db2d36d69324d,0x6d1a74d054f008a8a1e044f0024d14f2,0x6908a6969d3f2e0c9c98ab2d306938a3,0xe8a693000e6986d300e8a836f84d69,0x66f0034f08a8a190e69e3f13f30356f,0x3d73d60d0e73d46d60d00054f4e076f0,0x73d73d24f60df3f23f990007]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 83 = s15_d_7.length := by decide +kernel
def s15_d_8 : List (List Nat) := decSt W_tab 224 [0x2924aea40e2,0x2ff1290e2,0x2924adec5ce,0x7b4825590e2,0x2fc6490e2,0x9c1ba5590e2,0xb253590e2,0x2f05bb0e2,0x9fa6c90e2,0x2924adec5c6,0x2f05590e6,0x2f05591c9,0x2f0fec5ca,0x2924adec5c7,0x1c4dec5c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := levelStepA_fast (nl := 83) (nx := s15_x_7) (decHints s15_P 579 [0x4ed39717e19d0d400d30d44ed3940e19,0x98b4ed3950822d14949f2d30d7b58989,0x488a1d54ed39e5d11919f0d4e0d30d53,0x4901d312d0e494bd094bd344bd09400d,0x49494bd09b1d12d42d40e4909fb4bd49,0x107e449494499489891e434d41b461d3,0xe462d000d1d98d30c1d0133d3098d98d,0x431d31d4d0d482d043d098d98d72d11,0x91e089092d075e0191e03000e31d0443,0xed19193e031d31d06d2bdf5d44904909,0x490954d5ed49493e19333d0e495ed095,0xa39da191964d349495ed091919826d0e,0x393993d0da03956e19004000c1d0305d,0x9836d4904907b584d00055893974d070,0x190a4d01d35da39da19192e05da39191,0xb3d5da39191988c8d0539b8dda3953e,0x4d309866d705b23d3098e8d703df9d4d,0x915d7a6df988f4d00986d30993d0f95,0x96a0e49062d5bd095bde0d6ab6d025d,0xd6a8c6d0e4909f4d5bd1e4984d06a5bd,0x9944894d6d71e41b44949e3d05bd0945,0x4442d2a1e4a9a91e4f0d2e4f8d449499,0x4aa996da96a93b36d126d61a9a91f5d4,0x9d4a4abda949a8855d6a9a99bd1c6d6,0xa905d0ea93b46d9ac2d2a4a0ea9419d4,0xed8e1988f6d2aa9a9f3d9a89435d2a4a,0x90d539a6d6ed3953b5bb1d90d56ed396,0x9a1d58e998804d56ed395b9bd891945d,0x5b55d89990925d09b3d050e0b043d0e0,0x989007039d019027d04017d0090904d5,0xc9690082d03000ec941d694909999008,0x95d695b3be3d4e0b6d0c92e0690300c9,0xc913d69059d0c9c908a5d049d000c9c9,0x9d695b65d8903064d30c9c96961d300e,0x17d0c9c92]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 15 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 15) (nx := s15_x_8) (decHints s15_P 34 [0x3d1991d49190e8988d0dbb80e8900d19,0x1d8898913d1988e5dbb889f0d0e8980,0x88]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 10 := lowSearchA s15_B s15_l_9 (by decide +kernel)

def s16_T : Nat := 11502087481254191007
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceDA := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [1,2,4,8,16,128]
def s16_QM : List Nat := [32,64]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 0 3 6 2 4 1365 4095 s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,3,4,1,2]]
def s16_d_2 : List (List Nat) := decSt W_tab 224 [0x25dd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelNA s16_T 2 s16_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_2 : 1 = s16_d_2.length := by decide +kernel
def s16_d_3 : List (List Nat) := decSt W_tab 224 [0x3111d,0x311c9,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelNA s16_T 3 s16_d_3 := levelStepA_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 1 [0]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 3 = s16_d_3.length := by decide +kernel
def s16_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 5 [0x83810]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 5 := lowSearchA s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 3327647950551526958
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceDA := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32]
def s17_QM : List Nat := [1,16,64,128]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 0 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelNA s17_T 3 s17_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 4 := lowSearchA s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 11023291240018516218
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SlicePropA s18_R s18_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SlicePropA s18_R s18_T (3689348814741910323,4,[2,0,3]) := mkSliceA (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,4,[2,0,3])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,0)]),(1,[(2,0,0)]),(0,[]),(1,[(2,1,0)]),(0,[(2,1,0)]),(2,[]),(1,[])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[[]],[1,3,4,5,6,7,11,12,15],[0,2,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,2048,4096,32768]
def s18_QM : List Nat := [1,4,256,512,1024,8192,16384]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 7 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,6,7,10,8,0,9,1,3,4,5]]
def s18_d_3 : List (List Nat) := decSt W_tab 224 [0x2aec684]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelNA s18_T 3 s18_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelNA_nil s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_3 : 1 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := decSt W_tab 224 [0x2eb40e2,0x20345d8,0x2034958,0x2059549]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelNA s18_T 4 s18_d_4 := levelStepA_fast (nl := 1) (nx := s18_x_3) (decHints s18_P 1 [2]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 4 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := decSt W_tab 224 [0x1c4ea40e2,0x1c4dec5c6,0x20590e6,0x20591c9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelNA s18_T 5 s18_d_5 := levelStepA_fast (nl := 4) (nx := s18_x_4) (decHints s18_P 15 [0x9193080b853876582]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 4 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelNA s18_T 6 s18_d_6 := levelStepA_fast (nl := 4) (nx := s18_x_5) (decHints s18_P 22 [0x110032984001110011000229]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 7 := lowSearchA s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 12460524401540771052
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceDA := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,256,512,4096,16384]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_4 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelNA s19_T 4 s19_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelNA_nil s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 5 := lowSearchA s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 13599952493558414524
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceDA := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,128]
def s20_QM : List Nat := [1,2,64]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 0 7 5 3 8 4681 32767 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,1,5,2]]
def s20_d_3 : List (List Nat) := decSt W_tab 224 [0x31118,0x310e6,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelNA s20_T 3 s20_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelNA_nil s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 3 = s20_d_3.length := by decide +kernel
def s20_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelNA s20_T 4 s20_d_4 := levelStepA_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 5 [0x43210]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 5 := lowSearchA s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 7668058320836127338
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceDA := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,64]
def s21_QM : List Nat := [1,4,16,128]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 0 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,4,2,7,3]]
def s21_d_2 : List (List Nat) := decSt W_tab 224 [0x25a6,0x230]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelNA s21_T 2 s21_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelNA_nil s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_2 : 2 = s21_d_2.length := by decide +kernel
def s21_d_3 : List (List Nat) := decSt W_tab 224 [0xe9a2,0x25a2,0x310e6,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelNA s21_T 3 s21_d_3 := levelStepA_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 3 [0x80]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 4 = s21_d_3.length := by decide +kernel
def s21_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelNA s21_T 4 s21_d_4 := levelStepA_fast (nl := 4) (nx := s21_x_3) (decHints s21_P 6 [0x548120]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 5 := lowSearchA s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 4534631067787607790
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SlicePropA s22_R s22_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s22_QM : List Nat := [1,16,256,16384,32768]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 1 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelNA s22_T 5 s22_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x5e0]) s22_cfg (LevelNA_nil s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 6 := lowSearchA s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12681204150587666428
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SlicePropA s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,4096,16384]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 1 15 12 4 16 18764998447377 281474976710655 s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelNA s23_T 5 s23_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelNA_nil s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 6 := lowSearchA s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 12320910682756000508
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s24_QM : List Nat := [1,2,256,1024,4096,16384]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelNA s24_T 4 s24_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelNA_nil s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 5 := lowSearchA s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 11164593834433747696
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SlicePropA s25_R s25_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SlicePropA s25_R s25_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SlicePropA s25_R s25_T (18374966859414961920,6,[0,1,2]) := mkSliceA (w := 8) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SlicePropA s25_R s25_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(3689348814741910323,5,[2,0,3]),(17361641481138401520,5,[0,1,3]),(18374966859414961920,6,[0,1,2]),(14757395258967641292,4,[0,2,3])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(2,1,0)]),(1,[]),(2,[(2,0,0)]),(3,[(0,1,2),(2,0,0)]),(3,[(2,0,0),(2,1,0)]),(0,[(2,0,0)]),(0,[]),(0,[(2,1,0)]),(3,[(2,0,0),(2,2,0)]),(2,[]),(4,[]),(3,[(2,1,0),(0,3,2)]),(2,[(2,1,0)]),(3,[(2,1,0),(2,2,0)]),(3,[(0,0,2)]),(3,[]),(3,[(0,1,2)]),(3,[(2,0,0)]),(3,[(2,1,0)]),(1,[(2,0,0)]),(3,[(2,2,0)])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[[]],[4,5,6,7,9,11,12,15],[0,1,2,3,8,10,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,64,128,512,2048,4096,32768]
def s25_QM : List Nat := [1,2,4,8,256,1024,8192,16384]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 22 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[2,10,7,16,19,23,21,1,3,17,18,22,8,13,15,6],[14,24,25,26,20,0,5,9,11,12,28,4,27]]
def s25_d_4 : List (List Nat) := decSt W_tab 224 [0x2059577,0x2071feb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelNA s25_T 4 s25_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelNA_nil s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 2 = s25_d_4.length := by decide +kernel
def s25_d_5 : List (List Nat) := decSt W_tab 224 [0x1c4dec685,0x1c4dfbd69,0x205b5a6,0x2059549,0x203494b,0x20591f7,0x2040feb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelNA s25_T 5 s25_d_5 := levelStepA_fast (nl := 2) (nx := s25_x_4) (decHints s25_P 34 [0x880bf951283b09e95088e93980b788d9,0x8951089881a59ab1]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 7 = s25_d_5.length := by decide +kernel
def s25_d_6 : List (List Nat) := decSt W_tab 224 [0x1c4dec5fd,0x205b5a2,0x20590e6,0x20591c9,0x20345cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelNA s25_T 6 s25_d_6 := levelStepA_fast (nl := 7) (nx := s25_x_5) (decHints s25_P 88 [0x10000e5b11003b1525b3b16b2282b7b0,0x9732090efb7099974e2195b110099d91,0x59a979302e479504004a0002929b909a,0x666bc9b9493168ab4966498b4e144db]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 5 = s25_d_6.length := by decide +kernel
def s25_d_7 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelNA s25_T 7 s25_d_7 := levelStepA_fast (nl := 5) (nx := s25_x_6) (decHints s25_P 20 [0x33eb1a90fb22e31503332db20]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 8 := lowSearchA s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 11240874717076233215
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s26_B s16_B s16_L (by decide +kernel)
def s26_Z : List SliceDA := [(17361641481138401520,5,[0,1,3])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[0,1,2,3,4,5,6,7,8,9,11,12,15],[10,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1,2,4,8,16,32,64,128,256,512,2048,4096,32768]
def s26_QM : List Nat := [1024,8192,16384]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 1 7 13 3 8 78536544841 549755813887 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelNA s26_T 5 s26_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x6e0]) s26_cfg (LevelNA_nil s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 6 := lowSearchA s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 11077447642307559408
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,16,17),(1,20,22),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (1080880403494997760,5,[0,1,4]) := mkSliceA (w := 8) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SlicePropA s27_R s27_T (868082074056920076,4,[0,3,4]) := mkSliceA (w := 2) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SlicePropA s27_R s27_T (71777214294589695,5,[0,2,4,1]) := mkSliceA (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SlicePropA s27_R s27_T (723401728380766730,5,[1,3,4]) := mkSliceA (w := 1) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SlicePropA s27_R s27_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SlicePropA s27_R s27_T (2459565876494606882,5,[2,3,4]) := mkSliceA (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SlicePropA s27_R s27_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SlicePropA s27_R s27_T (3689348814741910323,6,[2,3,0,4]) := mkSliceA (w := 0) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SlicePropA s27_R s27_T (3689292520605548544,5,[2,0,3]) := mkSliceA (w := 16) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SlicePropA s27_R s27_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SlicePropA s27_R s27_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SlicePropA s27_R s27_T (1085102592571150095,8,[0,1,3,4]) := mkSliceA (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SlicePropA s27_R s27_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SlicePropA s27_R s27_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SlicePropA s27_R s27_T (217020518514230019,5,[3,0,4]) := mkSliceA (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SlicePropA s27_R s27_T (1085086035472220160,6,[0,1,3]) := mkSliceA (w := 16) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SlicePropA s27_R s27_T (17361376567555522560,5,[0,1,3]) := mkSliceA (w := 20) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceDA := [(1080880403494997760,5,[0,1,4]),(868082074056920076,4,[0,3,4]),(71777214294589695,5,[0,2,4,1]),(723401728380766730,5,[1,3,4]),(18446462603027742720,8,[0,1,2,3]),(2459565876494606882,5,[2,3,4]),(57421771435671756,4,[0,2,4]),(3689348814741910323,6,[2,3,0,4]),(3689292520605548544,5,[2,0,3]),(12297829382473034410,6,[1,2,3,4]),(14757395258967641292,5,[0,2,3,4]),(1085102592571150095,8,[0,1,3,4]),(17361641481138401520,6,[0,1,3,4]),(17294086455919964160,5,[0,1,4]),(217020518514230019,5,[3,0,4]),(1085086035472220160,6,[0,1,3]),(17361376567555522560,5,[0,1,3])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1),(0,4,3),(1,2,3)]),(5,[(1,0,1)]),(6,[]),(7,[(0,2,3),(1,4,0)]),(4,[(1,0,1),(1,4,2)]),(5,[(1,2,0)]),(8,[]),(5,[]),(4,[(1,0,1),(1,2,3)]),(9,[]),(10,[]),(4,[(1,0,1),(2,4,0)]),(9,[(2,3,0)]),(11,[(1,0,1),(0,4,3),(2,5,0)]),(7,[(0,2,3),(2,4,0)]),(5,[(2,2,0)]),(9,[(2,2,0)]),(4,[(1,0,1),(2,3,0)]),(5,[(2,1,0)]),(11,[(1,0,1),(0,4,3),(2,2,0)]),(12,[]),(4,[(0,0,3),(1,4,1),(1,2,3)]),(12,[(2,0,0)]),(13,[(2,0,0)]),(4,[(0,0,3),(1,4,2),(2,0,0)]),(4,[(0,0,3),(1,4,2),(2,1,0)]),(14,[]),(12,[(2,1,0)]),(4,[(0,0,3),(1,2,3),(0,1,5)]),(4,[(0,0,3),(1,2,3),(2,4,0)]),(4,[(0,0,3),(1,2,3),(2,0,0)]),(4,[(0,0,3),(1,2,3),(2,1,0)]),(4,[(0,0,3),(1,2,3),(2,5,0)]),(4,[(1,1,3),(0,0,4),(1,2,3)]),(4,[(1,1,3),(1,2,3),(2,0,0)]),(0,[(2,0,0)]),(4,[(1,1,3),(1,2,3),(2,1,0)]),(0,[(2,1,0)]),(11,[]),(4,[(1,2,3),(0,1,4),(2,0,0)]),(4,[(1,2,3),(0,1,4),(2,5,0)]),(4,[(1,2,3),(2,0,0),(1,5,3)]),(4,[(1,2,3),(2,0,0),(2,1,0)]),(4,[(1,2,3),(2,0,0),(2,3,0)]),(4,[(1,2,3),(2,0,0),(2,4,0)]),(4,[(1,2,3),(2,1,0),(0,5,3)]),(4,[(1,2,3),(2,1,0),(0,5,4)]),(4,[(1,2,3),(2,1,0),(2,3,0)]),(11,[(2,1,0),(2,2,0)]),(4,[(1,2,3),(2,1,0),(2,4,0)]),(4,[(1,2,3),(2,3,0),(1,5,1)]),(11,[(2,0,0),(2,1,0)]),(11,[(2,0,0),(2,1,0),(2,2,0)]),(4,[(2,0,0),(2,1,0),(2,3,0)]),(4,[(2,1,0),(0,4,3),(1,5,2)]),(15,[]),(4,[(0,0,1),(1,2,3)]),(7,[]),(11,[(0,0,1),(2,2,0)]),(13,[]),(4,[(0,0,1),(2,3,0)]),(4,[(2,3,0)]),(7,[(2,1,0)]),(4,[(1,0,1),(0,4,3)]),(4,[]),(4,[(1,0,1)]),(11,[(1,0,1),(2,2,0)]),(4,[(0,0,3),(1,4,1)]),(16,[]),(4,[(0,0,3),(1,4,2)]),(11,[(0,0,2)]),(4,[(0,0,3),(1,2,3)]),(4,[(0,0,3),(2,4,0)]),(11,[(0,0,2),(2,4,0)]),(4,[(0,0,3),(2,0,0)]),(4,[(2,0,0)]),(11,[(0,0,2),(2,1,0)]),(4,[(0,0,3),(2,1,0)]),(4,[(0,0,3),(2,3,0)]),(4,[(0,1,3),(1,2,3)]),(4,[(0,1,3),(2,3,0)]),(4,[(1,1,3),(0,0,4)]),(4,[(1,1,3),(1,2,3)]),(11,[(1,1,2),(2,0,0)]),(4,[(1,1,3),(2,0,0)]),(4,[(1,2,3),(2,0,0)]),(4,[(1,2,3),(2,1,0)]),(4,[(1,2,3),(2,3,0)]),(11,[(2,0,0),(2,2,0)]),(4,[(2,0,0),(2,3,0)]),(4,[(2,0,0),(1,4,3)]),(4,[(2,0,0),(2,1,0)]),(4,[(2,1,0),(2,3,0)]),(4,[(2,3,0),(1,4,1)]),(4,[(2,3,0),(1,4,0)]),(4,[(0,0,3)]),(4,[(1,0,3)]),(4,[(1,1,3)]),(4,[(1,2,3)]),(11,[(2,0,0)]),(4,[(2,1,0)]),(11,[(2,1,0)]),(11,[(2,2,0)])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[[]],[4,5,6,7,8,10,11,13,14,17,19,20,21,23,24,27,28,31],[0,1,2,3,16,18,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,256,1024,2048,8192,16384,131072,524288,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s27_QM : List Nat := [1,2,4,8,65536,262144,4194304,33554432,67108864,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 107 2047 18 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,11,13,6,3,61,30,5,24,2,10,39,42,72,1,68],[20,63,65,14,22,79,96,59,93,89,75,90,52,118,66,107],[108,124,125,97,109,112,31,117,120,121,122,41,126,128,129,74],[91,92,95,99,102,113,115,119,127,86,111,116,123,55,133,139],[142,143,149,101,104,8,110,12,114,21,33,36,44,48,49,53],[54,64,69,76,132,135,136,137,140,144,146,152,100,16,25,32],[37,40,46,47,60,71,73,80,82,85,130,87,134,141,145,147],[148,150,151,153,98,103,4,9,15,17,19,27,29,34,35,38],[43,45,50,51,56,57,58,62,67,77,78,81,83,84,131,88],[138,94,154,156,105,106,7,18,23,26,28,70,155,157,158,159]]
def s27_d_5 : List (List Nat) := decSt W_tab 224 [0x323e8c5ec,0x741281e4e2,0x209df460c,0x1dda84687,0x3ed42845ca,0x7a0d3460c,0x1dda845ec,0x1c577220c,0x258ed4a8a,0x31a87c5ec,0x2f745d1f4,0x2f7067186,0x2eefd35ac,0x2ef0ad56c,0x2efb6580c,0x2f7064657,0x2f707d18f,0x2f70a1fea,0x2f057200c,0x2f72a40e6,0x2eefd25ec,0x2efae01ec,0x2f706463d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelNA s27_T 5 s27_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x80]) s27_cfg (LevelNA_nil s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 23 = s27_d_5.length := by decide +kernel
def s27_d_6 : List (List Nat) := decSt W_tab 224 [0x298257d390a,0x29248dd392c,0x2f742c0e2,0x209fde4e2,0x671a02fd64e2,0x7a0f1e4e2,0x18c5db8460c,0x1c4dec60c,0x273b845ca,0x298276d28e2,0x29252e8c5ec,0x2f73808e2,0x29279185586,0x2f08a64e6,0x2f08a65c9,0x29826d35586,0x2f745d1d4,0x2f70645f4,0x2f7065586,0x2f7071989,0x2eefd19ac,0x2924adef186,0x292defad54a,0x2f7064601,0x2924adec657,0x2f71594e6,0x2f71595c9,0x29826d3468b,0x29826d392c6,0x29826d456c9,0x2f7081586,0x2f707ce8c,0x298257d0d4a,0x29248dd0d6c,0x2f74384e6,0x2f707d149,0x2f706494a,0x2f053496c,0x2f70645e2,0x29248dd100c,0x2f7071002,0x2f707ce0f,0x2f7070fea,0x2f054100c,0x2f72a40e2,0x2924ae29fea,0x2f1029fea,0x2924b02c0e6,0x292df13554a,0x292fe68c94a,0x2f0ef75c9,0x2924adec63d,0x292deed756a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelNA s27_T 6 s27_d_6 := levelStepA_fast (nl := 23) (nx := s27_x_5) (decHints s27_P 381 [0x4b48a81e82b4e4d7a193819776984019,0x82d0d3da348a87698744b348a82988ca,0x5d1b1b2da80b53d15d02d53dca05dab4,0x74b7a4807de0d35b221d8db3cb33e0d1,0x817d709474463d31d6969763d47763d0,0x73d077fa773d73d7045d3ea709845d38,0x40422df0d35a422dfa22d22d8190b019,0x5d10d73465d3336955d00d75a47755d7,0x3d46935d5a432d88f0d40e32d31d0406,0x397675d41e720d83d07720d7083d0698,0xb93d30d69768b693d7696919675d39,0x942d42d742d3662b393970985d1e734,0xb39397495d41e74400d03919bbea30d7,0x6b394396b5aa3d89a64a3d77a3d41d74,0xa09452d7b397b39439396b399a046b39,0xd01d62d01d6706662d6919619197b39a,0x3a5d336962d50d766962d69696696930,0xa9a06b5d339b6330d69a5dea341d09ea,0x84aaa09672d72d10d72d50d6eaeab5d4,0xd9a882d066940d82d61982d082d60d69,0x7096e5db9b9393940d48c5d37b1c98c5,0x3060dcb0e5d369]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 53 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := decSt W_tab 224 [0x29826d345f8,0x2400182ed390a,0x292deed390a,0x2924b1b40e2,0x1c4fd64e2,0x29826dec0e2,0x292e8f8c5ca,0x2924b1088e2,0x292791845d4,0x2f08a64e2,0x29826d345d4,0x2f70645d4,0x2924adec5f4,0x2924aded586,0x2924adf9989,0x292deed198a,0x2f0c6e0e2,0x29826d368c2,0x292df0ba9ca,0x2924adec601,0x2f71594e2,0x29cd75590e6,0x29cd75591c9,0x29826d3461a,0x29826d38d82,0x2f7081582,0x29826d345c6,0x2f707cce6,0x29826d345c9,0x2f707cdc9,0x2f70645ca,0x2f05345ec,0x2400182ed0d4a,0x292deed0d4a,0x2c0031590e6,0x2f0559549,0x2924adec94a,0x2f0fec94a,0x2924adec5e2,0x292deed0fea,0x2924adf9002,0x2924adf8fea,0x2f0ff8fea,0x2924b02c0e2,0x292df2a49ca,0x292fe68c5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelNA s27_T 7 s27_d_7 := levelStepA_fast (nl := 53) (nx := s27_x_6) (decHints s27_P 1092 [0x8c3d87a676c3d666c3d764f960960066,0x96a292d92d38988990f5d0b07a019819,0x94791909091949111506d2220bf5d6ac,0xe1d445e12e2a2d2212206d1981912ca1,0x776937b464e0d3448d0d1122da4421d3,0xb03f1dfa34343f9da7b40931d4ca194,0xd21112d37d335b23e0ddb39908db3cb3,0x319d3d3691b115a369798b52094911d3,0x478b99993f0d1970d099e3de3d045919,0x9094909090e590990909459594990909,0xa04f91936597b990090910d300d40990,0x72a2a195a3192a00320d0b0192a00192,0xd3aa49a0b02a32a7041d742a2a470d4,0x979b2d21909494919b950192a2a01d04,0x20202b2d1916d350d29a198b2db2d198,0x6d60d4150d21b20d41826d00d4f0d411,0x3d13240d3f3d36d182b310df3d363512,0x19204dfba91999099030b00202036d3f,0x9094909096e582911109095504d0360d,0x6f9646d1934629299900909551829290,0x99056d3890b0cb0cb046d0066719660,0x7914d5209491256d0319c956a0a91999,0x1d00024d069614d0011824d00114d111,0x1d6c2d700011d004906911d6006711d1,0x976d3934d4c2d3934d2e1211d11d1e06,0x6661d36291829b955b976d393934d15d,0x90dbf9594970d070d36296b36150e29,0xab665977646590908844d59590905909,0x41d076590906675959609090066f9649,0x6d6f2d709090590595960060e5909090,0x41b20d447f9409400443459590909008,0xa439454d394741a871d71a77741a4d2d,0x1d7494391a391e1a739f2d7c2d3971a1,0x36f93093664d196431a1a13d3991d398,0x84d3674d3633a23d873363661d3663a3,0x381d7ab61e3a873a3a7e2d740d363a36,0xd0037a0004900a4d2e03a3a94deaa1d,0x80d00a1d32b71d49000380d80d0000e8,0xe590000e59001d07b8a0909494e0980d,0x942391925959002b0b2b03d490905900,0xc9a98999038990d89390b071d8960d01,0x454d3942e1222890d7b20b890a893989,0xd51d51d5e1a0d4e196d3939412d996d4,0x150d2a0da0d833d51d51d51211ea0d81,0x91d0e390afbc90a3989d939394439a6d,0xa393990d39b6dc947d890a3933d0390a,0x90d390a0ac990dc90a0a8990d890b890,0x9098bb94958210a890d39b4dc905b239,0xe30b06b1965102964d1965b955291792,0x6b9611e94ac9536a36ae938a93990cb1,0x2b2b36152b2974d3629295565292957d,0xd0e93a1d34a3e9eb1e329e93663130d5,0xa6ae936a36a33e934a4a330d33e94a33,0xb9e9e94a4ab4dc90353e9e9c9e9e9c94,0xa4d0079ba5b90949490ba0cb0ba267d,0x5b2c919c4d1e0193c4d000ba005b9a6d,0xd019ba1e0ba0ba1977d30b1e0c4d0319,0xba0193b6]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 46 = s27_d_7.length := by decide +kernel
def s27_d_8 : List (List Nat) := decSt W_tab 224 [0x2924adec5f8,0x2924aea40e2,0x2924adec5d4,0x29f2f9590e2,0x2924adee8c2,0x29cd75590e2,0x2f707cce2,0x2924adec5c6,0x2f05590e6,0x2924adec5c9,0x2f05591c9,0x2924adec5ca,0x2f0fec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelNA s27_T 8 s27_d_8 := levelStepA_fast (nl := 46) (nx := s27_x_7) (decHints s27_P 557 [0xa644e5229121215225b5550555095495,0x2a2d2e2522292988a645512552929647,0xa4479221da2d1e2e1d22249211511515,0x49402d351a2d29d0d3442215222b344d,0xdb0d022242179b0db0d1931d09e0d99,0x2f0d0b0199948fa70d043b0d1019912b,0xe1243d203e2b0db0d20d070d410d100d,0x4112279243d200442249204411122521,0x1d09554958293e155255543d43d22004,0xa0661e5182929669a6655502e55b5554,0x1d5055651b1db1d2140d01016152929a,0x7929b1d0298b0296090ab601d000629b,0xd0924d083b3b4bb1d8b2e0660d550d1,0x9c0dc0df9c0dc0d0982b01d09af9c0dc,0x4921222c0df986d09f2d088861df9bbf,0x122d922200d2224222127922202229b2,0x4d24212d9d9871d4411d9d94461d444e,0x20ed9444dd4d4d9d9150d1d4d1d9d925,0x564d5554952515d9d9891dd4d481d149,0x62955560d55565558293e15555b52955,0x29574d5658292923d36618292966d2d6,0x29c1d296e2dc6d61c1dc1d110d165c1d,0x94d0502000c1d29884dc6d681d1495,0xaa0000ea90020d00038a790000904949,0x90084d32b71d00a9000f2d2e03a9a900,0x900e0b9902bcaa900d6d033d0a4d0a9a,0xa9a9d6d01b0b2b03d4909900e0b9]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 13 = s27_d_8.length := by decide +kernel
def s27_d_9 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9 : LevelNA s27_T 9 s27_d_9 := levelStepA_fast (nl := 13) (nx := s27_x_8) (decHints s27_P 31 [0xd49490e79821d49490e798ca494987a,0x797985a494988802d79794949d]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 10 := lowSearchA s27_B s27_l_9 (by decide +kernel)

def s28_T : Nat := 768704639702596812
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s28_B s8_B s8_L (by decide +kernel)
def s28_Z : List SliceDA := [(17361641481138401520,7,[0,1,3,4])]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SlicePropA s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[],[2,3,6,10,12,15,19,21,23,27],[0,1,4,8,18,20,26,28,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,64,1024,4096,32768,524288,2097152,8388608,134217728]
def s28_QM : List Nat := [1,2,16,256,262144,1048576,67108864,268435456,2147483648]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelNA s28_T 7 s28_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x11fe0]) s28_cfg (LevelNA_nil s28_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 8 := lowSearchA s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 1953184666628070171
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOKA s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceDA := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SlicePropA s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : TabsA := (s29_C.map (mkCutA s29_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsPA s29_R s29_T s29_t := mkTabsPA (cutsGoodA s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [1,2,8,16]
def s29_QM : List Nat := [4,32,64,128]
def s29_C16 := toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfgA s29_R s29_T s29_E s29_t 0 15 4 4 16 4369 65535 s29_PM s29_QM s29_C16 := mkDagCfgA s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4]]
def s29_d_3 : List (List Nat) := decSt W_tab 224 [0x31e02,0xc5fd,0x310e6,0x311c9,0xc5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelNA s29_T 3 s29_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelNA_nil s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_3 : 5 = s29_d_3.length := by decide +kernel
def s29_d_4 : List (List Nat) := decSt W_tab 224 [0x310e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelNA s29_T 4 s29_d_4 := levelStepA_fast (nl := 5) (nx := s29_x_3) (decHints s29_P 5 [0x88880]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowNA s29_R s29_T 5 := lowSearchA s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 10006869589752777439
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOKA s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SlicePropA s30_R s30_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceDA := [(3689348814741910323,5,[0,3,2])]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SlicePropA s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : TabsA := (s30_C.map (mkCutA s30_Z),[],[0,1,2,3,4,6,7,9,11,15],[5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsPA s30_R s30_T s30_t := mkTabsPA (cutsGoodA s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [1,2,4,8,16,64,128,512,2048,32768]
def s30_QM : List Nat := [32,256,1024,4096,8192,16384]
def s30_C16 := toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfgA s30_R s30_T s30_E s30_t 1 63 10 6 64 18300341342965825 1152921504606846975 s30_PM s30_QM s30_C16 := mkDagCfgA s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelNA s30_T 5 s30_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x6e0]) s30_cfg (LevelNA_nil s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowNA s30_R s30_T 6 := lowSearchA s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 9998143732328729280
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOKA s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SlicePropA s31_R s31_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SlicePropA s31_R s31_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceDA := [(14757395258967641292,4,[0,2,3]),(12297829382473034410,4,[1,3,2])]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SlicePropA s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s31_t : TabsA := (s31_C.map (mkCutA s31_Z),[[],[0,2]],[6,7,9,11,15],[0,1,2,3,4,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsPA s31_R s31_T s31_t := mkTabsPA (cutsGoodA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [64,128,512,2048,32768]
def s31_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfgA s31_R s31_T s31_E s31_t 2 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 := mkDagCfgA s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,2,3,5,0,7,9,14,4,18,10,12,8,13,21,23],[20,11,26,28,15,16,6,17,19]]
def s31_d_2 : List (List Nat) := decSt W_tab 224 [0x20fdec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelNA s31_T 2 s31_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelNA_nil s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_2 : 1 = s31_d_2.length := by decide +kernel
def s31_d_3 : List (List Nat) := decSt W_tab 224 [0x1969b4,0x2aed5ec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelNA s31_T 3 s31_d_3 := levelStepA_fast (nl := 1) (nx := s31_x_2) (decHints s31_P 2 [0x11]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_3 : 2 = s31_d_3.length := by decide +kernel
def s31_d_4 : List (List Nat) := decSt W_tab 224 [0x8a0410e2,0x2236dfd,0x205b5b4,0x2c744f4,0x2059230,0x205a189,0x2ceedca,0x2aed58a,0x1c4dec62c,0x205913a,0x2059549,0x2aec94a,0x2af8fea,0x2af0bca,0xad11aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelNA s31_T 4 s31_d_4 := levelStepA_fast (nl := 2) (nx := s31_x_3) (decHints s31_P 5 [0x32811]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_4 : 15 = s31_d_4.length := by decide +kernel
def s31_d_5 : List (List Nat) := decSt W_tab 224 [0x1c4dec5f8,0x1c4dec5fd,0x1c4dec5d4,0x20590f4,0x1c4f744e2,0x7a0d590e2,0x20591c9,0x1c4dec5ca,0x2aec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelNA s31_T 5 s31_d_5 := levelStepA_fast (nl := 15) (nx := s31_x_4) (decHints s31_P 28 [0x4b607eb9b054db829db36eb5eb3cb881,0xb8ab049]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 9 = s31_d_5.length := by decide +kernel
def s31_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelNA s31_T 6 s31_d_6 := levelStepA_fast (nl := 9) (nx := s31_x_5) (decHints s31_P 22 [0x8688b6b4eb084b4ab48ab081b0201]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowNA s31_R s31_T 7 := lowSearchA s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 200976200024851146
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOKA s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SlicePropA s32_R s32_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SlicePropA s32_R s32_T (71777214294589695,4,[1,0,2]) := mkSliceA (w := 0) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(71777214294589695,4,[1,0,2])]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SlicePropA s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[(2,2,0)])]
def s32_t : TabsA := (s32_C.map (mkCutA s32_Z),[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsPA s32_R s32_T s32_t := mkTabsPA (cutsGoodA s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,64,128,512]
def s32_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfgA s32_R s32_T s32_E s32_t 7 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 := mkDagCfgA s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,2,7,8,9,13,14,3,10,11,12,4,15,5,16,17],[6,1,18]]
def s32_d_4 : List (List Nat) := decSt W_tab 224 [0x2ce4da2,0x2ce29c9,0xcba9cb,0x205d982,0x668290e2,0x668291c9,0x2040feb,0x2af8fea,0x205917a,0x2034e3a,0xad11aa,0x2aec68f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelNA s32_T 4 s32_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelNA_nil s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 12 = s32_d_4.length := by decide +kernel
def s32_d_5 : List (List Nat) := decSt W_tab 224 [0x1c4dee9a2,0x1dba810e2,0x2aee8c2,0xc515590e2,0x7a0d590e2,0x1c4dec5c9,0x20591c9,0x1c4dec5cb,0x20345cb,0x2aec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelNA s32_T 5 s32_d_5 := levelStepA_fast (nl := 12) (nx := s32_x_4) (decHints s32_P 35 [0x49b598852b0392b3888317218189920,0x1b64b08982b53b]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 10 = s32_d_5.length := by decide +kernel
def s32_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelNA s32_T 6 s32_d_6 := levelStepA_fast (nl := 10) (nx := s32_x_5) (decHints s32_P 17 [0xcb1888ab007b1841824e0]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowNA s32_R s32_T 7 := lowSearchA s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 9847926460842171632
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOKA s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SlicePropA s33_R s33_T (18374966859414961920,6,[1,0,2,4]) := mkSliceA (w := 8) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SlicePropA s33_R s33_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s33_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SlicePropA s33_R s33_T (14355442858917939,4,[0,2,4]) := mkSliceA (w := 0) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SlicePropA s33_R s33_T (1085102592571150095,7,[0,1,3,4]) := mkSliceA (w := 0) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SlicePropA s33_R s33_T (3689348814741910323,7,[2,0,4,3]) := mkSliceA (w := 0) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SlicePropA s33_R s33_T (281470681808895,5,[1,2,3,0]) := mkSliceA (w := 0) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SlicePropA s33_R s33_T (17294086455919964160,4,[1,0,4]) := mkSliceA (w := 12) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SlicePropA s33_R s33_T (723401728380766730,4,[1,4,3]) := mkSliceA (w := 1) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SlicePropA s33_R s33_T (187647121205930,4,[1,2,3]) := mkSliceA (w := 1) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SlicePropA s33_R s33_T (12297829382473034410,5,[1,2,4,3]) := mkSliceA (w := 1) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SlicePropA s33_R s33_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SlicePropA s33_R s33_T (3472328296227680304,5,[0,4,3]) := mkSliceA (w := 4) s33_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SlicePropA s33_R s33_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s33_B s6_B s6_L (by decide +kernel)
def s33_Z : List SliceDA := [(18374966859414961920,6,[1,0,2,4]),(17361641481138401520,6,[0,1,3,4]),(14355442858917939,4,[0,2,4]),(1085102592571150095,7,[0,1,3,4]),(3689348814741910323,7,[2,0,4,3]),(281470681808895,5,[1,2,3,0]),(17294086455919964160,4,[1,0,4]),(723401728380766730,4,[1,4,3]),(187647121205930,4,[1,2,3]),(12297829382473034410,5,[1,2,4,3]),(14757395258967641292,5,[0,2,3,4]),(3472328296227680304,5,[0,4,3]),(57421771435671756,4,[0,2,4])]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SlicePropA s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,1,3)]),(2,[]),(3,[(0,0,2),(1,4,3)]),(4,[(0,1,3),(0,1,2)]),(4,[(0,1,3),(1,0,2)]),(1,[(2,0,0)]),(4,[(0,1,3),(2,1,0)]),(5,[]),(1,[(2,3,0)]),(4,[(0,1,3),(2,2,0)]),(6,[]),(1,[(1,0,3)]),(4,[(1,1,2),(1,0,2)]),(3,[]),(7,[]),(8,[]),(4,[(1,0,2),(2,1,0)]),(4,[(1,0,2),(2,3,0)]),(4,[(1,0,2),(2,2,0)]),(3,[(2,3,0)]),(0,[(2,1,0)]),(9,[]),(4,[(2,1,0),(2,3,0)]),(3,[(2,0,0),(2,2,0)]),(4,[(2,1,0),(2,2,0)]),(3,[(2,0,0),(2,3,0)]),(3,[(2,2,0)]),(3,[(2,2,0),(2,3,0)]),(0,[(2,3,0)]),(4,[(2,3,0),(2,2,0)]),(4,[]),(10,[]),(4,[(0,1,3)]),(3,[(0,0,2)]),(3,[(0,0,3)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(11,[]),(3,[(0,2,3)]),(4,[(2,1,0)]),(3,[(2,0,0)]),(12,[]),(4,[(2,3,0)]),(4,[(2,2,0)])]
def s33_t : TabsA := (s33_C.map (mkCutA s33_Z),[[]],[4,5,7,10,11,12,14,17,19,21,27,31],[0,1,2,3,8,13,18,20,26,29])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsPA s33_R s33_T s33_t := mkTabsPA (cutsGoodA s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,32,128,1024,2048,4096,16384,131072,524288,2097152,134217728,2147483648]
def s33_QM : List Nat := [1,2,4,8,256,8192,262144,1048576,67108864,536870912]
def s33_C16 := toC16 s33_t.cuts
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfgA s33_R s33_T s33_E s33_t 46 1023 12 10 1024 (ofL [1127000493261825,1127000493261825]) (ofL [1152921504606846975,1152921504606846975]) s33_PM s33_QM s33_C16 := mkDagCfgA s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[9,0,17,1,15,23,32,3,16,45,41,21,12,39,50,51],[52,53,48,22,33,46,49,28,47,30,54,55,43,2,7,10],[13,14,18,20,26,29,36,37,38,56,57,58,42,59,60,61],[62,4,5,6,8,11,19,24,25,27,31,34,35,40,44,63]]
def s33_d_5 : List (List Nat) := decSt W_tab 224 [0x1bcd424ce2,0x7a2d524ce2,0x38480590e6,0x1c4dec691,0x1b96fd45ca,0x1b904a494a,0x1b8d9d10c7,0x258f020c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelNA s33_T 5 s33_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelNA_nil s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 8 = s33_d_5.length := by decide +kernel
def s33_d_6 : List (List Nat) := decSt W_tab 224 [0x3140305590e2,0x38480590e2,0x2924aded054,0x181e425345d4,0x2924aded586,0x18c42ed1987,0x292deed144a,0x1b96fecce2,0x7b482fec5ca,0x1b904bcce6,0x1b904a45ca,0x1b8ef345c7,0x292deed0d4a,0x2f0fec94a,0x1c4dec947,0x292deed10c7,0x258ed10c7,0x18c42ed0e5a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelNA s33_T 6 s33_d_6 := levelStepA_fast (nl := 8) (nx := s33_x_5) (decHints s33_P 81 [0x8888c0da983b3d93b1e978780a883d91,0x49693b6a2791b48809698a09699a8888,0xd1579839891b248b7a4004989e0d794,0xda21d99018da89f9998fb057b2998f]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_6 : 18 = s33_d_6.length := by decide +kernel
def s33_d_7 : List (List Nat) := decSt W_tab 224 [0x2924adec5d4,0x2924adec5ce,0x7b4825590e2,0x1b904bcce2,0x2926fb990e2,0x2924adec5c6,0x2f05590e6,0x2f0fec5ca,0x2924adec5c7,0x1c4dec5c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelNA s33_T 7 s33_d_7 := levelStepA_fast (nl := 18) (nx := s33_x_6) (decHints s33_P 242 [0x141d76971e9131d17a9118d970337486,0xd050ebeafa200fa05abea21033048679,0x2028b59eb522a09db518834998095600,0x20d010d4959593a2331b0332e5933399,0x292515348601051d7211030341865033,0x928b95095295230d0929229525695095,0xd09297b683b2bb40d094b092921e290,0xf94a74a70b8949f94a76e160d250db94,0x734408652870deb4961d7830d6110d49,0xb0190270d391921a020d0ab019019201,0x960d26039392e1927922b219071d039a,0x80d7b3939191]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_7 : 10 = s33_d_7.length := by decide +kernel
def s33_d_8 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelNA s33_T 8 s33_d_8 := levelStepA_fast (nl := 10) (nx := s33_x_7) (decHints s33_P 25 [0x88991446687918e91e44e680a1d94466]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowNA s33_R s33_T 9 := lowSearchA s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 623758066183571624
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOKA s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceDA := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SlicePropA s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : TabsA := (s34_C.map (mkCutA s34_Z),[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsPA s34_R s34_T s34_t := mkTabsPA (cutsGoodA s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [8,32,128,2048]
def s34_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfgA s34_R s34_T s34_E s34_t 0 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 := mkDagCfgA s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_4 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelNA s34_T 4 s34_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelNA_nil s34_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowNA s34_R s34_T 5 := lowSearchA s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 12605767705760411376
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOKA s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SlicePropA s35_R s35_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SlicePropA s35_R s35_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SlicePropA s35_R s35_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s35_B s20_B s20_L (by decide +kernel)
def s35_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(3689348814741910323,4,[0,2,3]),(14757395258967641292,5,[0,2,3])]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SlicePropA s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(0,[]),(2,[(2,1,0)]),(0,[(2,1,0)]),(0,[(2,2,0)]),(2,[(2,2,0)])]
def s35_t : TabsA := (s35_C.map (mkCutA s35_Z),[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsPA s35_R s35_T s35_t := mkTabsPA (cutsGoodA s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,32,64,128,512,1024,2048,8192,32768]
def s35_QM : List Nat := [1,2,4,8,256,4096,16384]
def s35_C16 := toC16 s35_t.cuts
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfgA s35_R s35_T s35_E s35_t 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s35_PM s35_QM s35_C16 := mkDagCfgA s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[3,2,8,0,1,9,10,4,13,6,7,11,12,5,14,15]]
def s35_d_3 : List (List Nat) := decSt W_tab 224 [0x303cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelNA s35_T 3 s35_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelNA_nil s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_3 : 1 = s35_d_3.length := by decide +kernel
def s35_d_4 : List (List Nat) := decSt W_tab 224 [0x276e382,0x222a9cb,0x2ce29ca,0x1c4dec62c,0x20411f5,0xad11aa,0x2059132,0x2af0bca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelNA s35_T 4 s35_d_4 := levelStepA_fast (nl := 1) (nx := s35_x_3) (decHints s35_P 1 [2]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_4 : 8 = s35_d_4.length := by decide +kernel
def s35_d_5 : List (List Nat) := decSt W_tab 224 [0x205b4c2,0x1c4f744e2,0x7a0d590e2,0x1c4dec5cb,0x20345cb,0x1c4dec5ca,0x2aec5ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelNA s35_T 5 s35_d_5 := levelStepA_fast (nl := 8) (nx := s35_x_4) (decHints s35_P 33 [0x3b62b187b70b05876b74407b18583233,0x4b81b081929]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_5 : 7 = s35_d_5.length := by decide +kernel
def s35_d_6 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelNA s35_T 6 s35_d_6 := levelStepA_fast (nl := 7) (nx := s35_x_5) (decHints s35_P 16 [0x8887b110085121e15e0]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowNA s35_R s35_T 7 := lowSearchA s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 3080509149960743616
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOKA s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SlicePropA s36_R s36_T (12297829382473034410,5,[3,1,2]) := mkSliceA (w := 1) s36_B s21_B s21_L (by decide +kernel)
def s36_Z : List SliceDA := [(12297829382473034410,5,[3,1,2])]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SlicePropA s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : TabsA := (s36_C.map (mkCutA s36_Z),[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsPA s36_R s36_T s36_t := mkTabsPA (cutsGoodA s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [64,128,512,2048,8192]
def s36_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s36_C16 := toC16 s36_t.cuts
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfgA s36_R s36_T s36_E s36_t 1 2047 5 11 2048 17600780175361 36028797018963967 s36_PM s36_QM s36_C16 := mkDagCfgA s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelNA s36_T 5 s36_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x5e0]) s36_cfg (LevelNA_nil s36_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowNA s36_R s36_T 6 := lowSearchA s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 11000882119297399808
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOKA s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SlicePropA s37_R s37_T (17361376567555522560,6,[0,1,3]) := mkSliceA (w := 20) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SlicePropA s37_R s37_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s37_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SlicePropA s37_R s37_T (17361641481138401520,8,[0,1,3,4]) := mkSliceA (w := 4) s37_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SlicePropA s37_R s37_T (3689292520605548544,5,[2,0,3]) := mkSliceA (w := 16) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SlicePropA s37_R s37_T (18374686483949813760,5,[0,1,2]) := mkSliceA (w := 24) s37_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SlicePropA s37_R s37_T (2459565876494606882,5,[2,4,3]) := mkSliceA (w := 1) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SlicePropA s37_R s37_T (18374966859414961920,7,[1,0,2,4]) := mkSliceA (w := 8) s37_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SlicePropA s37_R s37_T (3472328296227680304,5,[3,0,4]) := mkSliceA (w := 4) s37_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SlicePropA s37_R s37_T (6148914691236517205,5,[3,2,1,4]) := mkSliceA (w := 0) s37_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SlicePropA s37_R s37_T (868082074056920076,4,[0,3,4]) := mkSliceA (w := 2) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SlicePropA s37_R s37_T (12297829382473034410,7,[1,2,4,3]) := mkSliceA (w := 1) s37_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SlicePropA s37_R s37_T (11574427654092267680,5,[1,3,4]) := mkSliceA (w := 5) s37_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SlicePropA s37_R s37_T (1085102592571150095,7,[0,1,3,4]) := mkSliceA (w := 0) s37_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SlicePropA s37_R s37_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SlicePropA s37_R s37_T (6124988953138320640,4,[2,1,4]) := mkSliceA (w := 8) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_15 : SlicePropA s37_R s37_T (723401728380766730,4,[1,4,3]) := mkSliceA (w := 1) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_16 : SlicePropA s37_R s37_T (3689348814741910323,6,[2,0,4,3]) := mkSliceA (w := 0) s37_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_17 : SlicePropA s37_R s37_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s37_B s6_B s6_L (by decide +kernel)
def s37_Z : List SliceDA := [(17361376567555522560,6,[0,1,3]),(17294086455919964160,5,[0,1,4]),(17361641481138401520,8,[0,1,3,4]),(3689292520605548544,5,[2,0,3]),(18374686483949813760,5,[0,1,2]),(2459565876494606882,5,[2,4,3]),(18374966859414961920,7,[1,0,2,4]),(3472328296227680304,5,[3,0,4]),(6148914691236517205,5,[3,2,1,4]),(868082074056920076,4,[0,3,4]),(12297829382473034410,7,[1,2,4,3]),(11574427654092267680,5,[1,3,4]),(1085102592571150095,7,[0,1,3,4]),(18446462603027742720,7,[0,1,2,3]),(6124988953138320640,4,[2,1,4]),(723401728380766730,4,[1,4,3]),(3689348814741910323,6,[2,0,4,3]),(13889313184910721216,4,[0,3,4])]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SlicePropA s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_17
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2),(0,1,2)]),(2,[(0,0,3),(0,1,3),(2,4,0),(2,2,0),(1,7,5)]),(2,[(0,0,3),(0,1,3),(2,4,0)]),(2,[(0,0,3),(0,1,3),(2,2,0)]),(3,[(0,0,2)]),(2,[(0,0,3),(0,1,3),(2,4,0),(2,2,0)]),(2,[(0,0,3),(0,1,3),(2,2,0),(1,6,5)]),(4,[]),(3,[(2,2,0)]),(5,[]),(2,[]),(6,[]),(7,[]),(3,[]),(8,[]),(9,[]),(1,[]),(10,[(2,3,0)]),(5,[(0,0,2)]),(1,[(2,1,0)]),(6,[(2,0,0)]),(2,[(2,1,0),(2,2,0)]),(2,[(0,0,3),(1,4,1),(0,1,3)]),(10,[(0,3,2)]),(11,[]),(1,[(0,0,2)]),(10,[(0,1,3)]),(2,[(0,0,3),(2,4,0)]),(10,[(2,2,0)]),(12,[(0,0,3)]),(13,[]),(2,[(0,0,3),(2,2,0)]),(2,[(0,0,3),(0,4,2),(0,1,3)]),(2,[(0,0,3),(2,1,0)]),(14,[]),(3,[(2,1,0)]),(5,[(2,1,0)]),(2,[(0,0,3),(0,1,2),(2,4,0)]),(12,[(0,0,3),(0,1,3)]),(10,[]),(13,[(0,2,3),(1,0,4)]),(12,[(0,0,3),(2,4,0)]),(13,[(0,2,3),(2,0,0)]),(6,[(0,1,3),(2,0,0)]),(12,[(0,0,3),(2,1,0)]),(2,[(0,0,3),(0,2,3),(2,4,0)]),(4,[(2,0,0)]),(2,[(0,0,3),(0,2,3),(2,1,0)]),(4,[(2,1,0)]),(2,[(0,0,3),(2,4,0),(2,1,0)]),(15,[]),(13,[(2,0,0),(0,4,2)]),(2,[(0,0,3),(2,4,0),(2,2,0)]),(2,[(0,0,3),(2,1,0),(0,5,2)]),(2,[(0,0,3),(2,1,0),(2,2,0)]),(2,[(0,1,2),(2,0,0),(2,3,0)]),(1,[(0,1,2)]),(5,[(2,2,0)]),(16,[(2,3,0)]),(2,[(0,1,3),(2,2,0),(1,5,4)]),(16,[]),(12,[]),(1,[(2,0,0)]),(1,[(2,2,0)]),(6,[(2,1,0),(2,0,0)]),(12,[(2,0,0),(2,1,0)]),(12,[(2,0,0),(2,3,0)]),(12,[(2,1,0),(2,3,0)]),(2,[(2,0,0),(2,1,0),(0,5,2)]),(2,[(2,0,0),(2,1,0),(2,2,0)]),(13,[(2,0,0)]),(2,[(2,0,0),(2,1,0),(2,3,0)]),(2,[(2,0,0),(2,2,0),(2,3,0)]),(6,[(2,0,0),(0,4,2)]),(2,[(2,1,0),(0,4,2),(2,3,0)]),(2,[(2,1,0),(2,2,0),(2,3,0)]),(12,[(0,0,1)]),(2,[(0,0,1),(2,2,0)]),(6,[(1,1,0)]),(2,[(0,0,2),(0,4,3)]),(2,[(0,0,2),(0,0,3)]),(2,[(0,0,2),(2,4,0)]),(2,[(0,0,2),(2,1,0)]),(2,[(0,0,2),(2,3,0)]),(17,[]),(2,[(0,0,3),(0,1,2)]),(2,[(0,0,3),(1,4,1)]),(2,[(0,0,3),(0,4,2)]),(6,[(2,1,0)]),(2,[(0,1,2),(2,0,0)]),(2,[(0,1,2),(2,3,0)]),(12,[(0,1,3)]),(2,[(0,1,3),(2,2,0)]),(12,[(2,0,0)]),(12,[(2,1,0)]),(10,[(0,1,3),(2,2,0)]),(12,[(2,3,0)]),(2,[(0,2,3),(2,0,0)]),(2,[(0,2,3),(2,1,0)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,0,0),(2,3,0)]),(2,[(2,1,0),(0,4,2)]),(12,[(2,2,0)]),(2,[(2,1,0),(2,3,0)]),(10,[(2,3,0),(2,2,0)]),(2,[(2,2,0),(2,3,0)]),(2,[(0,0,2)]),(2,[(0,1,2)]),(2,[(2,0,0)]),(2,[(2,1,0)]),(2,[(2,2,0)])]
def s37_t : TabsA := (s37_C.map (mkCutA s37_Z),[[]],[10,11,12,13,14,17,19,21,27,28,31],[1,2,3,5,6,8,9,16,18,20,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsPA s37_R s37_T s37_t := mkTabsPA (cutsGoodA s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [1024,2048,4096,8192,16384,131072,524288,2097152,134217728,268435456,2147483648]
def s37_QM : List Nat := [2,4,8,32,64,256,512,65536,262144,1048576,16777216,33554432,67108864,536870912,1073741824]
def s37_C16 := toC16 s37_t.cuts
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfgA s37_R s37_T s37_E s37_t 113 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s37_PM s37_QM s37_C16 := mkDagCfgA s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[10,8,14,0,61,35,12,13,40,31,16,15,21,11,5,17],[62,9,71,25,37,89,19,59,47,58,36,18,28,29,44,116],[117,113,22,34,30,32,126,49,114,115,118,26,121,124,125,1],[119,120,27,123,129,135,138,140,141,142,3,24,128,130,51,133],[134,137,65,139,4,122,127,131,86,149,151,100,101,102,107,109],[111,112,7,43,132,136,74,143,144,145,147,148,150,152,154,156],[157,158,161,162,95,97,105,110,23,39,57,60,84,87,146,153],[155,90,91,159,160,93,94,164,165,166,96,167,169,170,171,176],[106,108,20,45,46,48,50,53,54,55,63,64,73,78,80,81],[82,88,92,163,98,168,103,172,173,175,2,6,33,38,41,42],[52,56,66,67,68,69,70,72,75,76,77,79,83,85,99,104],[174]]
def s37_d_4 : List (List Nat) := decSt W_tab 224 [0x1c4ded0db,0x1665d3ce,0x2cc3b6e,0x232cbe0,0x279ffe0,0x3017500]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelNA s37_T 4 s37_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s37_P 3 [0x883]) s37_cfg (LevelNA_nil s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_4 : 6 = s37_d_4.length := by decide +kernel
def s37_d_5 : List (List Nat) := decSt W_tab 224 [0x1c55634ee,0x2924adec65b,0x1c52853ce,0x1d8696bce,0x1c4fbebe0,0x1c4ebd4de,0x2726e544a,0x304b5c4ee,0x1c557cbce,0x21699d3ce,0x232cbce,0x1d84c53e0,0x1c2e9647f,0x258f9640a,0x30174ee,0x2f0b30449,0x2f082bd00,0x2f06be009,0x1e9b9ac09,0x2f0c9f100,0x2f06b6f29,0x2f055ac22,0x2f11687ea,0x2f05d5616,0x1ec654947,0x1d8501fe7,0x2f0573616,0x1c4e2b5c7,0x25c4becc7,0x1c3a15347]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelNA s37_T 5 s37_d_5 := levelStepA_fast (nl := 6) (nx := s37_x_4) (decHints s37_P 38 [0x70d83300dc1d10d21d00d70d00d39a9a,0xd88a2d10d37d887a70d70d697a3692b,0x87aa2d89920da2d4b7]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_5 : 30 = s37_d_5.length := by decide +kernel
def s37_d_6 : List (List Nat) := decSt W_tab 224 [0x2924b1088ee,0x2924b5634e2,0x18c6e77c5c7,0x2924adfddc9,0x2924ae8c989,0x2924adec693,0x2924adfb589,0x18c42ed3587,0x18c43a657e7,0x2924b2844e2,0x292f86145ca,0x292726545ce,0x2925e4d1449,0x1ac825f9449,0x2924adfa409,0x2924adf9462,0x292dfa1bfea,0x1c4fbebce,0x2924b2844ee,0x18c5c7fe4ee,0x2925e695cee,0x1ac827bdcee,0x2924afbdd00,0x2924aded0de,0x292f861504a,0x2924b57bcee,0x18c42f954a2,0x2924ae90dc9,0x2f055b4e0,0x1d84c53ce,0x18c42f95460,0x1c4ded3e0,0x258f9544a,0x2f0b2f8ee,0x2f082bcee,0x2f06bc500,0x2f06bd049,0x1e9b99100,0x1e9b99c49,0x2924ae8d409,0x2f053607f,0x2f055ac09,0x2f0fee00a,0x2f0559c62,0x2f108bfea,0x1c4fe2d47,0x2f082cbc2,0x2f15174e2,0x2f082bce6,0x2f082bdc9,0x1ec6545c7,0x2f06bc949,0x1d84c4947,0x1d84d0fe7,0x2926fb99549,0x2f0559562,0x2f1029fea,0x1c4e29fe7,0x258f020c7,0x2f05425f7,0x2efae142a,0x2f0542616,0x1c4dfa5c7,0x2599decc7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelNA s37_T 6 s37_d_6 := levelStepA_fast (nl := 30) (nx := s37_x_5) (decHints s37_P 422 [0xb74b080b7987b13b59688700d8599a9a,0x1d310d080d04d20d08810d33bb000886,0xd8884a8a31d30a0d90d30d7adb090d3,0x2a05582a058847d36b9a9a340d3ada82,0xd696950d1b0d14d6911694b7aa0d850b,0x1d1ec960d6b5a21d21d8a5a14d009114,0x80d8b11e1d81ea21dc94b1950dc921d2,0xd1d530d5c1d9999ea19c1dc1d993bc1d,0xc0d30d30d3b0d0e6930d4b530d41d553,0x6b577d51d3550d5c0db9556930d30d69,0x955c99b555696ab5d51d36a41d696a69,0x86a8d5df1d196a6a02b6a0258c5df1d1,0x1d2afb571d394a560d561d395c2de5d0,0xf5d3a2e52ad0de5d039851d0c971dc98,0x6d81d120e6a06d2d2d0af5dd0d139ea,0x9208b82a9916dd0d1016d0e996a9926a,0x1d11a6924d24d7e9377b0d69e90a97dc,0xde9894b0e9b134d481a34d11b24df91e,0x931e692b29e989769292989791d26d26,0xde0da1da7d74be9a1de936d36d6991d8,0xc7de0d37fa69690ab7de0d3b90a91db2,0x9501a1a5b1af0da1d6b452aa1d0b1dfa,0x6d0e0a01df7d2a90e0df0d82a01de7d4,0xf9e2d2e2d01b72871b72946d01d1a954,0xd2211de2db1d299b69d2d991af9aa499,0x18d01d12ab99fa9999fa08df0d14fa11]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_6 : 64 = s37_d_6.length := by decide +kernel
def s37_d_7 : List (List Nat) := decSt W_tab 224 [0x2925e4c45f8,0x292deed390a,0x24001ae77c5d4,0x2924b1088e2,0x2924adec622,0x2924aded054,0x2924adec5f4,0x2924adf9989,0x18c42ed1987,0x240019c6145ce,0x2924afbdce2,0x2924afe29ce,0x2925e4c45ce,0x1ac825ec5ce,0x2924adec5e0,0x2924adf9449,0x292deed144a,0x2924afbdcee,0x2924aded0a2,0x2f055b4ce,0x1c4ded3ce,0x2f06bc4ee,0x1e9b990ee,0x2924aded060,0x2f0559100,0x2f0559c49,0x2f0fed04a,0x2f055b4c6,0x2f0559294,0x1c4fe29c7,0x2925e4c53c2,0x292def949ca,0x2f082bce2,0x2f06bc4e6,0x2925e4c45c9,0x2f06bc5c9,0x1d84c45c7,0x2926fb990e6,0x2926fb991c9,0x2f0559549,0x2f0fec94a,0x1c4dec947,0x2924adec5e2,0x292deed0fea,0x2f0541017,0x2924adf9002,0x2f05591e2,0x2f0ff8fea,0x1c4df8fe7,0x258ed10c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelNA s37_T 7 s37_d_7 := levelStepA_fast (nl := 64) (nx := s37_x_6) (decHints s37_P 1217 [0x792e5669528d7577757b93867792b789,0x9009a096089956df9550956d53a51579,0x398929410d38d294b00291900d609598,0x399a0619611166d7a395b1166d115959,0x9465b1176d8a395b110176d613919113,0xd80d393b5586d395391920d092b59893,0x48d080d09498a0027a7299b04090d586,0xd5a90d091144d11344d10d2111940d49,0x1e027bfb2190009307bfb258d0144d40,0x42b0d294b002919090906d1d59592989,0x95891b72102d005112e0105006177550,0x1ca60d5519b150d3311a0d5a0d561797,0xb113ea551103111091338b2610960933,0x9539cb39cb39091b6559898939394eb5,0x41d00040a954ae1d393b550b54aa9393,0xdba0e1d09860d0008a0bb497a77ba4b0,0x5091ada113a53a5797955b0d53e162c0,0x2d1f1d3354dca51d202254d021dac0d5,0x33939e0d0291d54dd2d28871d190909c,0x2d5201196df0d395b11b1d196d11db3,0x102d02d2001d5212221112002201102d,0x30002e31e03331b1d33351d000900221,0xa691164dca571d513d1331e08f2d311d,0x311caca12d6933d5311e311d311123dc,0x3d531333112102333111091133381d23,0xd3909095b153cadb393b01e13322d24,0x392aa954a53d55f2d54a5394abb3939d,0x903da9501d6b0e4a9b5aa93953974dbb,0x84d54a4a63d2a0939543d0ea9533d4aa,0xa12dba6af0d0eba002073d202202a9a9,0xd58e12283d8bbaba0b53d090222d222b,0xa83d9984d5091e113d1dada99dada591,0x594d94d00605d92a94d5d9d9be011dad,0x70064287776b7022e044494e493d2ad9,0x4d2293dc96211122211c9a4dae2496b7,0x4da6d86677792b78911d3e9ab711a4da,0x913d11a3a511c4df91631a6d77e9337b,0x81b71d4df981a1911d4dd4df97979f9f,0x3d0b2e4b59829b4d7792b76923d50d1e,0xeb50bb95b961db95b9b6d691e79b3d7a,0x4d6b59b95d9e4d6bb2de95d9d9a3de4d,0x732b61b789897b9505db2dd95e4d61df,0x3d1b79b693b291b1b71b7b3d1b77691b,0xeb699b6912d60d490b1b1b71b73b1b7c,0x25d3b6e315d694949c3d29f4d6b59749,0xd15d6905d25d9b3111b6dd3d691125d8,0xd95d9b961dd90a0c6d57b390911d3dd3,0x6b72922d2ea07a49422a9d90ac6d35d6,0x32df4d32d7e0d6d3e0249fa68d35d622,0x55d2a45da1d32d32d400902a35d2a32d,0xd42d1a53a3a53a53ad95d9d95d9d9555,0x65d0a42d42d45d1a653b50a42d0a1a42,0x90a05d52d0a93dc952d52d6b3e5a6ea9,0x92b62909065d0a52d52d55d4b19a909a,0xb740620b2429444e6d744204fb259898,0xf9f9991af91997978daaf93a51e7b626,0x44f6d444777c3d70899aa1a499f9aaaa,0x87c3d74b002207de2d00847722020004,0x8d4b00b26b7040b20b242444f6d74402,0xb226b71b73b4b073d41d09b00b21b78,0x9f907daa81a7e4917d24949e6d7d6d06,0xaa45d1a6494ab99bb9983dc0d1aaaf99,0xfa15de3dc940dc9e3d217dce275d99aa,0x85d885d8ee175dfae3de3d55d4bfb242,0x62d62d75d9965d85d1916162d62d99]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7 := toC16 s37_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_7 : 50 = s37_d_7.length := by decide +kernel
def s37_d_8 : List (List Nat) := decSt W_tab 224 [0x2924adec5f8,0x2924adec5d4,0x2924adec5ce,0x2f05590ee,0x2924adee8c2,0x2f055b4c2,0x2924aded3c2,0x2f06bc4e2,0x2926fb990e2,0x2f05590e6,0x2924adec5c9,0x2f05591c9,0x2f0fec5ca,0x1c4dec5c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LevelNA s37_T 8 s37_d_8 := levelStepA_fast (nl := 50) (nx := s37_x_7) (decHints s37_P 546 [0xb99a75e40925e7b19444644459594484,0x8939810d402200d57b94409094422ab7,0x61066695ddb00920d5e7b1918a2b59b9,0xd16695db990d0090980d1b66b995d66,0x930e09209618a2b599b338938d1d404,0xa0e19360d319019150d03332e0920d0e,0x3351d21919c0d13341d00909e1d3919e,0xd0d0e19381d31971d191c2d23331f1d3,0x6000444094441919b1d133e0d28d2d19,0x6244466672d71e419444595944840206,0x406b50d66072d042266771e400667866,0x1d26672d701d4f0d066772d6662472d7,0x4599b338931971d19019003344094441,0xd1331e4001e193f2d30e194442e3661e,0x6613d898937b60d668989a0d9a191903,0x38b212d36689898864ddb6689893f2d6,0x19666114233319d0d19ea19660918a13,0x6113322d243dab66619196689b389319,0xb964df3da90d9f0d0f3ddb06e7b19196,0x3da974dd9f3db953d05909d943db9f3d,0x23e0444194246484d459489844094046,0x6b77002877723d724444944482d71e40,0x8b41d090d082d424893d483d7402273d,0xc4d4982d753d0594222d782d733d82d0,0xd92d7992d18bc0d7992d3a00d7e6a3d2,0xe19b3d192d792b1b74d5b5967992d103,0x63d5a5919312d3111d2333140d33db26,0xb3d133a3d2]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_x_8 := toC16 s37_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_8 : 14 = s37_d_8.length := by decide +kernel
def s37_d_9 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_9 : LevelNA s37_T 9 s37_d_9 := levelStepA_fast (nl := 14) (nx := s37_x_8) (decHints s37_P 32 [0x1980d688a0e5909810d0900d5959099a,0xea1960d8595988d1d09640d0e5990d59]) s37_cfg s37_l_8 s37_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowNA s37_R s37_T 10 := lowSearchA s37_B s37_l_9 (by decide +kernel)

def s38_T : Nat := 48691511670144172
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOKA s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SlicePropA s38_R s38_T (6148914691236517205,7,[1,3,2,4]) := mkSliceA (w := 0) s38_B s32_B s32_L (by decide +kernel)
def s38_Z : List SliceDA := [(6148914691236517205,7,[1,3,2,4])]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SlicePropA s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : TabsA := (s38_C.map (mkCutA s38_Z),[],[2,7,11,13,14,19,21],[0,6,9,17,20,27,29,30])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsPA s38_R s38_T s38_t := mkTabsPA (cutsGoodA s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,128,2048,8192,16384,524288,2097152]
def s38_QM : List Nat := [1,64,512,131072,1048576,134217728,536870912,1073741824]
def s38_C16 := toC16 s38_t.cuts
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfgA s38_R s38_T s38_E s38_t 1 255 7 8 256 282578800148737 72057594037927935 s38_PM s38_QM s38_C16 := mkDagCfgA s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_7 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelNA s38_T 7 s38_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x10fe0]) s38_cfg (LevelNA_nil s38_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowNA s38_R s38_T 8 := lowSearchA s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 12609989894836563711
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOKA s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceDA := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SlicePropA s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : TabsA := (s39_C.map (mkCutA s39_Z),[],[0,1,2,3,4,5,6,7,9,10,11,13,15],[8,12,14])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsPA s39_R s39_T s39_t := mkTabsPA (cutsGoodA s39_Z_ok (by decide)) (by decide +kernel)
def s39_PM : List Nat := [1,2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s39_QM : List Nat := [256,4096,16384]
def s39_C16 := toC16 s39_t.cuts
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfgA s39_R s39_T s39_E s39_t 0 7 13 3 8 78536544841 549755813887 s39_PM s39_QM s39_C16 := mkDagCfgA s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := []
def s39_d_4 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelNA s39_T 4 s39_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelNA_nil s39_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowNA s39_R s39_T 5 := lowSearchA s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 3098242344080583423
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOKA s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SlicePropA s40_R s40_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s40_B s7_B s7_L (by decide +kernel)
def s40_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SlicePropA s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : TabsA := (s40_C.map (mkCutA s40_Z),[],[0,1,2,3,4,5,6,7,9,11,13],[8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsPA s40_R s40_T s40_t := mkTabsPA (cutsGoodA s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,8192]
def s40_QM : List Nat := [256,1024,4096,16384,32768]
def s40_C16 := toC16 s40_t.cuts
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfgA s40_R s40_T s40_E s40_t 1 31 11 5 32 1162219258676257 36028797018963967 s40_PM s40_QM s40_C16 := mkDagCfgA s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelNA s40_T 4 s40_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s40_P 1 [0]) s40_cfg (LevelNA_nil s40_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowNA s40_R s40_T 5 := lowSearchA s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 863296926437280763
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOKA s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SlicePropA s41_R s41_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s41_B s29_B s29_L (by decide +kernel)
def s41_Z : List SliceDA := [(6148914691236517205,5,[2,1,3])]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SlicePropA s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : TabsA := (s41_C.map (mkCutA s41_Z),[],[0,1,3,4,5,6,7,8,9,11],[2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsPA s41_R s41_T s41_t := mkTabsPA (cutsGoodA s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [1,2,8,16,32,64,128,256,512,2048]
def s41_QM : List Nat := [4,1024,4096,8192,16384,32768]
def s41_C16 := toC16 s41_t.cuts
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfgA s41_R s41_T s41_E s41_t 1 63 10 6 64 18300341342965825 1152921504606846975 s41_PM s41_QM s41_C16 := mkDagCfgA s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5 : List (List Nat) := decSt W_tab 224 [0x20590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelNA s41_T 5 s41_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x6e0]) s41_cfg (LevelNA_nil s41_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowNA s41_R s41_T 6 := lowSearchA s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 11005668289119255807
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOKA s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SlicePropA s42_R s42_T (18374966859414961920,7,[1,0,2,4]) := mkSliceA (w := 8) s42_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SlicePropA s42_R s42_T (2459565876494606882,4,[2,4,3]) := mkSliceA (w := 1) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SlicePropA s42_R s42_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s42_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SlicePropA s42_R s42_T (12297829382473034410,5,[1,2,4,3]) := mkSliceA (w := 1) s42_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SlicePropA s42_R s42_T (361700864190383365,5,[1,3,4]) := mkSliceA (w := 0) s42_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SlicePropA s42_R s42_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s42_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SlicePropA s42_R s42_T (1085102592571150095,6,[1,0,4,3]) := mkSliceA (w := 0) s42_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SlicePropA s42_R s42_T (3689348814741910323,5,[2,0,4,3]) := mkSliceA (w := 0) s42_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SlicePropA s42_R s42_T (3689292520605548544,4,[2,0,3]) := mkSliceA (w := 16) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SlicePropA s42_R s42_T (6148914691236517205,6,[2,3,1,4]) := mkSliceA (w := 0) s42_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SlicePropA s42_R s42_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s42_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SlicePropA s42_R s42_T (17361376567555522560,5,[0,1,3]) := mkSliceA (w := 20) s42_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SlicePropA s42_R s42_T (6124988953138320640,4,[2,1,4]) := mkSliceA (w := 8) s42_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_13 : SlicePropA s42_R s42_T (6148820867675914240,4,[2,3,1]) := mkSliceA (w := 16) s42_B s9_B s9_L (by decide +kernel)
def s42_Z : List SliceDA := [(18374966859414961920,7,[1,0,2,4]),(2459565876494606882,4,[2,4,3]),(18446462603027742720,7,[0,1,2,3]),(12297829382473034410,5,[1,2,4,3]),(361700864190383365,5,[1,3,4]),(17361641481138401520,6,[0,1,3,4]),(1085102592571150095,6,[1,0,4,3]),(3689348814741910323,5,[2,0,4,3]),(3689292520605548544,4,[2,0,3]),(6148914691236517205,6,[2,3,1,4]),(17294086455919964160,5,[0,1,4]),(17361376567555522560,5,[0,1,3]),(6124988953138320640,4,[2,1,4]),(6148820867675914240,4,[2,3,1])]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SlicePropA s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_13
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,0),(0,4,3),(2,5,0)]),(0,[(1,0,2),(2,0,0)]),(1,[]),(2,[(1,0,1)]),(0,[(1,1,0),(0,4,3)]),(3,[]),(4,[(0,0,2)]),(0,[(1,0,2),(2,1,0)]),(5,[(2,0,0)]),(6,[]),(2,[(1,1,2),(2,0,0)]),(7,[]),(8,[]),(5,[(2,1,0)]),(0,[(2,1,0),(2,0,0)]),(9,[]),(4,[(2,0,0)]),(2,[(2,0,0),(2,1,0)]),(0,[(2,0,0)]),(0,[]),(5,[]),(6,[(2,0,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,0,0),(0,4,2)]),(2,[(2,1,0),(2,2,0)]),(0,[(1,1,0)]),(2,[]),(4,[]),(10,[]),(11,[]),(2,[(2,0,0)]),(12,[]),(0,[(2,1,0)]),(13,[]),(2,[(2,1,0)])]
def s42_t : TabsA := (s42_C.map (mkCutA s42_Z),[[]],[0,2,6,10,11,12,13,16,19,20,21,28,31],[8,9,18,24,29,30])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsPA s42_R s42_T s42_t := mkTabsPA (cutsGoodA s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [1,4,64,1024,2048,4096,8192,65536,524288,1048576,2097152,268435456,2147483648]
def s42_QM : List Nat := [256,512,262144,16777216,536870912,1073741824]
def s42_C16 := toC16 s42_t.cuts
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfgA s42_R s42_T s42_E s42_t 35 63 13 6 64 (ofL [18300341342965825,4161]) (ofL [1152921504606846975,262143]) s42_PM s42_QM s42_C16 := mkDagCfgA s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[2,11,27,9,19,12,15,20,28,18,26,29,13,21,38,40],[5,36,37,1,3,35,16,39,30,31,34,4,7,8,14,22],[25,32,33,43,0,6,10,17,23,24,41,42]]
def s42_d_5 : List (List Nat) := decSt W_tab 224 [0x209fde4e2,0x1c4dec60c,0x2eefd2616,0x2eefd25cb,0x2efae0216,0x2efae01cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelNA s42_T 5 s42_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x8ca]) s42_cfg (LevelNA_nil s42_T 4) rfl rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_n_5 : 6 = s42_d_5.length := by decide +kernel
def s42_d_6 : List (List Nat) := decSt W_tab 224 [0x1c4fd64e2,0x2f06f98e6,0x2f06f99c9,0x2f0559549,0x2f0fec5e2,0x29248dd0feb,0x2f0541017,0x2f0ff9002,0x2f0540feb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelNA s42_T 6 s42_d_6 := levelStepA_fast (nl := 6) (nx := s42_x_5) (decHints s42_P 86 [0x81b4a4b0883b1e03ada99083ad900080,0x9881b6a3b18ab0005b99b03abb958813,0x1f9500d037b81597afb875691041150a,0xb4b5b31e979498579014b581]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_n_6 : 9 = s42_d_6.length := by decide +kernel
def s42_d_7 : List (List Nat) := decSt W_tab 224 [0x2924aea40e2,0x2f06f98e2,0x2f05590e6,0x2924adec5c9,0x2f05591c9,0x2f05345cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelNA s42_T 7 s42_d_7 := levelStepA_fast (nl := 9) (nx := s42_x_6) (decHints s42_P 164 [0x702c98a21b06829d9c98943b73000666,0xa917b2096b1e76b70e80e09390b28277,0x81b2e2aa081a07b226db4e6398096b77,0x501cb54f95b173318960a882b2269046,0x5b120d8b105197904b81195b11a90b11,0x6904154b51b0eeb02a2a0eb08b18130d,0x309093980e84e233373e32a51919ba49,0x39809091bbb224]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_x_7 := toC16 s42_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_n_7 : 6 = s42_d_7.length := by decide +kernel
def s42_d_8 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelNA s42_T 8 s42_d_8 := levelStepA_fast (nl := 6) (nx := s42_x_7) (decHints s42_P 33 [0x644295b444295b444eb730e5b4476d96,0x295b4479388a9]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowNA s42_R s42_T 9 := lowSearchA s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 12317063440029908976
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOKA s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SlicePropA s43_R s43_T (6148914691236517205,7,[1,2,3,4]) := mkSliceA (w := 0) s43_B s8_B s8_L (by decide +kernel)
def s43_Z : List SliceDA := [(6148914691236517205,7,[1,2,3,4])]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SlicePropA s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : TabsA := (s43_C.map (mkCutA s43_Z),[],[4,7,8,11,18,19,21,22,25,31],[0,3,16,20,24,30])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsPA s43_R s43_T s43_t := mkTabsPA (cutsGoodA s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [16,128,256,2048,262144,524288,2097152,4194304,33554432,2147483648]
def s43_QM : List Nat := [1,8,65536,1048576,16777216,1073741824]
def s43_C16 := toC16 s43_t.cuts
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfgA s43_R s43_T s43_E s43_t 1 63 10 6 64 18300341342965825 1152921504606846975 s43_PM s43_QM s43_C16 := mkDagCfgA s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_7 : List (List Nat) := decSt W_tab 224 [0x2f05590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelNA s43_T 7 s43_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x12fe0]) s43_cfg (LevelNA_nil s43_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowNA s43_R s43_T 8 := lowSearchA s43_B s43_l_7 (by decide +kernel)

def s44_T : Nat := 17365035369061157546
def s44_R : List Nat := [0,1,2,3,4,5]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,9,13),(3,5,13),(4,1,17),(5,8,40)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOKA s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SlicePropA s44_R s44_T (18374966859414961920,10,[5,2,1,0,4]) := mkSliceA (w := 8) s44_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SlicePropA s44_R s44_T (12297641735351828480,7,[2,5,1,3]) := mkSliceA (w := 17) s44_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SlicePropA s44_R s44_T (14757395258967641292,10,[5,2,0,4,3]) := mkSliceA (w := 2) s44_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SlicePropA s44_R s44_T (1085102592571150095,8,[1,0,3,5,4]) := mkSliceA (w := 0) s44_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SlicePropA s44_R s44_T (1085102592318504960,7,[1,0,3,4]) := mkSliceA (w := 32) s44_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SlicePropA s44_R s44_T (4919056694140731392,5,[2,5,3]) := mkSliceA (w := 18) s44_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SlicePropA s44_R s44_T (3689348814741910323,9,[2,5,0,3,4]) := mkSliceA (w := 0) s44_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SlicePropA s44_R s44_T (6148820867675914240,7,[2,5,1,3]) := mkSliceA (w := 16) s44_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_8 : SlicePropA s44_R s44_T (361700864106168320,5,[1,3,4]) := mkSliceA (w := 32) s44_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_9 : SlicePropA s44_R s44_T (360293467831665920,5,[1,5,4]) := mkSliceA (w := 8) s44_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_10 : SlicePropA s44_R s44_T (6148914691236517205,10,[5,2,1,4,3]) := mkSliceA (w := 0) s44_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_11 : SlicePropA s44_R s44_T (858993459,7,[0,2,4,3]) := mkSliceA (w := 0) s44_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_12 : SlicePropA s44_R s44_T (1229782938247303441,7,[2,5,3,4]) := mkSliceA (w := 0) s44_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_13 : SlicePropA s44_R s44_T (572662306,5,[2,4,3]) := mkSliceA (w := 1) s44_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_14 : SlicePropA s44_R s44_T (4919131752989213764,8,[5,2,4,3]) := mkSliceA (w := 2) s44_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_15 : SlicePropA s44_R s44_T (4294967295,8,[1,0,4,2,3]) := mkSliceA (w := 0) s44_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_16 : SlicePropA s44_R s44_T (289360691352306692,5,[4,3,5]) := mkSliceA (w := 2) s44_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_17 : SlicePropA s44_R s44_T (4919131751843889152,5,[2,3,4]) := mkSliceA (w := 34) s44_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_18 : SlicePropA s44_R s44_T (6148914689804861440,7,[2,1,3,4]) := mkSliceA (w := 32) s44_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_19 : SlicePropA s44_R s44_T (12297829382473034410,9,[5,2,1,4,3]) := mkSliceA (w := 1) s44_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_20 : SlicePropA s44_R s44_T (864704322795998208,5,[0,4,5]) := mkSliceA (w := 10) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_21 : SlicePropA s44_R s44_T (868082073854803968,5,[0,3,4]) := mkSliceA (w := 34) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_22 : SlicePropA s44_R s44_T (18446744069414584320,8,[2,1,0,3,4]) := mkSliceA (w := 32) s44_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_23 : SlicePropA s44_R s44_T (1080880403494997760,7,[1,0,5,4]) := mkSliceA (w := 8) s44_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_24 : SlicePropA s44_R s44_T (4899991162510656512,6,[5,2,4]) := mkSliceA (w := 10) s44_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_25 : SlicePropA s44_R s44_T (6124895494649937920,5,[2,5,1]) := mkSliceA (w := 24) s44_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_26 : SlicePropA s44_R s44_T (6124988953138320640,7,[5,2,1,4]) := mkSliceA (w := 8) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_27 : SlicePropA s44_R s44_T (9838113388281462784,5,[2,5,3]) := mkSliceA (w := 19) s44_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_28 : SlicePropA s44_R s44_T (14699973487531969536,8,[5,2,0,4]) := mkSliceA (w := 10) s44_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_29 : SlicePropA s44_R s44_T (9799982325021313024,5,[5,2,4]) := mkSliceA (w := 11) s44_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_30 : SlicePropA s44_R s44_T (12249977906276641280,7,[5,2,1,4]) := mkSliceA (w := 9) s44_B s12_B s12_L (by decide +kernel)
def s44_Z : List SliceDA := [(18374966859414961920,10,[5,2,1,0,4]),(12297641735351828480,7,[2,5,1,3]),(14757395258967641292,10,[5,2,0,4,3]),(1085102592571150095,8,[1,0,3,5,4]),(1085102592318504960,7,[1,0,3,4]),(4919056694140731392,5,[2,5,3]),(3689348814741910323,9,[2,5,0,3,4]),(6148820867675914240,7,[2,5,1,3]),(361700864106168320,5,[1,3,4]),(360293467831665920,5,[1,5,4]),(6148914691236517205,10,[5,2,1,4,3]),(858993459,7,[0,2,4,3]),(1229782938247303441,7,[2,5,3,4]),(572662306,5,[2,4,3]),(4919131752989213764,8,[5,2,4,3]),(4294967295,8,[1,0,4,2,3]),(289360691352306692,5,[4,3,5]),(4919131751843889152,5,[2,3,4]),(6148914689804861440,7,[2,1,3,4]),(12297829382473034410,9,[5,2,1,4,3]),(864704322795998208,5,[0,4,5]),(868082073854803968,5,[0,3,4]),(18446744069414584320,8,[2,1,0,3,4]),(1080880403494997760,7,[1,0,5,4]),(4899991162510656512,6,[5,2,4]),(6124895494649937920,5,[2,5,1]),(6124988953138320640,7,[5,2,1,4]),(9838113388281462784,5,[2,5,3]),(14699973487531969536,8,[5,2,0,4]),(9799982325021313024,5,[5,2,4]),(12249977906276641280,7,[5,2,1,4])]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SlicePropA s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_30
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,3,4),(1,1,0),(2,6,0),(0,7,5),(2,4,0),(1,9,1)]),(0,[(1,3,4),(1,1,0),(2,6,0),(0,7,5),(2,4,0)]),(1,[(1,0,1),(0,3,4),(2,5,0)]),(0,[(1,3,4),(1,1,0),(2,6,0),(2,4,0),(1,8,1)]),(2,[(1,2,3),(1,1,0),(0,4,6),(2,3,0),(1,8,1),(0,9,0)]),(3,[(0,2,3),(1,1,5),(2,5,0),(0,7,0)]),(4,[(1,1,3),(0,0,3)]),(0,[(1,3,4),(0,2,4),(1,6,1),(2,1,0),(0,8,4)]),(5,[]),(6,[(1,2,4),(2,0,0),(0,6,4)]),(7,[(1,2,0),(2,0,0)]),(0,[(1,3,4),(1,1,0),(2,6,0),(0,7,5)]),(0,[(1,3,4),(1,1,0),(2,6,0),(2,4,0)]),(2,[(1,2,3),(1,1,0),(0,4,6),(2,3,0),(1,8,1)]),(7,[(1,0,1),(0,3,4)]),(8,[(2,2,0)]),(9,[]),(0,[(1,3,4),(1,1,0),(2,4,0),(1,7,1)]),(8,[]),(4,[(1,1,3),(2,3,0)]),(2,[(1,2,3),(1,1,0),(2,3,0),(1,7,1),(0,8,0)]),(10,[(1,1,0),(0,4,5),(2,6,0),(0,7,2),(1,8,1)]),(3,[(0,2,3),(2,5,0),(0,6,0)]),(0,[(1,1,0),(2,5,0),(0,6,2),(1,7,1)]),(0,[(1,1,0),(2,5,0),(2,4,0),(1,7,1)]),(11,[(0,3,1),(2,4,0)]),(6,[(1,0,1),(0,3,5)]),(4,[(2,2,0),(0,4,0)]),(2,[(1,1,0),(0,4,5),(2,3,0),(1,7,1),(0,8,0)]),(12,[]),(0,[(1,3,4),(0,2,4),(1,6,1),(2,1,0)]),(2,[(1,2,3),(2,1,0)]),(6,[(1,2,4),(2,0,0)]),(13,[]),(2,[(1,2,3),(2,0,0)]),(5,[(2,1,0)]),(0,[(1,3,4),(0,2,4),(1,6,1),(2,0,0)]),(0,[(1,3,4),(0,2,4),(1,1,0)]),(6,[(1,2,4),(1,0,1),(0,3,6)]),(14,[]),(7,[(2,0,0)]),(7,[]),(0,[(1,3,4),(0,2,4),(2,1,0),(0,7,4)]),(7,[(2,0,0),(2,1,0)]),(6,[(1,2,4),(2,0,0),(2,1,0)]),(0,[(1,3,4),(0,2,4),(2,1,0),(2,0,0)]),(3,[(1,1,4),(2,4,0)]),(2,[(1,2,3),(0,1,0),(2,3,0),(1,7,6)]),(7,[(0,0,1)]),(15,[(1,1,2),(2,2,0)]),(16,[(2,0,0)]),(16,[]),(0,[(1,3,4),(0,1,0),(2,4,0),(1,7,6)]),(17,[]),(18,[]),(2,[(1,2,3),(1,1,0),(0,4,6),(2,7,0)]),(19,[(1,1,0),(0,4,5),(2,6,0)]),(0,[(1,3,4),(1,1,0),(2,6,0)]),(3,[(1,1,4),(0,2,3),(2,6,0)]),(4,[(1,1,3),(2,2,0)]),(2,[(1,2,3),(1,1,0),(0,4,6),(2,3,0)]),(0,[(1,3,4),(1,1,0),(2,4,0)]),(2,[(1,2,3),(1,1,0),(2,3,0),(1,7,1)]),(7,[(1,0,1)]),(7,[(2,0,0),(0,4,2)]),(0,[(1,3,4),(2,1,0),(0,6,4),(0,7,2)]),(6,[(1,2,4),(2,4,0),(1,6,0)]),(19,[(2,1,0),(0,5,3),(0,6,2)]),(0,[(1,3,4),(2,1,0),(2,4,0),(1,7,1)]),(2,[(1,2,3),(2,1,0),(2,3,0),(1,7,1)]),(0,[(1,3,4),(2,1,0),(0,6,2),(2,4,0)]),(2,[(1,2,3),(2,1,0),(2,3,0)]),(10,[(2,1,0),(0,5,3),(0,6,2)]),(7,[(2,1,0)]),(2,[(1,2,3),(2,1,0),(2,3,0),(2,0,0)]),(0,[(1,3,4),(2,1,0),(2,4,0),(2,0,0)]),(0,[(1,3,4),(2,4,0),(1,6,1),(0,7,5)]),(2,[(1,2,3),(2,3,0),(1,6,1),(0,7,0)]),(2,[(1,2,3),(2,3,0),(1,6,1),(2,0,0)]),(0,[(1,3,4),(2,4,0),(1,6,1),(2,0,0)]),(1,[(1,2,0),(2,0,0)]),(6,[]),(0,[(0,2,4),(1,5,1),(2,1,0),(0,7,4)]),(3,[(0,0,4)]),(20,[]),(6,[(2,0,0),(0,5,4)]),(4,[(0,0,3)]),(2,[(2,1,0),(2,3,0)]),(6,[(2,4,0)]),(0,[(0,2,4),(1,5,1),(2,1,0),(2,4,0)]),(6,[(2,0,0),(2,4,0)]),(4,[(0,0,3),(2,3,0)]),(4,[(0,0,3),(2,4,0)]),(11,[(2,1,0)]),(11,[]),(0,[(0,2,4),(1,5,1),(2,6,0),(2,0,0)]),(2,[(2,3,0),(2,0,0)]),(0,[(0,2,4),(1,5,1),(2,4,0),(2,0,0)]),(4,[(0,0,3),(1,1,2)]),(1,[(1,0,1),(0,3,4)]),(0,[(0,2,4),(1,1,0),(1,3,6)]),(6,[(1,0,1),(0,3,5),(1,2,6)]),(0,[(0,2,4),(1,1,0),(1,5,6)]),(4,[(0,0,3),(1,4,2)]),(10,[(0,2,3),(1,1,0),(0,4,6),(1,5,7)]),(0,[(0,2,4),(1,1,0),(2,6,0)]),(10,[(0,2,3),(1,1,0),(0,4,6),(2,7,0)]),(6,[(1,0,1),(0,3,5),(2,6,0)]),(3,[(0,0,4),(0,2,3),(2,6,0)]),(4,[(0,0,3),(2,2,0)]),(0,[(0,2,4),(1,1,0),(2,4,0)]),(2,[(1,1,0),(0,4,5),(2,3,0)]),(21,[]),(6,[(2,0,0),(2,4,0),(2,1,0)]),(2,[(2,1,0),(2,3,0),(2,0,0)]),(0,[(0,2,4),(2,1,0),(2,4,0),(2,0,0)]),(2,[(1,1,0),(0,4,5),(1,2,6),(2,6,0)]),(0,[(1,1,0),(1,3,5),(2,5,0)]),(10,[(1,1,0),(0,4,5),(2,6,0)]),(3,[(0,2,3),(1,1,5),(2,5,0)]),(4,[(1,1,2),(2,2,0)]),(2,[(1,1,0),(0,4,5),(1,2,6),(2,3,0)]),(3,[(0,2,3),(1,1,5),(2,4,0)]),(0,[(1,1,0),(1,3,5),(2,4,0)]),(4,[(1,1,2),(2,3,0)]),(2,[(1,1,0),(0,4,5),(0,6,3),(1,2,7)]),(2,[(1,1,0),(0,4,5),(2,6,0)]),(3,[(0,2,3),(2,5,0)]),(0,[(1,1,0),(2,5,0)]),(10,[(1,1,0),(0,4,5),(2,6,0),(0,7,2)]),(0,[(1,1,0),(2,5,0),(0,6,2)]),(19,[(1,1,0),(0,4,5)]),(22,[]),(0,[(1,1,0),(2,5,0),(2,4,0)]),(6,[(1,0,1),(0,3,5),(2,4,0)]),(22,[(2,4,0)]),(2,[(1,1,0),(0,4,5),(2,6,0),(2,3,0)]),(4,[(2,2,0)]),(4,[(2,2,0),(2,3,0)]),(10,[(1,1,0),(0,4,5),(2,6,0),(2,3,0)]),(2,[(1,1,0),(0,4,5),(2,3,0),(1,7,1)]),(4,[(2,3,0)]),(23,[]),(0,[(1,1,0),(2,4,0),(1,6,1)]),(0,[(1,1,0),(2,4,0)]),(10,[]),(2,[(1,1,0),(2,3,0),(1,6,1),(0,7,0)]),(1,[(2,0,0),(0,4,2)]),(0,[(2,1,0),(0,5,2),(2,4,0),(1,7,6)]),(4,[(2,3,0),(1,4,0)]),(0,[(2,1,0),(0,5,4),(1,6,3),(0,6,2)]),(6,[(2,0,0),(0,5,4),(1,6,2)]),(0,[(1,3,4),(0,2,4),(1,6,1)]),(24,[]),(0,[(1,3,4),(0,2,4),(2,1,0)]),(0,[(1,3,4),(0,2,4),(2,0,0)]),(4,[(1,1,3)]),(2,[(1,2,3),(1,1,3),(2,1,0)]),(0,[(1,3,4),(1,1,4),(2,1,0)]),(10,[(2,1,0)]),(2,[(1,2,3),(1,1,3),(2,0,0)]),(0,[(1,3,4),(1,1,4),(2,0,0)]),(25,[]),(2,[(1,2,3),(0,1,0),(2,3,0)]),(0,[(1,3,4),(0,1,0),(2,4,0)]),(2,[(1,2,3),(1,1,0),(0,4,6)]),(0,[(1,3,4),(1,1,0)]),(0,[(1,3,4),(1,1,0),(0,4,6)]),(26,[]),(2,[(1,2,3),(1,1,0),(0,3,6)]),(2,[(1,2,3),(1,1,0),(2,3,0)]),(0,[(1,3,4),(0,4,0),(1,1,6)]),(19,[]),(0,[(1,3,4),(0,4,0),(2,1,0)]),(2,[(1,2,3),(0,3,0),(2,1,0)]),(15,[(1,1,2),(2,3,0)]),(0,[(1,3,4),(2,1,0),(0,6,4)]),(2,[(1,2,3),(2,1,0),(0,6,3)]),(19,[(2,1,0),(0,5,3)]),(6,[(1,2,4),(2,4,0)]),(0,[(1,3,4),(2,1,0),(2,4,0)]),(19,[(2,1,0),(0,5,2)]),(0,[(1,3,4),(2,1,0),(0,6,2)]),(10,[(2,1,0),(0,5,3)]),(19,[(2,1,0),(2,0,0)]),(2,[(1,2,3),(2,1,0),(2,0,0)]),(0,[(1,3,4),(2,1,0),(2,0,0)]),(2,[(1,2,3),(2,3,0),(1,6,1)]),(0,[(1,3,4),(2,4,0),(1,6,1)]),(2,[(1,2,3),(2,3,0),(2,0,0)]),(0,[(1,3,4),(2,4,0),(2,0,0)]),(27,[]),(0,[(0,2,4),(1,5,1),(0,1,4)]),(0,[(0,2,4),(1,5,1),(2,1,0)]),(10,[(0,2,3),(1,5,1),(2,1,0)]),(2,[(2,1,0)]),(6,[(2,0,0)]),(2,[]),(0,[(0,2,4),(1,5,1),(2,6,0)]),(0,[(0,2,4),(1,5,1),(2,4,0)]),(11,[(2,2,0)]),(10,[(0,2,3),(1,5,1),(2,0,0)]),(0,[(0,2,4),(1,5,1),(2,0,0)]),(2,[(2,0,0)]),(10,[(0,2,3),(1,1,0),(0,4,6)]),(0,[(0,2,4),(1,1,0)]),(6,[(1,0,1),(0,4,5)]),(1,[]),(1,[(1,0,1)]),(0,[(0,2,4),(1,1,0),(0,4,6)]),(28,[]),(1,[(2,0,0)]),(0,[(0,2,4),(2,1,0),(0,6,4)]),(0,[(0,2,4),(2,1,0),(2,4,0)]),(10,[(0,2,3),(2,1,0),(2,0,0)]),(0,[(0,2,4),(2,1,0),(2,0,0)]),(0,[(0,2,4),(2,4,0),(2,0,0)]),(3,[(2,4,0)]),(2,[(0,1,0),(2,3,0),(1,6,5)]),(3,[]),(0,[(0,1,0),(2,4,0),(1,6,5)]),(0,[]),(15,[]),(2,[(1,1,0),(0,4,5),(1,2,6)]),(0,[(1,1,0),(1,3,5)]),(4,[(1,1,2)]),(2,[(1,1,0),(0,4,5),(0,6,3)]),(15,[(0,4,3)]),(4,[(0,2,3)]),(0,[(1,1,0),(0,4,5)]),(10,[(1,1,0),(0,4,5),(0,6,3)]),(2,[(1,1,0),(0,4,5),(1,6,3)]),(3,[(0,2,3),(1,5,4)]),(0,[(1,1,0),(1,5,4)]),(15,[(0,4,3),(1,5,2)]),(4,[(1,2,3)]),(10,[(1,1,0),(0,4,5),(2,3,0)]),(29,[]),(0,[(1,1,0),(0,4,5),(1,3,6)]),(30,[]),(2,[(1,1,0),(0,3,5),(1,2,6)]),(10,[(1,1,0),(0,3,5),(2,6,0)]),(0,[(1,1,0),(0,4,5),(2,6,0)]),(2,[(1,1,0),(0,3,5),(2,6,0)]),(0,[(1,1,0),(0,4,5),(2,4,0)]),(2,[(1,1,0),(0,3,5),(2,3,0)]),(2,[(1,1,0),(2,3,0),(1,6,1)]),(0,[(0,4,0),(1,1,5),(2,4,0)]),(0,[(0,4,0),(1,1,5),(2,6,0)]),(10,[(0,3,0),(1,1,5),(2,6,0)]),(4,[]),(0,[(0,4,0),(2,1,0),(2,4,0)]),(0,[(2,1,0),(2,4,0)]),(2,[(0,3,0),(2,1,0),(2,3,0)]),(0,[(2,1,0),(0,5,4),(1,6,3)]),(2,[(2,1,0),(0,5,3),(1,6,2)]),(0,[(2,1,0),(0,5,4),(0,6,2)]),(6,[(2,4,0),(1,5,0)]),(0,[(2,1,0),(0,5,4),(2,4,0)]),(2,[(2,1,0),(0,5,3),(2,3,0)]),(0,[(2,1,0),(2,4,0),(1,6,1)]),(19,[(2,1,0)]),(2,[(2,1,0),(2,3,0),(1,6,1)]),(0,[(2,1,0),(0,5,2),(2,4,0)]),(10,[(2,1,0),(0,5,2),(2,3,0)]),(0,[(2,1,0),(2,0,0)]),(0,[(2,1,0),(2,4,0),(2,0,0)]),(10,[(2,1,0),(2,3,0),(2,0,0)]),(2,[(2,3,0),(1,5,1),(0,6,0)]),(2,[(2,3,0),(1,5,1),(2,0,0)]),(0,[(2,4,0),(1,5,1),(2,0,0)]),(0,[(2,0,0)]),(0,[(2,4,0),(2,0,0)]),(0,[(1,3,4),(0,2,4)]),(6,[(1,2,4)]),(2,[(1,2,3),(0,1,3)]),(0,[(1,3,4),(0,1,4)]),(2,[(1,2,3),(1,1,3)]),(0,[(1,3,4),(1,1,4)]),(0,[(1,3,4),(0,1,0)]),(19,[(1,1,0)]),(2,[(1,2,3),(1,1,0)]),(2,[(1,2,3),(0,3,0)]),(0,[(1,3,4),(0,4,0)]),(0,[(1,3,4),(2,1,0)]),(2,[(1,2,3),(2,3,0)]),(0,[(1,3,4),(2,4,0)]),(0,[(1,3,4),(2,0,0)]),(19,[(2,0,0)]),(0,[(0,2,4),(1,5,1)]),(10,[(0,2,3),(1,5,1)]),(2,[(0,1,3)]),(0,[(0,2,4),(0,1,4)]),(6,[(0,0,4)]),(10,[(0,2,3),(1,1,0)]),(0,[(0,2,4),(2,1,0)]),(10,[(0,2,3),(2,1,0)]),(0,[(0,2,4),(2,4,0)]),(2,[(2,3,0)]),(0,[(0,2,4),(2,0,0)]),(10,[(0,2,3),(2,0,0)]),(2,[(0,1,3),(2,3,0)]),(0,[(0,1,4),(2,4,0)]),(2,[(1,1,3),(2,1,0)]),(2,[(1,1,3),(2,0,0)]),(0,[(1,1,4),(2,0,0)]),(0,[(0,1,0),(2,4,0)]),(10,[(0,1,0),(2,3,0)]),(2,[(0,1,0),(2,3,0)]),(2,[(1,1,0),(0,4,5)]),(0,[(1,1,0)]),(2,[(1,1,0),(0,3,5)]),(2,[(1,1,0),(2,3,0)]),(10,[(1,1,0),(2,3,0)]),(0,[(0,4,0),(1,1,5)]),(10,[(0,3,0),(1,1,5)]),(10,[(0,3,0),(2,1,0)]),(0,[(0,4,0),(2,1,0)]),(2,[(0,3,0),(2,3,0)]),(0,[(0,4,0),(2,4,0)]),(2,[(2,1,0),(0,5,3)]),(10,[(2,1,0),(2,3,0)]),(10,[(2,1,0),(0,5,2)]),(10,[(2,1,0),(2,0,0)]),(2,[(2,1,0),(2,0,0)]),(2,[(2,3,0),(1,5,1)]),(0,[(2,4,0),(1,5,1)]),(0,[(2,4,0),(1,5,0)]),(2,[(2,3,0),(1,5,0)]),(10,[(2,3,0),(2,0,0)]),(2,[(1,2,3)]),(0,[(1,3,4)]),(0,[(0,2,4)]),(10,[(0,2,3)]),(10,[(0,1,3)]),(2,[(1,1,3)]),(0,[(1,1,4)]),(10,[(0,1,0)]),(2,[(1,1,0)]),(2,[(0,3,0)]),(0,[(0,4,0)]),(10,[(0,3,0)]),(0,[(1,4,0)]),(2,[(1,3,0)]),(0,[(2,1,0)]),(0,[(2,4,0)]),(10,[(2,3,0)]),(10,[(2,0,0)])]
def s44_t : TabsA := (s44_C.map (mkCutA s44_Z),[[]],[1,3,5,7,9,11,18,20,21,22,23,26,27,39,40,41,43,45,46,50,51,52,54,61,62],[2,4,8,13,14,15,16,17,25,28,29,30,32,36,38,48,56,57,58,59])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsPA s44_R s44_T s44_t := mkTabsPA (cutsGoodA s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [2,8,32,128,512,2048,262144,1048576,2097152,4194304,8388608,67108864,134217728,549755813888,1099511627776,2199023255552,8796093022208,35184372088832,70368744177664,1125899906842624,2251799813685248,4503599627370496,18014398509481984,2305843009213693952,4611686018427387904]
def s44_QM : List Nat := [4,16,256,8192,16384,32768,65536,131072,33554432,268435456,536870912,1073741824,4294967296,68719476736,274877906944,281474976710656,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def s44_C16 := toC16 s44_t.cuts
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfgA s44_R s44_T s44_E s44_t 348 1048575 25 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1048575]) s44_PM s44_QM s44_C16 := mkDagCfgA s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[41,40,51,73,8,219,250,54,156,200,33,141,94,222,142,217],[132,63,18,86,6,14,53,135,162,112,48,19,207,81,83,197],[16,145,93,172,43,87,252,64,91,39,46,88,29,221,84,118],[196,261,99,131,298,126,176,272,195,211,284,159,348,32,90,271],[10,352,26,31,49,295,349,350,353,144,351,96,111,127,326,345],[355,356,358,360,137,287,325,35,71,370,154,213,354,357,365,366],[114,368,177,210,50,56,85,363,107,367,373,143,377,168,180,184],[385,260,289,2,359,361,362,364,374,375,376,178,183,383,229,263],[9,72,128,369,372,152,166,189,198,199,384,212,254,256,258,371],[140,185,187,202,203,379,380,381,239,266,306,314,320,330,15,22],[27,42,65,138,165,181,188,190,193,378,205,382,208,220,223,387],[388,391,404,409,417,418,265,270,275,276,285,296,299,310,312,321],[329,331,17,34,59,61,92,98,103,109,136,155,160,186,191,201],[216,225,386,389,226,228,392,393,394,398,399,407,408,246,410,411],[412,262,416,269,277,280,286,297,309,311,332,335,336,340,344,347],[13,21,30,37,55,67,68,82,89,102,110,116,120,121,129,139],[147,167,173,182,194,204,209,215,390,227,231,395,400,401,403,405],[238,242,244,251,255,257,413,259,415,273,278,288,291,292,301,305],[317,323,327,342,5,7,28,38,47,58,60,62,66,69,70,76],[78,80,101,106,108,119,124,133,146,148,150,153,157,158,161,170],[171,192,206,214,218,224,235,396,397,402,406,236,241,247,248,414],[264,267,268,274,279,302,304,307,313,316,322,420,423,346,0,1],[3,4,11,12,20,23,24,25,36,44,45,52,57,74,75,77],[79,95,97,100,104,105,113,115,117,122,123,125,130,134,149,151],[163,164,169,174,175,179,230,232,233,234,237,240,243,245,249,253],[281,282,283,290,293,294,300,303,308,315,318,319,324,419,421,422],[328,333,334,337,338,339,341,343]]
def s44_d_4 : List (List Nat) := decSt W_tab 224 [0x4bffdf14e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelNA s44_T 4 s44_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s44_P 1 [0x63f]) s44_cfg (LevelNA_nil s44_T 3) rfl rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_4 : 1 = s44_d_4.length := by decide +kernel
def s44_d_5 : List (List Nat) := decSt W_tab 224 [0x427ee1f2447,0x4234a6df0fb,0x4ba90aabb,0x4baa1f0fb,0x8da6e2d41,0x4b40ad6bb,0x4b47c95db,0x4b3dbc35b,0x4f2d41fa7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelNA s44_T 5 s44_d_5 := levelStepA_fast (nl := 1) (nx := s44_x_4) (decHints s44_P 7 [0x888b4d41d73f41d]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_5 : 9 = s44_d_5.length := by decide +kernel
def s44_d_6 : List (List Nat) := decSt W_tab 224 [0x4ba8f009e,0x4233e848824,0x4233e4c9fdb,0x41d6dbb914e,0x39ee1101edba7,0x4233e4ca804,0x41d60fedc0e,0x4233d9edba7,0x4ba9e3481,0x1a3157082d41,0x4233d07f9d6,0x41d92169424,0x41d89331fdb,0x41dee938824,0x41d921bdf82,0x41d91e891db,0x41d6dbb9298,0x447a23b91c7,0x41cd4509fa7,0x41d89332804,0x43ff6aedba7,0x41d6e044ddb,0x399c01432c5db,0x4b4254ddb,0x41cc9ac0387,0x41d7112c5db,0x42ada6d1fa7,0x29e146798e2,0x465877df0e2,0xbdc9aa5c5c7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelNA s44_T 6 s44_d_6 := levelStepA_fast (nl := 9) (nx := s44_x_5) (decHints s44_P 56 [0xcd8f1d8bb4d41d841d3bc91bdfd888c9,0x91d83bd90be1d3b8cd1bd991d8888cd8,0xf1d89cde3fb4de1db4dd3f02d8ebcfd8,0xefdefd822d92d87d882d9cd8f3f2b]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_x_6 := toC16 s44_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_6 : 30 = s44_d_6.length := by decide +kernel
def s44_d_7 : List (List Nat) := decSt W_tab 224 [0x4233e4c008b,0x7b48280739f,0x4233e5b1f92,0x4233cf59fde,0x4233d0051be,0x7b4826051bf,0x4233d554781,0x39ed68feedf81,0x39ed68fbb90fb,0x4233e4c90fb,0x4234a5b90e7,0x39ed682559145,0x1a2d448ee481,0x39ed682559162,0x39ed68255aa76,0x4233cf5aa76,0x39ed566f510fe,0x4233d07f0eb,0x4233cfb3667,0x39ed6825b0676,0x4233cfb0676,0x39ed566f2cdbe,0x7b354e3f23f,0x41c44f5cde1,0x39ed567279b81,0x7b366f510ff,0x41d608071de,0x41c5a6391a7,0x2924ae0141f,0x1ad186f8e3f,0x41d89419f92,0x41d91f71f82,0x399c031039fc2,0x399c0042bc9db,0x41d610bc9db,0x427ee2bc9c7,0x399b44aebca25,0x194787f723f,0x399d8199edf81,0x399d8196b90fb,0x41d893310fb,0x440036b90e7,0x39a325f3edf81,0x3da60950390e2,0x399c0041ec69b,0x399dc271ec5db,0x3a317a31ec5c7,0x3da55dafec5db,0x399c0041fa004,0x399c0041ec661,0x32688039aed1fa7,0x3a2f05aed1fa7,0x41d60ffa004,0x399b4deed2041,0x407fbf8fec5db,0x399b4deed1fa7,0x41cc8ed1fa7,0x41d6dcdf0e2,0x399fd9d6b90e2,0x427fe32c5c7,0x3d8d67e1ec5c7,0x3ea3c4c559145,0x16e60b1b2798e2,0x16e51342a5c5c7,0x399b44b2c3276,0x398ae43ae2747,0x41c33902d67,0x399b48c8d8676,0x41d60a0a1d6,0x399b45af391d6,0x398ad1d95a747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelNA s44_T 7 s44_d_7 := levelStepA_fast (nl := 30) (nx := s44_x_6) (decHints s44_P 586 [0xd1b40dacdc9c9b1d81d41d2bc9840dc9,0x9f2d8f2dc940d29c98292ec981d81dac,0x10dc9c9d9d9f1dc98bcd6b1ec9e1dc92,0x1dc9c910b185d097dc91c941dc985d88,0xb1dca1ec9197d85d1197dc9197dc9c9b,0x2a8220d00fc1d8885b0881bcaca89b0b,0x1bd3df1dccd10f8891d888722dffd2b8,0x7d992d3bd9d91bd3d82d2b870bd3dc9d,0xb73bd91b91d3a4b7d9dd93bd9d920f3a,0x9a9da930f9992d0ba9da9d053d267d86,0xf85da7d1ec9fa41dc985dfa81d3a3a9,0xb150f4b1ecd8120d22040fc90ba7dc94,0x3d24bfabb2fa20dfa3a1fb250f0fb88,0xba7dc9a2d85da7dc95ba7d3afa60f20d,0xca883a91caca8a9caca3a3a221a2dc90,0x3d074f467d70f80ec3d70f67d7b00e5b,0x85b384fa93a80f01b67d33a380f0e3a5,0x1db981dfcde3d0b4fcd86a41d81d81d8,0xe98880b0dd61d0b420dd830dfada81d8,0xdf2df2d00df2d0baaf2d494e9de9df2d,0x9da0da0dc4d8a4ff2d00df2d49400d32,0x1d0bc4df9da0da0db2df9d0ba0dd90bf,0xad88f3d0ad0b1dde91dde4d0ad81dde,0xf1d04d888d4f1bb2de9a1de9e4de9a0d,0xdd9e9d9d91ad73d0b8b0fe9c0f1ad1ad,0xd73d00d42dd9e92dd00d63d00da0da0,0xfe9883dca31a1e4f00d1acaca00d10d0,0x3dd0f4ddb2d3ddd0f770d14d83dd77a0,0xddd9a0da0d4dd93db4d70d2b3dd7d3dd,0xd3da1d78e0fa0d93d1b5dd7a0d885dd5,0x77d1bd0db5db4d852d04dd3daba0dd0d,0x55fd9f0fb4d91db4d13d89a1d845f14d,0xd77d6dd04d04d76d87d04df0f2ad93d8,0x4dd3d87dc5d87d6dda1dd0d77d87d02,0x2ad8b7d9b82d24d6b70d52d04d70dc2d,0xb7d0b2ad2bfb70d0b2adb7dc5d7dd05d,0x934dd915d839d986d86d92dd9d9a0dd9,0xa0dd925d0ed969e9739391b13d0b86dd,0x2dd925d3905d886dd93934d44d86d86d,0x8dd81d2c990f44d01f15d01f53d812d4,0xfc995dc9811ffa30d61d211ffadafafa,0x8dd2a2d22c98dd21fdcd29821]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7 := toC16 s44_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_7 : 71 = s44_d_7.length := by decide +kernel
def s44_d_8 : List (List Nat) := decSt W_tab 224 [0x4233e4c0084,0x16e79bfe4bcf92,0x39ed682559fcb,0x4233e4bdbcb,0x7b482559fdf,0x43606fecceb,0x18241ef590ff,0x39ed5572cdce7,0x4233e5b1f81,0x39ed6ba9acf81,0x16e79bfcf590e7,0x3d019a04bcf81,0x39ed6bb464ceb,0x39ed6825590fe,0x4233cf590fe,0x39ed556decda7,0x4233e4bd5f5,0x39ed682534dbe,0x4233cf34dbe,0x4233cf34da7,0x7b482534dbf,0x4233d07f381,0x39ed556deca3f,0x7b356deca3f,0x41d60807a82,0x41d608071cb,0x41d60559260,0x41c5a6511c7,0x292706511df,0x41d6dbb9fc2,0x399e587759fc2,0x16e794f4ebc9c7,0x399b44aebc9de,0x398ae4e5091a7,0x399b4544091be,0x41c3e4091a7,0x292544091bf,0x18c4e508e3f,0x399b49e9e90e2,0x398f78abec5c7,0x41d89419f81,0x399c0310390e2,0x3da55e7bb90e2,0x399c0041ec5db,0x41d60fec5db,0x399c0041ec5c7,0x427ee1ec5c7,0x3ea3c849acf81,0x326a8d686dec625,0x399b44adec625,0x3c3c346dec5c7,0x16e7962067f0e2,0x16e79504f2c5c7,0x3d01296dec5c7,0x356114a0adec642,0x399b44adec642,0x3c44692dd11a7,0x399b44adf1d5e,0x399b44adfa276,0x3267dcf966ec5de,0x398ae42ed2247,0x399b45af2c5cb,0x398bc546d11a7,0x399b4498fb667,0x41c338fb667,0x399b44929a1be,0x399b4498f8676,0x3267dcf946d11be,0x398ac816f8647,0x23fffc16f723f,0x18a816f723f,0x3267dcfc2a810e2,0x2400f966ec5df,0x325a4f2530ec5c7,0x325a4cba0ed2247,0x1670ba0ed0e3f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_8 : LevelNA s44_T 8 s44_d_8 := levelStepA_fast (nl := 71) (nx := s44_x_7) (decHints s44_P 2336 [0xd5d294e410d44410d444c9294e40ed5d,0x40dc9e1d291e4d5dd5d4441dc91e4d5d,0xbcdc92902909931ff1dc92b1e2999994,0x81022d1c931f23d440d40dc9c9292999,0x51d23dc9c93e123dc941dc951dc9c929,0xdc9c91e191d1c923dc951d51dc91123d,0x51d6bb1d1e1c923d23d1e1c951d23d23,0x9e1d4e293ad2e2902dc91e123d23d51d,0x2dc929294b0e29330e293333adc9292,0xf2a910909210928a20922929333ad3ad,0x9091b098a0b098a18a1209211211241,0xea909a909a91e151f8a41f202a909a9,0xa909a93e34ad2b0909a909a909a90909,0xe361f3b09a94ad4ad0a9097091e30909,0xd0b20d420d420d70b20d43d20d5b02a1,0x2a95f20d20d85f7c1d1b20d5b02a0a20,0x78e9b0dc7de9f1dc7dc7de97b09e9a98,0xd70eb0dd982d70970909a90e09a909a9,0x977b0db0da2dd9892d09a9c7de92e7e5,0x9a5f7709dd89b09092908be9998b40d0,0x1f993a990799b2d3a997b79999c4d9b0,0x9d3a71f70990aa2d3ad9dab1b20d9947,0x54d81f292909098b40d0e29093a3a0bd,0x90929d4d2999db092970ba7290090729,0xbaddb5f0a909add8aadd111251d10920,0xa3d0972954de0d888b40d40de4d09110,0x3d0a909e0d8ae0d090911092091222d1,0x22a9098ae0d81092f3da3d0911e0d09a,0xe0d09a92090928a09220928a3d2e0d09,0x5d1e0d8a092a3d20f4da9098ae0d098a,0xa64d4d5f03d20d2163d4b1e181009a93,0x3a4b1164d4b103d20d03d20d20d6b810,0x9251d51d251d51d2bb3a164d03d264d,0xdd098ad7d8abdd2a92d7d092090928a2,0xd7d73dfabdd8a40d2b1d2a909a9098ab,0x2e0d09a9098ae0d251d51d14d09a9d7d,0xa3d091a909e0d8ae0d1291d1a3d09109,0xe0d8a2092a9098ae0d293da3d0911e0d,0xd098ae0d20928a3d2e0d092a9245d092,0xa935d1e0d8aa3d209263db5da9098ae0,0xd20d3a11120d64d20d73d03d1127e109,0xd8131d1113a64d64d113a03d11103d03,0xa90909a9090ea913d3a1164d64d03d03,0xe96da974d09a90909a909a90e09a909,0x6d7a931da974d74d5ad0b0e74d96d02d,0x6d4a6da6d420d74d74d13dca5ad896d9,0x7db2d3a3b0000ae7d20d4a6d0004a6da,0x20da6d4000ae7de7d003ac5d076d00ae,0x3a1b20d43a3024d3a00e7d4b09f4d63d,0x333ac1d3ac1d33ac1d33a33733a3030a,0xe3c1df7d3ac1d3ac1d3a333f7d3af5d7,0xf5d7303e3f7d3a3331ef5d3a71e324d4,0xa24244242426ad2233f7df7d13d3af5d,0x491f60d446a2424460d91fb95e41a286,0xcdd221a205d6a208d1b5a6a6a22b91a4,0xd1a1b6a01d6a60d08d1a241dcdd260d2,0x60d80d0bcdd25a21a0b60d08d0b60d08,0x40e06d9e47a4445a1e4b91a15d81d08d,0xb80d80d445a44406d06daa44e9daa44,0x16d191e400d80e16d03fe425daa4406d,0xb94e4944d816d16d4415d00d445a416d,0xb9b91ae1d297ad297ad297ad291a0e6b,0xd295a49b6db6db9c6db9b6db6db9b91a,0xa1dddde944df2db6db6d25df2db91a7a,0xa1db9b91ae9e9f1dd9e918dddde9b9e9,0x9d9e6de9b91ab9b91ab91ae9b9d6da1d,0xdd98f6db91aa1da1dddde9e9b9e928db,0x994907a5ab98be94a84a10da1fb9e955,0x999b99926deddb9a1f8be9ab0edd8edd,0x55d00d2dd0e19430d00d4a019990ab29,0xa6a4a4a11d10d00d192dd00d1999490a,0xd6ae3d22d11111de949b3d36d817a5a5,0x121110b9136d1e3d1036d60db9126a05,0xd1111d00d190a33d430d30d00d4a81,0xd33dda1233d00d00d33d00d15d861d,0x36d6a6a11a0b60dfb01d0e6a11d111d2,0xe1b9136de3d11136d60d91d1111d6a12,0xd33d1e111d110e00d33d861d61d3e124,0x3d33ddada118101d100d33d33d861d33,0x91ab9b91ab9b91ab91ab90e1a84d00d3,0xaaa02dcacab1fca0eaa1ab91ab91ab9b,0xcafddfddaaaab1fca491a01d1acafdda,0xd19191e3193e3e92e319eb2e191e384d,0x8ad84d00d191933493038ad00d191944,0x52a7ac1f7a5a7943d2a2aba9a2a9a8ad,0x2a85fb192a19192a891b519858d19790,0x1902a4c1f430d8b4a05b02a58d1e2a19,0x68de9a91958d19fb192a2a1902a0a58d,0xda9d1fa978e918d68de9b0d68de968d,0xd70eb0d7d1f7a0daad79ad79ad9ada9b,0x7bada0db0db0d878d9ada968de9777b0,0xade9cade9a1dcad82daadb0d0edb0d77,0xbcad865dd998d891eddad81ed69e6dc,0xabd92ed2edb0dd9b0d7d9a0ddad88ead,0xd9806fd998df5fd969d969d9d9e9abd9,0xfb0d7770de1fd9d93ed2b2edd9896969,0x70d893b52d69d902f1ed69e9a1da1df1,0xbfad52d7b852df6d2ed0d92d878d70d,0xd0d4ed6b0e70dc2d81bd9b6b70d1ea5d,0x7b70d70d53d3e70d52d52da5d85ed8b8,0xdc2d70d52d52dc2d8b80ed0d38d0ed0d,0x9c2dc2d86ed8b8d0d6b70d70dcb70dc2,0x89f922fd97ed39d969e9e9d9d9b0d77d,0xbd2e39d955dd942d42d39a2d0ed9a0d,0xd9d932fd9f93b1bd3942dd9f9f912dd9,0x93939a0dd9f9f94bdd93bd393942d42d,0x4bf9394bf9f90e42d0e4bf9f9bada0dd,0x3b2bd393942d42d32fd989f9f97bf9f9,0x74a8ed88ed0909294a48d26f2909f9f9,0xa9a42fb8d897748d48db8d8ed0936f77,0x926d39c4d55989f950d9ed1b57a5aba9,0x8999399999f9f99ed390b42f89f99ed3,0x9989990aed0aaed990430d394a84a089,0x96bd579995bd0b2d0e99f9f9aed3956f,0x934d55bd990397ed3934d34d99595905,0x4d0990197bd5bd09999034d0e9939399,0x9900e9939390b395bd99993bd3934d3,0x952f39199959990190a52f19430d394a,0xd4d51b58950d62f59aa7a5aba9a59193,0x616111aa3962faaaa66f59aaaa39aa39,0x76f106bed8bedda61d11d11d11793939,0x935da92907d46d4a1229298bd3939bed,0x1d46d09ced35d4a46d8a09120911d2e0,0xd56d6afa29298bd40d05d6ae3de3d091,0xde3d56d60db9bb26a8e4d95d6a1a8b60,0x1e15152f4d20ded4ab9eed56d9b95dde,0xf9190a66d81430d30deed4a4a11d0695,0x8194d817903966d1fed10566d3979791,0xaa5796994d129bd280d63d1190d21279,0xd8179094d11179039194d59bd1094d16,0x18194d3939ea94dda9bdda61d1e17994,0xaa69fad7d22fa57922fa80d3994d19bd,0x3975dfa75d73d0efa7979fa61dfa61d6,0xafa82ffa797972f61dfa3975dfa8da39,0xe3975dfa3e7939390e61dfa393975df,0x393975d75d82ffa30d79dada5793975d,0x909246d0945da9098a46d2abdced0fd,0x11d46dced35d0911d46d8a11d0e0935d,0xa256dfa1a0b60d56dabd95d0fd2e3d09,0x8d56d95d6ac8de3d56d60d814d95d6a6,0x1d111d169111515152b5d21c8d11db9d,0x66d7966d7913939ea66dda61d61dd8d1,0xaaa74da9a9ca61e39aa63966dfed1115,0xdca84dca83d13d0eca0e39e8dca1a1ac,0x3d83dcaca92fcaae3917d83dca31ca17,0x63913983d83d17dca83dca4e3917dca8,0xbd0a2f4c5d2a17d17d83d83d92fca339,0x9bbde9493924d3329737339598939396,0x2f42a3f8d639bbd3036398f8d339393e,0x8d2e33919f939fed10ded4a79397bd0a,0x39bbd3300bf8d3932dbbd32d19392e3f,0xf8d39]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
def s44_x_8 := toC16 s44_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_8 : 76 = s44_d_8.length := by decide +kernel
def s44_d_9 : List (List Nat) := decSt W_tab 224 [0x4233e4bcf92,0x39ed682559a81,0x43606fecf81,0x39ed68255ea21,0x16e79bfe4bcf81,0x39ed6bb464f81,0x39ed6825590eb,0x4233e4bcceb,0x4233cf590e7,0x39ed6825590ff,0x7b4825590ff,0x41d60807382,0x399b44ae73fc2,0x16e79620559fc2,0x399b44aebc9cb,0x41d606049cb,0x41c34ebc9c7,0x2924aebc9df,0x398ae4a4ac5c7,0x3af40425345cb,0x151a7a0adec5df,0x3267dc1c74145c7,0x398ae874145c7,0x41d6dbb90e2,0x399e5877590e2,0x140aa35c4adec5c7,0x16e794f4dec5c7,0x3d013c25590e2,0x399e61d8345cb,0x3c44694dec5c7,0x399b44adec5de,0x3267dc182ed11a7,0x398ae42ed11a7,0x41d605411f5,0x399b448dd11be,0x399b448dd11a7,0x41c32dd11a7,0x29248dd11bf,0x399b45af510e2,0x3267dc182ed0e3f,0x2400182ed0e3f,0x398bc566ec5c7,0x63a60bb4dec5c7,0x398ae42ed0e3f,0x18c42ed0e3f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_9 : LevelNA s44_T 9 s44_d_9 := levelStepA_fast (nl := 76) (nx := s44_x_8) (decHints s44_P 2441 [0x91e0e1d293e00a1fd440d440d41d440d,0x91d291e01fd0a8f1db2f40d1e00a1fd2,0xd2209d3e0209d09d2210d09d10d240d2,0x9d1e009a923e08a19d27a929254d8a19,0x909a91e019d8a09209209d21e08a19d1,0xfd1e009090004b094cbd3e04cbdcbd40,0xd091e02fd0a02d09cbd42e09a00a2fd2,0x9229292292922909224b2910d240d243,0x90928a2ba29292000e29254d2929272,0x229229272972971efb8ac2f709729292,0xd29e92909e929297292982d2ac2f8a09,0x90e09a909a910d740d77729dbd29e9e1,0x2d7e5d77e5d729dbde5de5d70972909a,0xb09a986f29ba7dbd7770753d77754d79,0x440d2942996f4291e7dbd29a2d99e5d8,0x4d0e297293e0c4d0e294b097294e010d,0x1e02929a6f0ab2d092942e0729291e05,0xd4d090954d221d8a10d2b2f40d092297,0x21db1d09b1d209272dba9ba290d09028,0x10e09221d8a092209290d90d2f1db1d2,0x1d098a21d8a21d09a909290d0909202d,0xa990d90df3d121d8ab1d2a909a9098a2,0xd0e0990d90d09863d0921d09f4db1d09,0xd093e21d09b1d0e90db1d22db1d21d21,0x90d14d121d21db1db1d9a1b0990d09b2,0x429d29d429d009a1e0b5d2e093d0990d,0xaebdebd001b82d0000aebd429d000,0x710d740d7813d00ebd0a2bf3d29d49a0,0x2975e29092929ba777077754d7772977,0x72929d2dd2d772970e290909a909a977,0x13d3d2dd2d09a9292977297772977729,0x2d29b9d82929729729d2d72972972929,0x293fd0943d309d2d09293fd29391d29d,0xfd2976d3d2dd2d93d098299a7290ed2d,0x4d6ad40d41d440d6ad40d440d6ad40d3,0x4d494a4d44947a44a4db9494c5d6a0ea,0x15d4a4da4d05d424d6ab6f40d449a4da,0xa4fd7a45a27e04a4a0010d04a0025d49,0x2b91a492b3d0a6a24b945fdc5d6a4427,0x26a2c6f41e00a5fdb900b91a20000a6a,0xe1d29e929e929e90e6bb91a005fd0a6a,0x91a49bb5a2e6bb949494a2910de94949,0xe944db928db90e499928d0e4999b91ab,0xd28db91a4949d6f290e918db94949b3d,0x425a5a6a6a4a210d2b9e94949d6d9928,0x280d39d26a2491a02e6d6ab3d2d1d60d,0x1d24d6a80d6a6a21a2f1d1260d239d21,0xdd1db91a6a2116a2d1d86a21a0b60dd,0x6d1d1d60d80d80d39d21a0b60dd1d0b6,0x9d16ab9138d6ad1d6a80d80d6a1b91af,0xd1d1db980dd1dd1db9122d11d1d180d3,0x1d1dd1d80d80d39d10b01d15bb9d1dd1,0x430d15d430d3e04a5e07a2e026db955d,0xdc0d4007a00afbdfbdd6d190afbd430d,0x32932933e4949d4e4984d19fbd0a0bf6,0x7a49349d3b949db9494925d494991d29,0x795e084d349d49d26db94949e6f29,0x6fd79479c0d794430d794e04a4a7e079,0x979790a7979f9fb19790a0a797946fd4,0x5e53939d2f0a1e796fd400500ad2f393,0x69696690d12202d11126969225511e51,0x69f6f212553e67e69662280d180d1211,0xa943d333a93a9661aa959689be61e169,0x1e32e6e91a4934931a331ae2f6662937,0x772a1e37fd7fd66e2f1a3a95671d37fd,0x4a08959692a795aad192a550222a4929,0x2a190a192a192a1979419430d82d0e2a,0xb19192a2a19192a27d19792a79002a19,0x792a78d1902a07f192a2af2f2a1927df,0x92a27d2a792a5b1902a192a192a27d2a,0x1979790a4e19fb1919c0d1941930d191,0x191927d27d79fb1e19f2f2a52a1e19fb,0x4d0cd0cde90cd668b898992d7788d3e7,0xe8959d898bad898b89666968b8989e94,0x3edba79a4e7898988898d6690cde9770,0xd1cd7ae95a1cde91cd666898953d77ba,0x6b50d0e65d898966659656668989e918,0x65d661cde9770e8958959898965d8999,0x9950b2994929779989891bd998f1f65d,0xa0a2d0e998989990990895969992bd39,0x912d197999399979430d99d6d9919394,0xd9909901bdf99999190afadf912d12d9,0x4ed399969d69d999903f99f9f91b3969,0x9912d99399969d99f9f9099f99912d99,0x794f930d0e1912d193939194af9099f9,0x95990af90bdf97bf9f912d1919fb1939,0xa96649490ef91912d1b397969d1903f9,0x5a3e49649495959ba299aa9c4ddba9db,0x60e850d0e37d9937d0e592e659597abb,0x85ed9937d37d66494917f2952e1b5689,0xdaa90daa2a913fa91aa91e657e659598,0xaa661aaaaa21a80daa1aaa66b2d1a990,0xa8fd8fdaa1a13fa9592e6aa618fd690e,0xf419004a4a7e089000899e066a8d1aaa,0xa1e195ed0e190a394194430d1941927,0xa21e1937f0aa8d39194005900a19190a,0xd0e695157a25a5a22f47dbaba7ed45d9,0x9555668d4d45d1269695552289659650,0x5d203bd663e6965513e5662e6d47d696,0x21190d221551810664bd169695547d24,0x90aea430d30d8b4a061691b8d7915512,0xf6d1dada79da79f3d2e1fb190814bd17,0x39eada1139ea1ea397911179179ea791,0x981391ea16bd7911dada1179d1797981,0x79fb19790a79ea7947930d30d798b4a7,0x39eaeada79da0e79391ea179d7911da1,0xeadada79d15139ea39390e79ea0e7939,0x23f269695e566280d80d6969223939ea,0x6687bd696923f25a501d2662e6966f4d,0x1e692280d80d72f47d90d90deed45d22,0x6966863d45d126969224e5692e5151e6,0x7d245d255b8d0fd663e6966238d47d69,0x1d21e190d131d211511166abd169694,0x793911abd179ea797bdda11611169111,0xea11ea139da1155d1da1eaea1114d6e1,0xd1791c8d39eaeadada118111a8d139ea,0x793979ea798bdda791391ea1dada1179,0x79d10795139eaea39daeaea391ea1da1,0x9fda99fda91aa902fe6d8d39eaeadada,0x1a9fda959656e8de8d1a26daa1aaa93d,0xb5d3e0ba09a09a3e08c8de8de8d47f,0x794e2d0004e2d7ae2d7a45ae2de2d479,0x579050d0a62d62d2bd3979007900a62d,0xb8d79e2d41e00a62d62d00089395957f,0x30d4a0593598908933f390062d0a53bd,0x396e9e934929773003f93190af919794,0x19319319393313d333898935959371d3,0xf0d39191e319193f9193f0df91933919,0x3771e3f9319f0df919f9191933593893,0x1976d8e371d33333f363c6de93349329,0xd333393f0d393384d3193f0d1932d32d,0xe062d9e0f0df0dc8d3932d19330333f0,0xd794e2d4e2dc0de2d4430de2de2d479e,0x2df9391967f0a0a62d62d4ed39790a62,0x3f3962d0a4bdab6bd79e2d41e00a62d6,0xf9190a394430d194194193941909fe04,0x7f4008900a0aafdf90aafd19f9f979f9,0xd195b19031919030ef919afd0a39398,0x39332d193389d30a19f90e19fb194193,0x391919f91933f0d3393193f91933f0d3,0x9191989d3593f90e19f90e1939393e19,0x89d319f0df919f90e193193f0df0d393,0x2d19f0d389d332d3f0d343f332d32d33,0xd3932d1989d3593019f0d39f0d1932d3,0xf0df0dd8]) s44_cfg s44_l_8 s44_n_8 rfl (by decide +kernel)
def s44_x_9 := toC16 s44_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_9 : 45 = s44_d_9.length := by decide +kernel
def s44_d_10 : List (List Nat) := decSt W_tab 224 [0x4233e4bcf81,0x41d60559fc2,0x399b44ae730e2,0x3af40425590e2,0x399b44b2cdce2,0x16e796205590e2,0x399e61d8590e2,0x6418f1205590e2,0x399b44adec5cb,0x41d605345cb,0x399b44adec5c7,0x41c34dec5c7,0x399b44adec5df,0x2924adec5df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_10 : LevelNA s44_T 10 s44_d_10 := levelStepA_fast (nl := 45) (nx := s44_x_9) (decHints s44_P 780 [0xd57d0eba10d41d57d10d57d57d10d57d,0xaba07d99d822d0ebaf1d0e1d07d99d10,0xd07d843d57d10dbaba002d07d99d99db,0x10db3d10d4a10d0e5a853dbaba92d099,0x490b2db3d2cd1e5ac4d5a5a4a10d41d0,0x4d5a5a97f10d049b3d2cd49b3d2cdd4d,0x555ba5ba59a54a063d49f4d02cdb3d8e,0x2d4fd69695557a57a55a54a0e1d004a0,0xf0060e6906965502e5895550b555660b,0x9a0f1d4e05006673d069691e54fd2a7,0x69563cd7a05a05a1e0693cd3cd4500ba,0x89059000694cd4cd50d04cd1e065055,0x55ba59a549793d61e04cd6914d53cd40,0x9592e495557a57a55a5595922d297697,0x54949b7f72e5969691b3e505550b5555,0x9bb89895991d2e757759598b5d69691e,0x6957a895a898959e9d4d496949665ba8,0xd8976d8959d898959d596959d1b55665,0x824d59d6965c7f49778989c5d8989850,0x2d00ba59ba599adb4a04a04a00e8959,0x5959049497a595a594949d7f49495959,0x5901e5905cd50d2e590615d1b5595cd6,0xe0595944d059595cd5cd25d64949e7f0,0x95a8989590004496649ba89bb8989596,0x989bfd59008989589895900667a895a8,0x95900bfd0a66f7f4900590850d89bfd8,0xb55518d50b56957a55a5a55ba59a50e8,0xd501d5556643d31d2696931d55522551,0x69655514d55569555662e4d01d696901,0xf6d01d531d668d6d696901d231d2662e,0x1d631d82d31dfb690e31d56538d5695,0x625d696cd6cd696cd601d01df3d01d69,0xa9a0084d6855d6cd6901d01d31dcb9a5,0x89059050d000aad0507a7a005a0ba09,0x4c0d00f4d0c0d04c0dc0d4c0d0092d8e,0xd00a72d72d0072d02bb5d0073d00a72d,0xc0d0053f0878d72d0a2bd6dc0d41e044,0x4ec0d4a04a04a04a00ed072d0bad0c0d,0xe6dc0dc0d53f09a00e72d2b13d72d72d,0xb5597a595a59ba599a59898d72d72d2b,0x949890e5953d5e7595989850d59890e1,0x90e5971d71d890e591e6890e592e4964,0x8959892b78d71d71d66494977890e598,0xcd771d77cd77cd759895971d89598959,0x93d671d6c6d63d4971d49c6dc6d499b7,0x88d71d71d84d6c6d497cd79a5971d71d,0x2b]) s44_cfg s44_l_9 s44_n_9 rfl (by decide +kernel)
def s44_x_10 := toC16 s44_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_n_10 : 14 = s44_d_10.length := by decide +kernel
def s44_d_11 : List (List Nat) := decSt W_tab 224 [0x41d605590e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_11 : LevelNA s44_T 11 s44_d_11 := levelStepA_fast (nl := 14) (nx := s44_x_10) (decHints s44_P 32 [0x8f1d50d50d0e7ae1d3e7a9a9a41d5e9a,0xa2d50d50d892d7a7a9a9a843d2e50d88,0x888]) s44_cfg s44_l_10 s44_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowNA s44_R s44_T 12 := lowSearchA s44_B s44_l_11 (by decide +kernel)

def T_raw : Nat := 17365035369061157546
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s44_B (by change LowNA s44_R s44_T 12; exact s44_L) h hlt

end PEqualNP.Outside.V_meta_128242__k12

theorem PEqualNP.Outside.V_meta_128242__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365035369061157546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365035369061157546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128242__k12.upper, PEqualNP.Outside.V_meta_128242__k12.lower⟩
