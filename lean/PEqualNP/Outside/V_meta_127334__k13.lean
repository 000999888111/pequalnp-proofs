import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127334__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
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
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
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
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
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
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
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
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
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
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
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
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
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
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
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
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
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
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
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
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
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
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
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
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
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
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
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
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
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
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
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
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 15914838024376868060
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18085043209519168250
def w4 : Nat := 3472328296227680304
def w5 : Nat := 17361641481138401520
def w6 : Nat := 18374966859414961920
def w7 : Nat := 17940362863843014904
def w8 : Nat := 14178673876263027908
def w9 : Nat := 9838263505978427528
def w10 : Nat := 4919131752989213764
def w11 : Nat := 723401728380766730
def w12 : Nat := 17216961135462248174
def w13 : Nat := 17506321826814554866
def w14 : Nat := 12731870419501494448
def w15 : Nat := 17072280789786094828
def w16 : Nat := 3038287259199220266
def w17 : Nat := 12153149036796881064
def w18 : Nat := 3617008641903833650
def w19 : Nat := 5787213827046133840
def w20 : Nat := 2459565876494606882
def w21 : Nat := 11574427654092267680
def w22 : Nat := 18438018216285503456
def w23 : Nat := 18422255377067868072
def w24 : Nat := 18229723555195321596
def w25 : Nat := 14468034567615334600
def w26 : Nat := 18374403900871474942
def w27 : Nat := 1012762419733073422
def w28 : Nat := 14902075604643794638
def w29 : Nat := 144680345676153346
def w30 : Nat := 6076574518398440532
def w31 : Nat := 10127624197330734220
def w32 : Nat := 12288259087233755784
def w33 : Nat := 18432388630850633676
def w34 : Nat := 18442521884633399280
def w35 : Nat := 67555025218437360
def w36 : Nat := 18446463479201071308
def w37 : Nat := 18446518884279202608
def w38 : Nat := 57421771435671756
def w39 : Nat := 17361376567555522560
def w40 : Nat := 281105609588650
def w41 : Nat := 18446687779573189836
def w42 : Nat := 18446743854666219468
def w43 : Nat := 18422762114489437320
def w44 : Nat := 18446462603027742720
def w45 : Nat := 12153244694308519848
def w46 : Nat := 278159262022908
def w47 : Nat := 17361654726817545468
def w48 : Nat := 12297642319467380872
def w49 : Nat := 18446742978492890880
def w50 : Nat := 3688504376926679856
def w51 : Nat := 17364755143450165452
def w52 : Nat := 225176545447116
def w53 : Nat := 1085099281151364108
def w54 : Nat := 12297791853048793224
def w55 : Nat := 6148914618222073156
def w56 : Nat := 17361641532678009084
def w57 : Nat := 12658087519903715208
def w58 : Nat := 6148895926524396612
def w59 : Nat := 17723341241522189556
def w60 : Nat := 18442465603381939392
def w61 : Nat := 11574438692158220970
def w62 : Nat := 6076556857492915268
def w63 : Nat := 17651002172490708212
def w64 : Nat := 18229670572478745804
def w65 : Nat := 262705969688302
def w66 : Nat := 18446478056320077326
def w67 : Nat := 18446727516610621680
def w68 : Nat := 269328809260276
def w69 : Nat := 17216923606038006988
def w70 : Nat := 3684000708578784032
def w71 : Nat := 18420003542893920160
def w72 : Nat := 18422818335611355050
def w73 : Nat := 1083695196212432650
def w74 : Nat := 281406257299440
def w75 : Nat := 18446479138651836170
def w76 : Nat := 66991920646062284
def w77 : Nat := 280375465148160
def w78 : Nat := 70932776479359228
def w79 : Nat := 868346987639799036
def w80 : Nat := 18445899635894321148
def w81 : Nat := 281457796907004
def w82 : Nat := 18446463685359501564
def w83 : Nat := 868082074056920076
def w84 : Nat := 17365019232399323388
def w85 : Nat := 264965122486524
def w86 : Nat := 57685860384829692
def w87 : Nat := 14699973487531969536
def w88 : Nat := 71776995251257548
def w89 : Nat := 876173328588
def w90 : Nat := 1080880403494997760
def w91 : Nat := 18374910784321932288
def w92 : Nat := 1085101488764554766
def w93 : Nat := 11574445314997792944
def w94 : Nat := 18446537661876225092
def w95 : Nat := 4222176191250444
def w96 : Nat := 6148913587429921876
def w97 : Nat := 71777201409687804
def w98 : Nat := 18379189035606212364
def w99 : Nat := 1085102579686248204
def w100 : Nat := 17365863657329651964
def w101 : Nat := 11574436484545030312
def w102 : Nat := 18446740762289765628
def w103 : Nat := 1085086035472220160
def w104 : Nat := 70932570320928972
def w105 : Nat := 17723342323853948400
def w106 : Nat := 14757394382794312704
def w107 : Nat := 18446744009285042160
def w108 : Nat := 3689348801857008432
def w109 : Nat := 12659530225188581290
def w110 : Nat := 14974415764596969420
def w111 : Nat := 18413248040372076424
def w112 : Nat := 12297641735351828480
def w113 : Nat := 18377781652132396810
def w114 : Nat := 4919281870686178508
def w115 : Nat := 18422817605466914560
def w116 : Nat := 14757432788391882478
def w117 : Nat := 18374967589559402410
def w118 : Nat := 187647121205930
def w119 : Nat := 15987159432502824140
def w120 : Nat := 9838338564826909900
def w121 : Nat := 17723336826295808240
def w122 : Nat := 11574515958619894000
def w123 : Nat := 18398892232440938240
def w124 : Nat := 18446475848706886668
def w125 : Nat := 18388477864458649392
def w126 : Nat := 264913582878960
def w127 : Nat := 18432387754677305088
def w128 : Nat := 18446725308997431022
def w129 : Nat := 17361429550272098352
def w130 : Nat := 18389322083230547712
def w131 : Nat := 14770906264011328764
def w132 : Nat := 868294004923223244
def w133 : Nat := 18442520853841248000
def w134 : Nat := 14757448241684217084
def w135 : Nat := 18374967890207113200
def w136 : Nat := 12659524727630441130
def w137 : Nat := 14974412466062085324
def w138 : Nat := 13889326430589865164
def w139 : Nat := 18379188984066604800
def w140 : Nat := 3689348595698578176
def w141 : Nat := 1085102528146640640
def w142 : Nat := 18446743708637331370
def w143 : Nat := 6148914326164296960
def w144 : Nat := 14771750482783227084
def w145 : Nat := 14699974363705298124
def w146 : Nat := 47851476196393130
def w147 : Nat := 18446650250148948650
def w148 : Nat := 6148820867675914240
def w149 : Nat := 13889313184910721216
def w150 : Nat := 14757170082422194176
def w151 : Nat := 3689292520605548544
def w152 : Nat := 71776119077928960
def w153 : Nat := 5497853135693827148
def w154 : Nat := 17294100526232829132
def w155 : Nat := 17294086455919964160
def w156 : Nat := 17351508227355635916
def w157 : Nat := 18216212550151634124
def w158 : Nat := 18389305796714557488
def w159 : Nat := 3689345503322124336
def w160 : Nat := 11577242446809702570
def w161 : Nat := 66429108131463404
def w162 : Nat := 14757311369666396288
def w163 : Nat := 18446639212082995360
def w164 : Nat := 3689327842416599072
def w165 : Nat := 17653254006664656124
def w166 : Nat := 4340410370284600380
def w167 : Nat := 18158790778715962368
def w168 : Nat := 922126094231669964
def w169 : Nat := 3732415143318664140
def w170 : Nat := 1084258154755919628
def w171 : Nat := 6144129543616877892
def w172 : Nat := 18432372086636605632
def w173 : Nat := 11576679488266215592
def w174 : Nat := 5788339744133107796
def w175 : Nat := 17307597460963651632
def w176 : Nat := 1152654100211371212
def w177 : Nat := 18379132960513182732
def w178 : Nat := 17294086662078394416
def w179 : Nat := 18374967735588290508
def w180 : Nat := 6072070850050544708
def w181 : Nat := 277953103592652
def w182 : Nat := 18446476673340607692
def w183 : Nat := 18446612720724707464
def w184 : Nat := 17207390840222969548
def w185 : Nat := 4957412933946328268
def w186 : Nat := 12249977906276641280
def w187 : Nat := 14766965554206919918
def w188 : Nat := 14719114078010526788
def w189 : Nat := 18446674533894045888
def w190 : Nat := 18378344610675883788
def w191 : Nat := 3377751260921868
def w192 : Nat := 13245679143948
def w193 : Nat := 18446515585744318512
def w194 : Nat := 18446686903399861248
def w195 : Nat := 281251638476748
def w196 : Nat := 3674993371882992384
def w197 : Nat := 18446518678120772352
def w198 : Nat := 18446726485818470400
def w199 : Nat := 14703351238792891404
def w200 : Nat := 18446463633819894000
def w201 : Nat := 14973571339666640844
def w202 : Nat := 13892690936171643084
def w203 : Nat := 18446479095702163200
def w204 : Nat := 14757382013288497344
def w205 : Nat := 71777149870080240
def w206 : Nat := 14757183328101338124
def w207 : Nat := 14757451334060670924
def w208 : Nat := 14757170958595522764
def w209 : Nat := 18446674585433653452
def w210 : Nat := 289360691352306692
def w211 : Nat := 16544214028044
def w212 : Nat := 18446743803126611904
def w213 : Nat := 14757382064828104908
def w214 : Nat := 3689349471871906764
def w215 : Nat := 18229722472863562752
def w216 : Nat := 1082331758844
def w217 : Nat := 18446743030032498444
def w218 : Nat := 17578660955975578368
def w219 : Nat := 18446727310452191424
def w220 : Nat := 16492674420480
def w221 : Nat := 17365810674613076172
def w222 : Nat := 14757395207428033728
def w223 : Nat := 13889313236450328780
def w224 : Nat := 18446739679958006784
def w225 : Nat := 18446729784353354496
def w226 : Nat := 9982943851654580874
def w227 : Nat := 18446479147241770764
def w228 : Nat := 18432123923426184972
def w229 : Nat := 1080880455034605324
def w230 : Nat := 211982405910732
def w231 : Nat := 868085372591804172
def w232 : Nat := 18429010879589711808
def w233 : Nat := 4539697694678990592
def w234 : Nat := 17348130476094714048
def w235 : Nat := 224300372118528
def w236 : Nat := 13527330841448594362
def w237 : Nat := 6147507294877799760
def w238 : Nat := 67818908009165040
def w239 : Nat := 12320347724212513530
def w240 : Nat := 281470681787050
def w241 : Nat := 1084258154755657480
def w242 : Nat := 18446744069414584320
def w243 : Nat := 16557098928650
def w244 : Nat := 18432388630846177160
def w245 : Nat := 17361658038237330170
def w246 : Nat := 14757395257822316680
def w247 : Nat := 16545640111880
def w248 : Nat := 17577817561904510960
def w249 : Nat := 18446727515178967200
def w250 : Nat := 3674993373023860480
def w251 : Nat := 18446727512315658240
def w252 : Nat := 3688504378071742320
def w253 : Nat := 3689348814455579170
def w254 : Nat := 18446744072277895850
def w255 : Nat := 1085102592486935050
def w256 : Nat := 8608480566299468322
def w257 : Nat := 14757395255531667456
def w258 : Nat := 16557098929930
def w259 : Nat := 17364456273855836410
def w260 : Nat := 18446518895732466210
def w261 : Nat := 18446744073625336570
def w262 : Nat := 17361658036889889450
def w263 : Nat := 18229723555127949560
def w264 : Nat := 281251638476680
def w265 : Nat := 6144129543612421376
def w266 : Nat := 281470681807610
def w267 : Nat := 18446727516526407920
def w268 : Nat := 17365863670214226170
def w269 : Nat := 71777214289019050
def w270 : Nat := 14973571338588426120
def w271 : Nat := 14757170082422211652
def w272 : Nat := 18229710309516178676
def w273 : Nat := 15453292333578
def w274 : Nat := 18446744073701752712
def w275 : Nat := 281470681808776
def w276 : Nat := 281470681808810
def w277 : Nat := 14757395258963184776
def w278 : Nat := 17361658038237331450
def w279 : Nat := 6196766166001254570
def w280 : Nat := 18398892597507587840
def w281 : Nat := 6148914691230946560
def w282 : Nat := 6196766167427339690
def w283 : Nat := 18446744073692839680
def w284 : Nat := 12288259087224842752
def w285 : Nat := 18432388630837264128
def w286 : Nat := 225176545429640
def w287 : Nat := 18446462601596108800
def w288 : Nat := 18446744073709529770
def w289 : Nat := 18446463698244403370
def w290 : Nat := 262705969670826
def w291 : Nat := 93823560581120
def w292 : Nat := 18374967735588290440
def w293 : Nat := 18374967954631622570
def w294 : Nat := 6148914694094258090
def w295 : Nat := 17216961134316923562
def w296 : Nat := 18446744069414628010
def w297 : Nat := 17361656934430735098
def w298 : Nat := 2459565878785256106
def w299 : Nat := 281397667364778
def w300 : Nat := 18446744073703980970
def w301 : Nat := 14757395255540580488
def w302 : Nat := 18446744069425725610
def w303 : Nat := 6148914689804861440
def w304 : Nat := 12297829379609722880
def w305 : Nat := 2863311530
def w306 : Nat := 3435973836
def w307 : Nat := 12297829383618359022
def w308 : Nat := 12297829380182385186
def w309 : Nat := 2290649224
def w310 : Nat := 18446462603027760196
def w311 : Nat := 1145324612
def w312 : Nat := 12297829382461893120
def w313 : Nat := 1095216660650
def w314 : Nat := 43690
def w315 : Nat := 18441958926085455786
def w316 : Nat := 9570295248191658
def w317 : Nat := 18446650250148948480
def w318 : Nat := 9838263503687778304
def w319 : Nat := 18446744071705233544
def w320 : Nat := 8608480565726806016
def w321 : Nat := 4919131751843889152
def w322 : Nat := 18446744070559908932
def w323 : Nat := 13527612317570695168
def w324 : Nat := 4289396650
def w325 : Nat := 4919131755279862988
def w326 : Nat := 14757395256676992068
def w327 : Nat := 18374966859426103210
def w328 : Nat := 9838263507123752140
def w329 : Nat := 12249977907702726400
def w330 : Nat := 11141290

def s0_T : Nat := 8536140394893047414
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16,32,64]
def s0_QM : List Nat := [1,8,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 17863237543385298918
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,5,6,7,8,9,10,12,15],[0,3,4,11])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,32,64,128,256,512,1024,4096,32768]
def s1_QM : List Nat := [1,8,16,2048]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 10 4 16 73300775185 1099511627775 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [1504]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 3761688987579986996
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32]
def s2_QM : List Nat := [1,2,8,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w2,w7],[w8,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w9,w2,w5],[w10,w2,w5],[w2,w5,w3],[w11,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1736164148113840152
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,2,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s3_d_2 : List (List Nat) := [[w9,w12,w5],[w0,w2,w13],[w0,w14,w2],[w0,w15,w5],[w16,w2,w5],[w17,w2,w5],[w18,w0,w5],[w11,w19,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 8 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w9,w0,w2,w5],[w0,w2,w12,w5],[w20,w0,w2,w5],[w21,w0,w2,w5],[w0,w2,w5,w3],[w11,w0,w2,w5],[w4,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 8) (nx := s3_x_2) (decHints s3_P 10 [581519483136]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 7 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 7) (nx := s3_x_3) (decHints s3_P 12 [451118976617130256]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 6143566585073390914
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(3689348814741910323,4,[2,0,3],false),(71777214294589695,5,[1,2,0],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(0,0,1),(1,3,2)]),(1,[]),(1,[(3,0,1)]),(2,[(1,1,2),(2,3,0)]),(2,[(1,0,2),(2,3,1)]),(0,[]),(2,[]),(1,[(0,0,1)]),(2,[(1,0,2)]),(2,[(3,1,2)]),(2,[(1,0,1)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[1,6,8,10,12],[0,2,3,4,5,7,9,11,13])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,64,256,1024,4096]
def s4_QM : List Nat := [1,4,8,16,32,128,512,2048,8192]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 12 12 511 5 9 512 68853957121 35184372088831 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,6,7,5,9,10,3,11,13,15,12,4,14,23,24,16],[20,0,1,8,25,17,18,19,21,22]]
def s4_d_3 : List (List Nat) := [[w0,w2,w12,w22],[w0,w2,w5,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [31595]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w11,w0,w2,w3,w6],[w0,w2,w3,w24,w6],[w0,w25,w5,w3,w6],[w0,w2,w5,w26,w6],[w27,w0,w2,w12,w6],[w27,w0,w2,w5,w6],[w27,w0,w2,w6],[w0,w2,w28,w5,w6],[w29,w0,w2,w5,w6],[w17,w0,w2,w5,w6],[w30,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 18 [3328495158299394144,145915926]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 11 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w2,w12,w5,w6],[w11,w0,w2,w5,w6],[w0,w2,w5,w24,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 11) (nx := s4_x_4) (decHints s4_P 69 [11170057041808993024,4910122180604639505,11611777485963571217,11363004326081814801,1657332428473166683,10098]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 3 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 3) (nx := s4_x_5) (decHints s4_P 26 [121630319321303968,599380170121729]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 8391460049216894068
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32,64]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 8607636129915893620
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,16,32,256,512]
def s6_QM : List Nat := [1,2,8,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 5 4 16 69905 1048575 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8970181431921507452
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,64]
def s7_QM : List Nat := [1,2,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_1 : List (List Nat) := [[w31,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w9,w2,w5],[w10,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 6877101567236923248
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,13])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,256,512,1024,4096]
def s8_QM : List Nat := [1,4,128,8192]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 7 4 16 17895697 268435455 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1504]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [2,4,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 18307411834196524560
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,9,10,12],[0,5,6,8])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,512,1024,4096]
def s10_QM : List Nat := [1,32,64,256]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6878227484323897204
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,3,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4,5,6,8,11,12,14],[0,3,7,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32,64,256,2048,4096,16384]
def s11_QM : List Nat := [1,8,128,8192,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 31 8 5 32 35468117025 1099511627775 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,3,0,5,1,4,6]]
def s11_d_3 : List (List Nat) := [[w32,w5,w6,w33],[w0,w5,w33,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w5,w6,w33],[w0,w2,w5,w6,w34],[w35,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [12887213378]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 14 [7142709369256153568,2]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 15384531076412134784
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s9_B s9_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[7,8,10,14,15],[3,5,6,9])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [128,256,1024,16384,32768]
def s12_QM : List Nat := [8,32,64,512]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 5 4 16 69905 1048575 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 15947489619899112784
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [16,64,256,32768]
def s13_QM : List Nat := [1,4,32,128,512]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 4 5 32 33825 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 17795682518166861558
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,128]
def s14_QM : List Nat := [1,8]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 3 4 2 4 85 255 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3]]
def s14_d_1 : List (List Nat) := [[w11,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w5,w24],[w11,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 2 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12321]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 6872268131299963764
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (18374966859414961920,4,[4,0,2,1],true) := mkSlice (w := 8) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(93823560602965,4,[1,3,2],false),(14355442858917939,4,[0,2,4],false),(12249977906276641280,3,[4,2,1],true),(17294086455919964160,3,[4,0,1],true),(16557098929935,4,[0,1,3],false),(47851476196393130,4,[1,2,4],false),(71777214294589695,6,[0,1,2,4],false),(1095216660735,3,[0,1,2],false),(2459565876494606882,4,[2,4,3],false),(18374966859414961920,4,[4,0,2,1],true),(14757395258967641292,4,[4,2,3,0],true),(361700864190383365,4,[1,3,4],false)]
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[(1,0,2)]),(5,[]),(6,[]),(4,[(3,0,1)]),(7,[]),(1,[(0,0,1)]),(8,[(1,0,2)]),(9,[]),(8,[(1,1,2)]),(4,[(0,0,1)]),(10,[]),(1,[(0,0,2)]),(6,[(1,1,3)]),(1,[(3,0,2)]),(8,[]),(11,[]),(11,[(1,0,2)]),(6,[(2,2,3)]),(6,[(1,2,3)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,4,5,6,8,9,12,13,16,17,18,19,20,25,26,27,28,30],[0,1,3,7,10,11,14,15,21,23,29,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,16,32,64,256,512,4096,8192,65536,131072,262144,524288,1048576,33554432,67108864,134217728,268435456,1073741824]
def s15_QM : List Nat := [1,2,8,128,1024,2048,16384,32768,2097152,8388608,536870912,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 26 26 4095 18 12 4096 (ofL [281543712968705,281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[6,1,8,5,9,4,14,17,7,11,2,21,10,15,19,22],[3,16,0,20,18,27,26,30,36,37,31,99,13,34,39,40],[42,44,102,24,32,38,41,43,45,82,84,96,28,29,33,35],[23,47,48,50,52,53,54,55,56,58,61,63,78,81,98,103],[113,114,146,46,49,57,59,60,65,68,71,77,80,87,90,91],[92,95,97,100,104,106,118,119,120,125,135,143,144,145,25,155],[12,51,64,69,70,72,73,76,79,83,85,88,89,93,94,105],[107,108,115,116,117,121,122,123,127,129,130,131,132,134,138,139],[140,142,147,150,152,153,154,62,66,67,74,75,86,101,109,110],[111,112,124,126,128,133,136,137,141,148,149,151,183,156,157,158],[159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174],[175,176,177,178,179,180,181,182,184,185,186]]
def s15_d_3 : List (List Nat) := [[w0,w5,w36,w37],[w38,w0,w39,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w40,w0,w5,w34,w41],[w40,w0,w5,w41,w42],[w0,w5,w43,w44,w42],[w45,w2,w5,w24,w44],[w46,w0,w47,w6,w41],[w48,w2,w5,w36,w49],[w50,w0,w5,w44,w36],[w38,w0,w5,w44,w37],[w38,w50,w0,w39,w44],[w0,w2,w51,w34,w44],[w52,w53,w54,w5,w6],[w55,w5,w44,w41,w49],[w0,w56,w44,w41,w49],[w57,w5,w6,w44,w41],[w58,w59,w44,w41,w49],[w58,w5,w6,w60,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 10 [1926058178256806267]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w52,w46,w0,w47,w49],[w0,w2,w39,w6,w37],[w50,w61,w2,w6,w44],[w62,w63,w64,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 5 [5483427]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ s15_d_4_1)
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 s15_l_4_1)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 20 = s15_d_4.length := rfl
def s15_d_5_0 : List (List Nat) := [[w27,w0,w5,w6,w44,w41],[w65,w0,w5,w6,w41],[w0,w2,w5,w6,w44,w66],[w65,w0,w2,w5,w6,w67],[w65,w0,w2,w5,w49],[w21,w2,w63,w6,w44],[w0,w5,w63,w6,w44,w41],[w68,w0,w2,w5,w6,w44],[w0,w63,w6,w44,w41],[w68,w0,w2,w63,w6,w44],[w0,w2,w63,w44,w49],[w10,w69,w5,w6,w44],[w70,w0,w2,w5,w71,w44],[w21,w2,w72,w34,w44],[w50,w21,w0,w2,w6,w44],[w11,w50,w0,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 67 [12833884704163921937,1952340266504561073,1882981493281171483,17983474173729046545,8887768633055138386,22375679411]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w0,w5,w72,w34,w44,w41],[w73,w0,w5,w6,w44,w41],[w0,w5,w72,w44,w41,w42],[w40,w0,w5,w6,w41],[w0,w5,w6,w43,w44,w41],[w40,w0,w2,w5,w34,w44],[w74,w0,w2,w5,w72,w44],[w0,w2,w5,w6,w44,w75],[w40,w0,w2,w5,w49],[w76,w0,w69,w5,w6,w44],[w52,w17,w5,w24,w6,w44],[w46,w17,w2,w5,w6,w44],[w77,w17,w2,w5,w24,w44],[w30,w2,w39,w24,w6,w44],[w46,w30,w2,w5,w6,w44],[w77,w30,w2,w5,w24,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 67 [2269519424499835,9262418699086757905,4640321128085127632,6209164272061130672,12804492598381124459,1394]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w30,w5,w6,w44,w41],[w30,w2,w5,w44,w49],[w78,w0,w5,w6,w44,w41],[w46,w0,w5,w6,w41],[w79,w0,w2,w24,w6,w44],[w0,w2,w39,w6,w80,w44],[w78,w0,w2,w39,w6,w44],[w61,w2,w24,w6,w44],[w81,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w82],[w46,w0,w2,w47,w6,w44],[w46,w0,w2,w5,w49],[w83,w54,w5,w6,w44,w41],[w0,w5,w33,w44,w41,w49],[w0,w5,w84,w6,w44,w41],[w0,w2,w39,w84,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 68 [12804334837261074568,11633773804680688161,7440247727476060858,4851280372338811936,27443896484313652]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w85,w0,w2,w5,w6,w44],[w48,w2,w5,w6,w44,w36],[w0,w2,w5,w34,w44,w36],[w0,w2,w5,w44,w36,w49],[w0,w2,w5,w36,w49],[w0,w2,w5,w44,w36,w42],[w38,w54,w5,w6,w44,w41],[w38,w0,w5,w34,w44,w41],[w38,w0,w5,w44,w41,w49],[w38,w50,w0,w5,w44],[w38,w0,w2,w39,w34,w44],[w74,w38,w0,w2,w5,w44],[w0,w2,w5,w51,w6,w44],[w38,w0,w5,w64,w6,w44],[w86,w0,w2,w5,w6,w44],[w54,w87,w5,w6,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 61 [3906056573091355425,6995131182664989472,8143553985470219350,15360746674546393435,32735768358366260]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w52,w54,w5,w6,w41],[w53,w54,w2,w5,w6,w44],[w88,w54,w2,w5,w6,w44],[w53,w58,w2,w5,w6,w44],[w58,w2,w5,w44,w41,w49],[w77,w58,w2,w5,w44,w41],[w58,w5,w6,w44,w41],[w58,w2,w5,w44,w49],[w0,w47,w6,w44,w41],[w52,w0,w5,w41,w49],[w52,w53,w0,w5,w6,w41],[w0,w2,w5,w6,w60,w44],[w0,w5,w44,w41,w49,w42],[w89,w0,w5,w44,w41,w49],[w54,w5,w6,w34,w44,w41],[w90,w54,w5,w6,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 64 [700269578523024283,16179334504988127451,11790628479649589426,653125381988856587,13973263209733499678,62995258]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w53,w54,w5,w6,w44,w41],[w54,w5,w91,w6,w44,w41],[w88,w54,w5,w6,w44,w41],[w92,w0,w5,w6,w44,w41],[w0,w5,w59,w6,w44,w41],[w0,w59,w6,w44,w41],[w58,w5,w59,w6,w44,w41],[w58,w59,w6,w44,w41],[w58,w93,w6,w44,w41],[w58,w5,w6,w44,w94,w41],[w58,w5,w6,w34,w44,w41],[w53,w58,w5,w6,w44,w41],[w58,w5,w6,w44,w41,w49],[w58,w5,w44,w41,w49],[w77,w58,w5,w44,w41],[w88,w58,w5,w6,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 65 [12153148430553298907,3110725972924046123,1982066214586319288,13549281796376606734,281477931649944711,152832569247880]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w53,w0,w6,w34,w44,w41],[w88,w0,w5,w34,w44,w41],[w0,w5,w6,w60,w44,w41],[w95,w0,w5,w6,w44,w41],[w96,w5,w6,w44,w41],[w97,w0,w5,w6,w44,w41],[w0,w5,w6,w98,w44,w41],[w88,w0,w5,w44,w41,w49],[w55,w5,w6,w44,w41],[w99,w0,w5,w6,w44,w41],[w0,w5,w100,w6,w44,w41],[w101,w2,w47,w6,w44],[w0,w2,w47,w44,w49],[w52,w0,w5,w44,w49,w42],[w52,w101,w5,w47,w6,w44],[w52,w101,w47,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 65 [3106218961059694385,10055287479742839568,11915017643656133248,1346595337085725486,11725861286422099633,131620360954]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w52,w0,w47,w6,w44,w102],[w52,w46,w0,w47,w6,w44],[w52,w0,w47,w44,w49],[w0,w2,w5,w6,w44,w37],[w50,w0,w2,w39,w6,w44],[w103,w50,w0,w2,w6,w44],[w50,w0,w2,w5,w44,w49],[w61,w2,w6,w34,w44],[w74,w0,w2,w5,w49],[w62,w5,w64,w6,w44],[w104,w0,w5,w64,w6,w44],[w0,w2,w105,w44,w49],[w0,w106,w2,w5,w44,w107],[w55,w2,w5,w44,w49],[w0,w2,w56,w44,w49],[w108,w0,w2,w5,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 73 [3556907691373472307,1674513724262758961,5851643501124727244,3833763218965943705,13741013085882269126,1742801832989218]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w109,w2,w5,w44,w49],[w0,w2,w110,w5,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 20) (nx := s15_x_4) (decHints s15_P 5 [205465]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_5 : List (List Nat) := (((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ s15_d_5_3)) ++ ((s15_d_5_4 ++ s15_d_5_5) ++ (s15_d_5_6 ++ (s15_d_5_7 ++ s15_d_5_8))))
set_option maxRecDepth 16384 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 s15_l_5_1) (LevelN_append s15_l_5_2 s15_l_5_3)) (LevelN_append (LevelN_append s15_l_5_4 s15_l_5_5) (LevelN_append s15_l_5_6 (LevelN_append s15_l_5_7 s15_l_5_8))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 130 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w0,w2,w5,w111,w44],[w0,w12,w5,w6,w44,w41],[w27,w0,w2,w5,w6,w44],[w65,w0,w2,w5,w6,w44],[w0,w2,w12,w5,w6,w44,w67],[w0,w2,w12,w5,w44,w49],[w0,w2,w5,w63,w6,w44],[w0,w2,w63,w6,w44],[w0,w14,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 223 [2306371922090263009,77089294530777120,1765758191305491169,2382986385875304448,2328871464819888129,1307534082929571666,2468910689670991905,12691193230822686244,1302144075272892972,153124745854853137,16355696300582408907,6507166849274094002,3320564513686768203,14402826214167162802,1233336599494413842,1230395369735459298,4806163216339427]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w0,w2,w5,w6,w44,w94],[w10,w21,w2,w5,w6,w44],[w10,w112,w2,w5,w6,w44],[w10,w0,w5,w6,w44,w41],[w10,w0,w2,w5,w6,w44,w67],[w10,w0,w2,w5,w44,w49],[w0,w2,w15,w5,w6,w44],[w0,w2,w5,w6,w71,w44],[w0,w2,w5,w71,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 239 [16213290848989749281,4688530144456937474,16355696296518029633,121790712611107329,2314322580896481824,600340596583280,3320051307066232850,5841459254191460368,15803660099807024403,1301981613101495057,31525270676578336,4760621479170084880,2765845976189895782,162765255468937569,144680345680085506,16189427031441801730,2114069299]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w21,w2,w5,w6,w72,w44],[w21,w0,w2,w24,w6,w44],[w21,w0,w2,w5,w6,w33,w44],[w21,w0,w2,w6,w34,w44],[w0,w5,w3,w6,w44,w41],[w0,w2,w5,w3,w44,w49],[w0,w2,w28,w5,w6,w44],[w0,w2,w5,w6,w113,w44],[w11,w0,w2,w24,w6,w44],[w11,w0,w2,w6,w34,w44],[w112,w2,w5,w6,w72,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 277 [2669315173738742818,2307301115216003595,11665214949712470530,13093058840053819915,3869160597774278197,2461132749319320611,5502091576220967484,9236935613152965171,38146258310299904,757705750880944,72059940743807490,7210862239148232705,1590443724702539846,2162290918231793671,2495892572427952435,4779483719077110581,14218394340991189540,12682272144187963323,3004476142607671364,146064689920]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w0,w5,w6,w72,w44,w41],[w0,w2,w5,w72,w34,w44],[w73,w0,w2,w5,w6,w44],[w0,w2,w5,w72,w44,w49],[w40,w0,w2,w5,w6,w44],[w0,w2,w69,w5,w6,w44],[w0,w69,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 243 [4277434483869749376,9358545361222550403,4346555864166895040,2044935819711628322,226722888812797020,1320755505649865250,5789675306390528343,6103822304033853986,3103563022430650882,153163503626270208,4909561448587338381,163294335301259780,12829385484901818946,2940886095061113856,31807772126817794,7214258493664498147,16401563062947091014,135953642269374353,126]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w114,w0,w5,w6,w44],[w0,w2,w5,w6,w115,w44],[w0,w2,w5,w115,w44],[w112,w0,w2,w5,w6,w33,w44],[w0,w2,w116,w5,w6,w44],[w0,w2,w5,w6,w117,w44],[w118,w0,w2,w5,w6,w33,w44],[w0,w119,w5,w6,w44],[w120,w0,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 198 [2162256815097712097,4819433311944180193,2536090164563173954,144753042797896163,2175803777620247042,4774906450266855017,563710264631666,2397714031811887361,1324625793571094546,4755842121206859542,16419596617647416354,2440984121122496033,1288611206987391490,1225280227896320542,1]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w0,w2,w121,w6,w44],[w122,w0,w2,w6,w44],[w0,w2,w5,w123,w44],[w17,w2,w5,w24,w6,w44],[w17,w2,w5,w6,w44],[w30,w2,w5,w24,w6,w44],[w30,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 146 [135739116584058338,16149382573949198878,154213300983177249,16302469771808481250,2669414276348911105,11914791056594793653,1144122459554848346,6043959689454376624,1957664008015699998,6688604868653751083,3030730950009627986,1954036339751715070,2169360775556284119,573247266]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w0,w5,w24,w6,w44,w41],[w52,w0,w5,w24,w6,w44],[w0,w2,w39,w24,w6,w44],[w103,w0,w2,w24,w6,w44],[w0,w2,w5,w6,w80,w44],[w78,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w102],[w46,w0,w2,w5,w24,w6,w44],[w46,w0,w2,w5,w6,w44],[w0,w2,w5,w24,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 277 [3537435496361783459,18246105405563803438,1383415644769419312,804739915987956499,3544388989906784523,4345742954249440682,2094073648543436574,2176823991521710387,432738481579832149,67854668177498626,4621257082295903765,12713185665505903633,1609807163814777173,3699393892523724963,4457103690936050788,1383468408959743319,3698693619865215216,4048513131504431930,1376710955987438131,17533358002775593699,4721119362]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w77,w0,w2,w5,w24,w44],[w0,w2,w5,w24,w6,w44],[w0,w2,w5,w6,w44,w124],[w83,w0,w5,w6,w44,w41],[w83,w0,w2,w5,w44,w49],[w0,w2,w5,w6,w125,w44],[w0,w2,w5,w125,w44],[w0,w5,w6,w33,w44,w41],[w0,w2,w39,w5,w6,w33,w44],[w126,w0,w2,w5,w6,w33,w44],[w0,w2,w5,w33,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 288 [2359052994261107169,1230381210013404960,2675173709362442291,4689429260428980497,16226804946439439152,1446552888889380914,1158320188573621780,1158021121997247219,3679749953088066321,2166796575749517585,3693304720104035348,3563949307385164081,3539325414666357534,3535856854035947825,1240485996597939102,1230521836639482097,1468579267372335424,2378482477149778182,1230434196232664130,19141492703498518]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w0,w2,w5,w6,w44,w42],[w0,w2,w5,w84,w6,w44],[w0,w2,w5,w6,w44,w36],[w38,w0,w5,w6,w44,w41],[w38,w0,w2,w5,w34,w44],[w38,w0,w2,w39,w5,w6,w44],[w126,w38,w0,w2,w5,w6,w44],[w38,w0,w2,w5,w44,w49],[w52,w0,w5,w6,w44],[w0,w2,w5,w127,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 243 [1419162911462416406,363403303617520481,11741237451267637765,17651018786778837729,12826815096738066768,4628315105630806304,139984680800497425,2167380216895312143,88683391405199384,8367337504922214289,3535661132688789780,18315964936619148019,1581312084166328608,17436888900919045889,3553696352615928579,1252299836870369041,1000155730053032960,1233425414328803630,9084288343136554512,353222705303056]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w54,w2,w5,w6,w44,w41],[w54,w2,w5,w6,w44],[w58,w2,w5,w6,w44,w41],[w58,w2,w5,w6,w44],[w52,w0,w5,w6,w44,w41],[w52,w0,w5,w6,w41],[w0,w2,w5,w6,w34,w44,w41],[w53,w0,w2,w5,w6,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 193 [1438540744497460448,12682191459416740343,5906323233210067830,11199215832451244144,699945488897571255,8192047769616152702,831768142739413771,3743123627402330123,18314090975223031327,968307050066418434,2450435042244037515,3527181629172885279,3461873374389678865,31491164088689411,12694294882040349360,12817668897081528498,7229147214714452772,4558191547944231519,897708914]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w53,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w41,w49],[w0,w2,w5,w44,w41,w49],[w77,w0,w2,w5,w44,w41],[w88,w0,w2,w5,w6,w44,w41],[w88,w0,w2,w5,w6,w44],[w54,w5,w6,w44,w41],[w0,w5,w6,w44,w41,w128],[w58,w0,w5,w6,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 229 [7368822681911755296,2318849262000017668,7212817929575657721,17527763617502532708,14483577226526843761,1447416765376708855,157064136805662830,3463318772907139570,6580308880139558448,1225370533912515511,4259864361883100468,13339498328598077793,729419822191887350,224898935745232702,1153870624479250432,9441797355371956248,6897457771705439,598424631074364929,11054]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w58,w5,w6,w44,w41],[w0,w5,w6,w34,w44,w41],[w0,w5,w6,w44,w41,w102],[w53,w0,w5,w6,w44,w41],[w0,w5,w6,w44,w41,w49],[w0,w5,w44,w41,w49],[w77,w0,w5,w44,w41],[w0,w5,w6,w44,w41,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 227 [2199462078887978488,584205678353609712,2236388077070195483,13420594401935671803,2269955204637733088,12966763900557296633,8601597321281778147,9259524493013017079,17397743406450705911,3965560432683611091,2248141945163453937,2246793867087025146,1159082197292887560,2166247087057470384,16383545824623268793,10668883016018870277,12696513434276150017,59106310126547203,8591579534709686275,356756287159042160,351689476058200956]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w88,w0,w5,w6,w44,w41],[w0,w2,w5,w47,w6,w44],[w0,w2,w47,w6,w44],[w0,w2,w129,w6,w44],[w0,w2,w5,w6,w44,w41],[w52,w0,w2,w5,w44,w49],[w52,w0,w5,w47,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 215 [267751006068213888,4306560818863006011,11723733200463445567,16227364538566182147,3676082170525258547,804915879767892272,1098336447744324065,1319292174085606931,16226770599552344910,1373912557415489846,1374286189216989214,1446799102134218259,3679762997138428446,3544614450457830401,1371661779785007121,6846494749041439550,16374543646263880459,81657863697]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w52,w0,w47,w6,w44],[w52,w0,w129,w6,w44],[w0,w5,w6,w44,w41],[w52,w0,w5,w6,w34,w44],[w52,w0,w5,w6,w44,w49],[w52,w0,w5,w44,w49],[w52,w77,w0,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 160 [3154202202199897057,3594218449876857530,3954535342195143503,1373912560904844257,80503016688575249,16365519414748438544,11390642749779804177,3536082356187986739,5625052014830629137,3464166680752565776,3531104755378217262,10516451590413686095,8973244051754976,11406305]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w0,w2,w5,w6,w130,w44],[w0,w2,w5,w130,w44],[w50,w0,w2,w5,w6,w34,w44],[w50,w0,w2,w5,w6,w44],[w0,w2,w39,w6,w34,w44],[w103,w0,w2,w6,w34,w44],[w0,w2,w5,w34,w44,w49],[w0,w2,w5,w6,w44,w107],[w74,w0,w2,w5,w6,w34,w44],[w74,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 255 [90425902686539777,4684026191755162385,1590636095246172436,4702848856163942425,4904807168351802417,6559446610149054273,9092536840712078529,8897759446209357041,3761461096007635769,3684779818606146627,6168052648591508276,2459000938294030383,7125613876092268897,230528213979456259,3905449917383332676,4847612859149391379,105570854538458371,3910025269447246988,7341978967878391731,3371251]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_15 : List (List Nat) := [[w0,w2,w131,w5,w6,w44],[w0,w2,w5,w64,w6,w44],[w0,w5,w64,w6,w44],[w132,w0,w5,w6,w44],[w0,w2,w5,w6,w133,w44],[w0,w2,w5,w133,w44],[w0,w2,w134,w5,w6,w44],[w0,w2,w5,w6,w135,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 189 [3536191112041472113,3688504187378995521,8719002080599232001,317012503322202655,16167418950458138641,16234914935243929489,16221404974217761037,2315659522310479361,4846685740582671977,677389202102699232,2314854624735126334,3680679220817945507,1624708888918306353,3694045984467072790,4]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_16 : List (List Nat) := [[w136,w2,w5,w6,w44],[w61,w2,w5,w6,w44],[w0,w2,w137,w5,w6,w44],[w0,w137,w5,w6,w44],[w0,w138,w5,w6,w44],[w0,w2,w5,w6,w139,w44],[w0,w2,w5,w139,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 144 [135739116584058338,15056446012084199966,3616165367339389747,6165958954526367795,76638589297958409,80512106463691262,135422457224757731,1157739585515151646,10475819586495373329,16160127138832442112,16149402353486339646,16451]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_17 : List (List Nat) := [[w140,w0,w2,w5,w6,w44],[w141,w0,w2,w5,w6,w44],[w0,w2,w5,w44,w49,w142],[w143,w0,w2,w5,w44,w49],[w0,w106,w2,w5,w44,w49],[w0,w2,w5,w44,w49,w42],[w89,w0,w2,w5,w44,w49],[w140,w0,w2,w5,w44,w49],[w0,w2,w5,w44,w49,w107],[w141,w0,w2,w5,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 292 [1225423547549483552,10383358101552186388,14696181686899234,3690017481507996720,6918059001374588470,154567374898536747,17663700664697620690,153124604644369141,2387635374982693410,1268062654645476880,2332912303017881878,10814865775262103072,17662572459667568182,17730969708950393236,7350472800657858880,1844552874739120467,3683980072100894230,7161536655036344399,3120758160576439139,3477908529869688841,3690193249872599379,9]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_18 : List (List Nat) := [[w0,w2,w5,w44,w49],[w0,w2,w144,w5,w6,w44],[w0,w144,w5,w6,w44],[w0,w145,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 130) (nx := s15_x_5) (decHints s15_P 119 [2314885530818449441,16181821589015310641,1297600742487760433,1449648976110490384,72081646127486017,3594153983625782046,16149362910279360531,16162874246331112977,17891601]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_6 : List (List Nat) := ((((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ s15_d_6_3)) ++ ((s15_d_6_4 ++ s15_d_6_5) ++ (s15_d_6_6 ++ (s15_d_6_7 ++ s15_d_6_8)))) ++ (((s15_d_6_9 ++ s15_d_6_10) ++ (s15_d_6_11 ++ (s15_d_6_12 ++ s15_d_6_13))) ++ ((s15_d_6_14 ++ s15_d_6_15) ++ (s15_d_6_16 ++ (s15_d_6_17 ++ s15_d_6_18)))))
set_option maxRecDepth 16384 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 s15_l_6_3)) (LevelN_append (LevelN_append s15_l_6_4 s15_l_6_5) (LevelN_append s15_l_6_6 (LevelN_append s15_l_6_7 s15_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_9 s15_l_6_10) (LevelN_append s15_l_6_11 (LevelN_append s15_l_6_12 s15_l_6_13))) (LevelN_append (LevelN_append s15_l_6_14 s15_l_6_15) (LevelN_append s15_l_6_16 (LevelN_append s15_l_6_17 s15_l_6_18)))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 161 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w9,w0,w2,w5,w6,w44],[w0,w2,w12,w5,w6,w44],[w20,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 187 [1243328922477531153,76843842310904753,135401696401744161,1288115326169391136,1288643098781540609,8278022320768819490,1306556411223781803,1306837885399408164,2458879704628396322,1369095042637111569,1306349419821533956,8151550587777851410,1573076783685886321,16781792]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w10,w0,w2,w5,w6,w44],[w21,w0,w2,w5,w6,w44],[w0,w2,w5,w3,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 174 [3184574066259268113,1157729467381244225,16943070792876429870,5421213418755330530,846696384002572560,2309438137427697920,14123991404774464,3683944633167430114,2585102161010701276,2306406113251374803,2459285540517585726,804874444645468961,4819487132700516384,2461515293473776130]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w11,w0,w2,w5,w6,w44],[w19,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w72,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 187 [296710909484601824,2306408630705980975,3863335452796658462,5420879451554927179,12831285303520148994,2468784318883897888,9089247151854330418,2170768212405379875,13984276223440847664,16338253386386513446,2383604917962741009,4614813925820277010,5809910572627807700,2316051894216441931,36376354]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w146,w0,w2,w5,w6,w44],[w112,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 196 [2459001749720077380,2387473097549824544,163328347422720530,72077266549805538,2162928506120445504,886947309642903553,3386970820340351744,12826814835341664263,9605521789288974,4468146772348121632,3323658724591018802,16299284285563633184,135673215678823937,2602552965116068382,539108386]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w118,w0,w2,w5,w6,w44],[w148,w0,w2,w5,w6,w44],[w0,w149,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 166 [12682154146433864160,2603096317154754564,135725922947964962,13695203523270024736,9535116420571168,16321872647394566146,3594700379568811793,4908408125316672047,16293513291284619298,2459002908820258305,3594187185785479441,3535680717691478302,16379050326999761169,17903889]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w0,w2,w5,w24,w6,w44],[w83,w0,w2,w5,w6,w44],[w4,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 198 [17314996780919887729,18171778963130572788,1373937294848119041,4408761318268546609,2374297580739973601,18181088999943095617,4544729406774837039,1437458625783206192,76897580088484161,804791801745191393,16379051019211062803,3617006438034043153,17455727038753403696,8143320679407760179,16363214280632427287,3680341263264198929,898520376873777]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w0,w2,w5,w6,w33,w44],[w38,w0,w2,w5,w6,w44],[w0,w150,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 193 [4918128990033605089,3318920993128390929,1594011683471114721,941588687065572369,4918792003091001845,1230064408929026321,1454963404410274880,801095449227235604,4747111431288013394,17600368043303911748,17601549440642204736,16158370182833915041,1230959415702593041,2167989613209260307,1288132918355431748,69889]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w0,w2,w5,w6,w44,w41],[w0,w5,w6,w44,w41],[w52,w0,w2,w5,w6,w44],[w52,w0,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 230 [1369288539770631937,176870970703745035,1222500137832489136,8941368279628464625,16168192107318678449,18190936315501428498,2026534008467767091,4585777198492880159,265937790914531611,4062213811799342894,17552202317766016319,12688033988790710499,17671932464466732531,17434807452156629344,4819205394706340703,12686922772322144017,2102918319477494530,1157813184856199953,801100113538920478,16241373463683854593,1369287813485252849,3675272849144156171,128580330860304]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w151,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w34,w44],[w35,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 210 [13287537357365248,6910193103559197440,2162009425303310351,17472421181263873,4504828008140817,15294977854034496289,12840361093408441421,6995287528872956196,4572263058949214700,5706874580764798749,5426631067380429625,231638990534869828,1383853242025370115,6710648093794311745,1311165297456259889,3766191345910039315,75055698424900]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w0,w2,w39,w5,w6,w44],[w0,w2,w5,w6,w44,w67],[w126,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 182 [6264536631584236768,2248141149821757168,242641952340259633,19173324290977796,14672167948304839472,229407616465372096,6139235199906489150,3548769517794689839,4828390130998849598,158241725872292595,4827860120076497200,12703250692634294003,2163047557264060420,16359541423197438435,2175241932245164801,0]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w103,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w49],[w0,w2,w5,w44,w49],[w77,w0,w2,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 205 [967992453706490336,572271679303512065,2162430511879029504,10606857776244187204,16155320400144632149,4918495946395148338,9570287188444397,11670006360098033954,1225593859857314116,5426631132698448070,10607155125421278275,18087656788477232255,396085882803651776,18167243072325236351,17906162518019297028,9168061311434260375,144398936952798796,18239317976372347394,219050995988]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w152,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 161) (nx := s15_x_6) (decHints s15_P 70 [9212095450163831296,844491486400526,2310383185880367171,2180607612641469472,307403668037046273,1092]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_7 : List (List Nat) := (((s15_d_7_0 ++ (s15_d_7_1 ++ s15_d_7_2)) ++ (s15_d_7_3 ++ (s15_d_7_4 ++ s15_d_7_5))) ++ ((s15_d_7_6 ++ (s15_d_7_7 ++ s15_d_7_8)) ++ (s15_d_7_9 ++ (s15_d_7_10 ++ s15_d_7_11))))
set_option maxRecDepth 16384 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 (LevelN_append s15_l_7_1 s15_l_7_2)) (LevelN_append s15_l_7_3 (LevelN_append s15_l_7_4 s15_l_7_5))) (LevelN_append (LevelN_append s15_l_7_6 (LevelN_append s15_l_7_7 s15_l_7_8)) (LevelN_append s15_l_7_9 (LevelN_append s15_l_7_10 s15_l_7_11))))
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 36 = s15_d_7.length := rfl
def s15_d_8 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 36) (nx := s15_x_7) (decHints s15_P 44 [4439700182734318523,5493455774481175236,15568747952943684796,12510232509957601238,12753864982678789076,16630004]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T : Nat := 18427884962502737852
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,4,5,7,8,9,14],[0,1,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,128,256,512,16384]
def s16_QM : List Nat := [1,2,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 8 3 8 2396745 16777215 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2016]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 3829244012798424356
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,5,[0,2,1],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,5,[0,2,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,5,8,12,13],[0,3,4,6,9,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,32,256,4096,8192]
def s17_QM : List Nat := [1,8,16,64,512,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 5 6 64 17043521 1073741823 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [45024]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 18408181413480693622
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,4,5,6,8,11,15],[0,3,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,16,32,64,256,2048,32768]
def s18_QM : List Nat := [1,8,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 7 8 3 8 2396745 16777215 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 6327654028793632720
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,7,8,9,10,14],[0,3,5,11,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,128,256,512,1024,16384]
def s19_QM : List Nat := [1,8,32,2048,8192,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 6 6 64 1090785345 68719476735 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [36832]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 18167798115411754016
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[5,10,12],[1,3,4,7,8])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [32,1024,4096]
def s20_QM : List Nat := [2,8,16,128,256]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 31 3 5 32 1057 32767 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 6148912410608882498
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,6,8,12,14,16,20,26],[0,3,4,5,10,15,17])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,64,256,4096,16384,65536,1048576,67108864]
def s21_QM : List Nat := [1,8,16,32,1024,32768,131072]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 8 7 128 567382630219905 72057594037927935 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [135136]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 9186357512620507004
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s22_QM : List Nat := [1,2,128,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 10 4 16 73300775185 1099511627775 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 6292187640553953106
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,16,64,256,512,1024]
def s23_QM : List Nat := [1,4,8,32,2048,8192]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 6 6 64 1090785345 68719476735 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 6881323691888566128
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,5,[2,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,5,6,8,9,10,12,16,18,19,21,22],[0,2,3,7,13,23,29])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,256,512,1024,4096,65536,262144,524288,2097152,4194304]
def s24_QM : List Nat := [1,4,8,128,8192,8388608,536870912]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2528]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 13599952493558414524
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,128]
def s25_QM : List Nat := [1,2,64]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 7 5 3 8 4681 32767 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,2,3,1]]
def s25_d_1 : List (List Nat) := [[w153,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_1 : LevelN true s25_T 1 s25_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 0) rfl rfl (by decide +kernel)
def s25_x_1 := toC16 s25_d_1
theorem s25_n_1 : 1 = s25_d_1.length := rfl
def s25_d_2 : List (List Nat) := [[w9,w2,w5],[w10,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 1) (nx := s25_x_1) (decHints s25_P 1 [0]) s25_cfg s25_l_1 s25_n_1 rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 2 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 2) (nx := s25_x_2) (decHints s25_P 4 [12321]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 17565432473880687556
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,7,8,13,14],[0,3,5,10])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,128,256,8192,16384]
def s26_QM : List Nat := [1,8,32,1024]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 15 5 4 16 69905 1048575 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 6859928312298560628
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (2459565876494606882,3,[3,2,4],false) := mkSlice (w := 1) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (17361376567555522560,3,[3,0,1],true) := mkSlice (w := 20) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (14757395258967641292,4,[3,2,4,0],true) := mkSlice (w := 2) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,4,3,2],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (281470681808895,6,[0,3,1,2],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (187647121205930,5,[1,3,2],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(4222189076152335,4,[0,1,4],false),(23925738098196565,4,[1,4,2],false),(18374966859414961920,4,[0,2,1,4],false),(12297829382473034410,6,[1,2,3,4],false),(2459565876494606882,3,[3,2,4],false),(17361641481138401520,4,[4,3,1,0],true),(361700864190383365,4,[3,1,4],false),(17361376567555522560,3,[3,0,1],true),(1085102592571150095,5,[0,1,3,4],false),(14757395258967641292,4,[3,2,4,0],true),(3674993371882992384,3,[0,2,4],false),(280375465148160,3,[0,2,1],false),(6148914691236517205,5,[1,4,3,2],false),(281470681808895,6,[0,3,1,2],false),(187647121205930,5,[1,3,2],false),(1095216660735,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(3,[(1,0,1),(2,4,2)]),(4,[]),(5,[]),(6,[(3,0,1)]),(1,[]),(7,[]),(8,[(3,0,1)]),(0,[(3,0,1)]),(9,[]),(8,[]),(10,[]),(11,[]),(1,[(3,0,2)]),(12,[(3,0,3)]),(13,[]),(14,[]),(12,[]),(3,[]),(3,[(0,1,2),(1,4,0)]),(12,[(1,1,3)]),(13,[(2,1,3),(3,4,0)]),(14,[(1,0,2)]),(14,[(1,0,1)]),(14,[(2,0,1)]),(3,[(2,0,2)]),(13,[(2,2,3)]),(6,[]),(3,[(1,0,1),(0,4,2)]),(15,[]),(14,[(3,0,2)]),(13,[(0,1,2)]),(14,[(2,0,1),(3,3,2)]),(3,[(1,0,3),(2,4,1)]),(13,[(0,1,3),(1,4,2)]),(13,[(0,1,3),(3,4,2)]),(13,[(0,1,3)]),(3,[(0,1,2),(1,1,3)]),(13,[(2,1,3)]),(3,[(3,1,2),(1,1,3)]),(13,[(0,2,3)]),(3,[(1,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,4,5,6,10,11,12,16,17,20,21,24,25,26,27,28,30],[0,1,3,7,8,9,13,15,18,19,22,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,16,32,64,1024,2048,4096,65536,131072,1048576,2097152,16777216,33554432,67108864,134217728,268435456,1073741824]
def s27_QM : List Nat := [1,2,8,128,256,512,8192,32768,262144,524288,4194304,8388608,536870912,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 44 44 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[7,12,2,0,17,20,19,18,4,8,5,14,11,13,1,24],[6,29,27,32,44,47,52,65,45,48,50,51,54,71,72,99],[49,53,55,25,60,61,63,66,67,68,33,10,46,57,58,59],[62,73,78,82,85,87,95,38,115,3,26,28,56,64,69,70],[79,80,83,84,90,92,94,96,98,101,105,111,116,40,117,118],[119,124,22,23,31,75,76,77,81,86,91,93,100,103,104,107],[108,110,113,143,9,74,88,89,97,102,106,109,36,112,37,114],[39,120,121,122,125,126,128,134,135,142,151,156,15,16,21,30],[34,35,41,42,123,127,129,130,131,132,133,136,137,138,139,140],[141,43,144,145,146,147,148,149,150,152,153,154,155,157,158,159],[160,161,162,163,164,165]]
def s27_d_3 : List (List Nat) := [[w38,w0,w154,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w38,w30,w155,w24,w44],[w78,w30,w2,w155,w44],[w38,w0,w156,w24,w44],[w38,w0,w155,w44,w102],[w46,w38,w0,w155,w44],[w38,w0,w84,w157,w44],[w38,w0,w155,w47,w44],[w38,w0,w154,w5,w44],[w52,w38,w0,w155,w67],[w52,w0,w5,w6,w158],[w0,w2,w154,w6,w67],[w159,w160,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 5 [820622259]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 12 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w161,w0,w2,w5,w44],[w0,w162,w2,w5,w6,w163],[w164,w0,w2,w5,w6,w163],[w78,w21,w0,w2,w24,w44],[w0,w2,w165,w6,w44],[w166,w0,w2,w6,w44],[w38,w17,w5,w24,w6,w44],[w78,w17,w2,w5,w6,w44],[w78,w17,w2,w5,w44],[w38,w30,w5,w24,w6,w44],[w30,w2,w155,w24,w6,w44],[w30,w2,w5,w167,w44],[w78,w30,w2,w5,w6,w44],[w78,w30,w2,w5,w44],[w46,w0,w5,w6,w33,w44],[w38,w0,w2,w155,w24,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 35 [4252442284579876130,9284655719851997755,13262415708013910939,1054530477]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w38,w0,w84,w24,w6,w44],[w38,w0,w155,w24,w44],[w38,w78,w0,w5,w24,w44],[w38,w0,w5,w6,w44,w102],[w46,w38,w0,w5,w6,w44],[w168,w0,w24,w6,w44],[w78,w0,w2,w155,w24,w44],[w78,w0,w2,w155,w44],[w0,w2,w155,w6,w44,w102],[w46,w0,w2,w155,w6,w44],[w160,w2,w24,w6,w44],[w0,w2,w84,w6,w44],[w78,w0,w2,w5,w44],[w78,w0,w2,w84,w44],[w97,w0,w2,w5,w44],[w0,w5,w6,w33,w44,w124]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 57 [12948888942625897265,12322750092698397497,15797275864522104496,16394156743144124971,2497863791006161570]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w38,w0,w5,w6,w44,w124],[w169,w0,w2,w5,w44],[w170,w32,w2,w5,w6,w44],[w38,w32,w2,w5,w44],[w170,w171,w2,w5,w6,w44],[w53,w0,w5,w6,w33,w44],[w0,w5,w47,w6,w33,w44],[w52,w0,w5,w6,w33,w67],[w0,w2,w5,w6,w172,w44],[w38,w0,w2,w155,w84,w44],[w38,w173,w2,w84,w6,w44],[w0,w2,w155,w84,w44],[w173,w2,w84,w6,w44],[w174,w2,w84,w6,w44],[w0,w2,w175,w6,w44,w41],[w0,w2,w56,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 36 [17535891808076898818,13295525651810040596,12266549374303400163,138]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w38,w0,w155,w5,w44,w41],[w38,w53,w0,w5,w6,w44],[w38,w0,w5,w47,w6,w44],[w52,w38,w0,w155,w5,w44],[w52,w38,w0,w5,w6,w67],[w38,w0,w2,w156,w5,w44],[w38,w0,w5,w157,w44],[w38,w0,w2,w155,w44,w67],[w0,w2,w5,w6,w158,w44],[w168,w0,w5,w6,w44,w41],[w176,w0,w2,w5,w6,w44],[w88,w0,w2,w155,w5,w44],[w0,w2,w5,w6,w177,w44],[w0,w2,w178,w6,w44,w41],[w0,w2,w100,w6,w44],[w0,w2,w155,w47,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 37 [4302850518163717035,12374514088000888064,3074429924791101120,40888]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w0,w2,w5,w6,w179,w67],[w0,w2,w154,w5,w6,w44],[w52,w0,w5,w157,w6,w44],[w52,w0,w2,w155,w6,w67],[w180,w5,w157,w6,w44],[w181,w0,w5,w157,w6,w44],[w168,w0,w5,w6,w44,w182],[w159,w0,w2,w155,w6,w44],[w160,w2,w6,w44,w67],[w90,w159,w0,w2,w6,w44],[w159,w0,w2,w5,w6,w49],[w0,w106,w2,w5,w6,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 33 [13479768207456035223,8212614843108356943,1712276274984687647]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := ((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ (s27_d_5_3 ++ s27_d_5_4)))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 (LevelN_append s27_l_5_3 s27_l_5_4)))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 76 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w0,w2,w5,w6,w183],[w0,w2,w15,w5,w6,w44],[w153,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w163],[w21,w0,w2,w24,w6,w44],[w0,w2,w28,w5,w6,w44],[w0,w8,w2,w5,w6,w44],[w11,w0,w2,w24,w6,w44],[w0,w2,w184,w5,w6,w44],[w185,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 270 [6595950358104072935,7052670628341379552,1253719603899931494,698650716454065408,5841596866509556116,78837614534205957,2132976820463722096,9331804850848952800,3840256820417073457,7256630178419391379,2450333245215434086,1614653052091144512,12126104733544371544,3865593177846583688,7613913766885151667,3703695376195660646,2688670081065093120,4041530231483876648,7370303870721930219,150798387]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w38,w186,w0,w2,w5,w44],[w0,w2,w187,w5,w6,w44],[w0,w188,w2,w5,w6,w44],[w146,w38,w0,w2,w5,w44],[w83,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w189],[w0,w149,w2,w24,w6,w44],[w0,w149,w2,w5,w6,w44,w41],[w17,w2,w5,w24,w6,w44],[w17,w2,w5,w6,w44],[w30,w2,w5,w24,w6,w44],[w83,w0,w2,w24,w6,w44],[w0,w5,w24,w6,w33,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 292 [586161983918854664,7379426385061195824,5765075994478257509,7378415047258690859,9889998246805381224,2461260843196764708,6591870666333639971,2450381605187924152,7307234642289264960,230831544493967493,13957079114336768514,12948886932815942421,1991077750041712036,12739170461774752507,13449349444552730891,11137929762604523009,13441704079805521418,8938987874924895137,16251373016264544170,4267908499818296145,223793579660877339,122508801059328027]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w38,w0,w2,w5,w24,w6,w44],[w38,w0,w5,w24,w6,w44],[w0,w2,w155,w24,w6,w44],[w90,w0,w2,w24,w6,w44],[w0,w2,w5,w167,w24,w44],[w0,w2,w5,w167,w44],[w0,w2,w5,w6,w80,w44],[w78,w0,w2,w5,w24,w6,w44],[w78,w0,w2,w5,w24,w44],[w78,w0,w2,w5,w6,w44],[w78,w0,w2,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 283 [11246056518287295258,3949572980441559315,418838285812728667,1734198372234039228,3542954957973164491,3688728254506345233,3216453605280248755,4153060147139853073,11761091349344985147,16188656373085742563,16148669741007904317,3829508162661129777,1387304689319686690,4236863720278507546,6605285540015332658,3720865192345250746,2388690251408259747,4758970137026769440,2531827984258773539,2531782045232931619,12875987095734396634,3510996485841007025,3160205689926570]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w0,w2,w5,w6,w44,w102],[w46,w0,w2,w5,w6,w44],[w0,w2,w5,w24,w6,w44],[w0,w2,w5,w6,w190,w44],[w191,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w124],[w192,w0,w2,w5,w6,w44],[w83,w4,w0,w2,w6,w44],[w83,w0,w5,w6,w33,w44],[w38,w83,w0,w5,w6,w44],[w0,w2,w5,w6,w44,w193],[w0,w2,w5,w6,w193],[w52,w4,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 293 [1970982717085162059,5447854632560303036,7302210363274043552,5452172636566339860,1921120530801423321,1231753577779078715,4628620834010923315,225217442964923546,3631399112366236450,7530638841982626866,11823101907564623205,6235269006637025866,9812103348062029925,3652727243481318849,590271592133505792,252263392629293313,10059171921901357855,1275825032899810902,1234021611994361363,16363461878356843355,11002825083046172081,10714594706801430969,4]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w38,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w194],[w0,w2,w5,w6,w194],[w0,w87,w2,w5,w33,w44],[w0,w87,w2,w5,w6,w44,w41],[w32,w2,w5,w6,w33,w44],[w32,w2,w5,w6,w44],[w171,w2,w5,w6,w33,w44],[w38,w0,w2,w5,w33,w44],[w0,w5,w6,w33,w44,w41],[w52,w0,w5,w6,w33,w44],[w170,w0,w2,w5,w6,w33,w44],[w170,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 255 [2383005374316963154,12826853388427856706,10952849221635670192,16154747344148271048,9502628405525364802,2487640789482536073,13011096350278939312,801678255229456896,2356806620801030923,12804493392057623051,12803927602320376242,51147840770146482,2315457324029968898,12858381732533832459,12836682944376603248,10091171635190767745,12689738439803738891,3101643429244518576,1011949868240874381,1116066099270563599,153403958229082550,1022698900242466]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w0,w2,w5,w6,w33,w44,w67],[w0,w2,w5,w6,w44,w42],[w195,w0,w2,w5,w6,w44],[w38,w0,w2,w5,w84,w6,w44],[w38,w0,w2,w84,w6,w44],[w0,w2,w5,w84,w6,w44],[w0,w2,w84,w6,w44],[w38,w0,w2,w175,w6,w44],[w0,w2,w175,w6,w44],[w0,w2,w5,w6,w33,w44],[w0,w2,w5,w6,w44,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 294 [1122699413638149995,1309230630267398696,4612923338924370466,13333911805651689649,11314038179630358048,12835842929677836802,9377510547112528672,7666036425243013298,3612169490843149669,11674187003668409043,12894845769317876674,4287623804876719032,831207916193425419,2525281389026355923,12835870482066735651,795768388954819360,806745895309161251,17344244196148204792,7075776106096277648,12826852085876467042,13276807698615242928,12799582261745116512,9164702240]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w89,w0,w2,w5,w6,w44],[w38,w196,w0,w2,w5,w44],[w38,w0,w2,w5,w6,w44,w41],[w38,w0,w5,w6,w44,w41],[w52,w38,w0,w5,w6,w44],[w38,w0,w2,w155,w5,w44],[w38,w35,w0,w2,w5,w44],[w38,w0,w2,w5,w6,w44,w67],[w0,w2,w5,w6,w44,w197],[w52,w0,w2,w5,w6,w41],[w0,w2,w155,w5,w6,w44,w41],[w35,w0,w2,w5,w6,w44,w41],[w53,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w41,w49],[w0,w2,w5,w91,w6,w44,w41],[w88,w0,w2,w5,w6,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 288 [1234815304476026194,13974811175980937762,9552408794777008128,12973536684498684924,13887428943029460928,4631964311563731707,3317886840694574912,13902818554811560116,232731002247512075,3723409060105486768,4333083790758631951,2459724068731093538,3398574230650008368,388824715524620529,221541915162848144,4936706360466473984,11600726301362913973,2463189638126276681,4906202723473633065,11983960450663582369,17985846456006549275,11067763502273492736,1948722182423351440,598714403978318409,600331]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w88,w0,w2,w5,w6,w44],[w0,w2,w5,w47,w6,w44],[w0,w2,w5,w6,w179,w44],[w52,w0,w2,w155,w5,w6,w44],[w52,w0,w2,w5,w6,w67],[w0,w2,w5,w157,w6,w44],[w0,w5,w157,w6,w44],[w168,w0,w2,w5,w6,w44],[w168,w0,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 246 [2518350165660820818,17488092891161305617,11918048993663984162,3425182099324356741,7101131681215584932,12875864188121326946,12835834338971097376,1454390017672655424,1461259883788469807,1114378782050021785,308780218873135351,16149368520953955870,7129674569464349106,10665116691820843291,16149369366217416777,1951167843783417361,9367598645475653423,9303878867727024865,4579614921566788785,17878728746640416259,135141102485502019]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w0,w2,w5,w6,w44,w198],[w0,w2,w5,w6,w198],[w0,w2,w155,w6,w44,w67],[w0,w2,w5,w6,w44,w107],[w0,w2,w131,w5,w6,w44],[w0,w199,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w200],[w160,w2,w5,w6,w44],[w0,w2,w201,w5,w6,w44],[w0,w202,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 265 [9911536147553935840,16158988993957126427,2277011554645708815,4571700207940607497,17006151658663662581,2464325602720887261,2464070094701090321,2500114697150620210,11042892406025552144,2449976898204558100,6221172657507043648,288532813665319179,1095463647444091428,585355259969286964,7305366581043737374,2450294757637959685,3186314351726598464,230673730947383602,9908516856680089744,18084768128447259]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w90,w0,w2,w6,w44,w67],[w0,w204,w2,w5,w6,w44,w67],[w0,w204,w2,w5,w6,w44],[w159,w0,w2,w5,w6,w44,w67],[w159,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w67,w49],[w205,w0,w2,w5,w6,w44,w67],[w205,w0,w2,w5,w6,w44],[w0,w2,w134,w5,w6,w44],[w0,w206,w2,w5,w6,w44],[w0,w106,w2,w5,w6,w44],[w140,w0,w2,w5,w6,w44],[w141,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 297 [4914343160189154099,3601351515840267314,7541588824017740595,1243030885987026277,11985603259614664868,12759009181579691034,15965745682474502977,17590939093192274719,5261058767247849809,2533732273468014612,2316051023378720341,12907934604449816898,10606506310031991221,7139500909528355145,4621260639788631397,2694666710227686537,5188155842842692114,2762236838889953314,10530542104717928978,2488832008199166569,16363182226670656]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w0,w2,w207,w5,w6,w44],[w0,w208,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 76) (nx := s27_x_5) (decHints s27_P 50 [3533930428085851734,7304843041494410259,4758972345160503301,185270323]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ (s27_d_6_3 ++ s27_d_6_4))) ++ ((s27_d_6_5 ++ (s27_d_6_6 ++ s27_d_6_7)) ++ (s27_d_6_8 ++ (s27_d_6_9 ++ s27_d_6_10))))
set_option maxRecDepth 16384 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 (LevelN_append s27_l_6_3 s27_l_6_4))) (LevelN_append (LevelN_append s27_l_6_5 (LevelN_append s27_l_6_6 s27_l_6_7)) (LevelN_append s27_l_6_8 (LevelN_append s27_l_6_9 s27_l_6_10))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 122 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w9,w0,w2,w5,w6,w44],[w20,w0,w2,w5,w6,w44],[w21,w0,w2,w5,w6,w44],[w11,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 122) (nx := s27_x_6) (decHints s27_P 199 [7356179652821509477,2195987947520943622,16529025805790078276,2162263412245556101,7378785589205030375,6065913774217389665,2193780902251261526,7411630197446701536,5117890204225851862,7342386110741002087,1233618053626160101,7306384998034993632,461149881422470246,16529025657913935462,137111327756831258,517918]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w186,w0,w2,w5,w6,w44],[w146,w0,w2,w5,w6,w44],[w0,w149,w2,w5,w6,w44],[w0,w2,w5,w24,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 122) (nx := s27_x_6) (decHints s27_P 237 [7378803184026150245,7296648639853717091,13970199259029793253,7085947713866557185,7091874330403284934,6209993494689568022,2450013957565339182,1591994989613576237,6565740149702202901,1238773439407424952,16256890818496905473,16383559224330296882,912800348609033905,17675338100485482161,1493388249770177824,15910121488943653276,17423087348225455084,199180522485912368,2283881499838569020,10613384504337010748,1203]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w83,w0,w2,w5,w6,w44],[w4,w0,w2,w5,w6,w44],[w0,w87,w2,w5,w6,w44],[w0,w2,w5,w6,w33,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 122) (nx := s27_x_6) (decHints s27_P 259 [1138180426978318440,10700615218518732854,1909841271817471759,2069986261098244995,9908954431065108893,3114584500966985743,2167936837947052385,3437074534108304144,16252113484605824540,1780532318207940273,13334907305988300078,361978895023681041,216189407982388486,13406276627071232,15577400320205210654,12889335325878451339,17726205529757330177,6705675978228445120,16281283143016319168,1948701861738123011,1369692472064782639,3688221801092032210,2597204933211189771,287543705359]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w38,w0,w2,w5,w6,w44],[w196,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w41],[w52,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 122) (nx := s27_x_6) (decHints s27_P 253 [3391773495219551074,2249779336250872564,17344531149004881680,12716766426392547907,8865251007081249543,13979237946719221680,17888846509546479364,17512035092991576913,361701950766494595,16145404870289190918,2179144360209477697,122355520908686048,4932648748867248926,15112280197521831796,16436803777472950715,5306359199803138545,17602969580267444510,17338594204585313459,6293630266867797956,10957132890810631287,17582824634727968897,9876263698826163297,2252999059278008107,15272912687974007878,1252]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w0,w2,w155,w5,w6,w44],[w0,w2,w5,w6,w34,w44],[w35,w0,w2,w5,w6,w44],[w90,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 122) (nx := s27_x_6) (decHints s27_P 258 [431466300138611424,1225038404189689328,18217170383211139855,18542233026051987,3314935481704510559,12710832567496883985,3901566434198749954,3675535512687020293,1156186002739242706,144416665540362528,2672363162576036914,603219735887291909,293060939092267520,7710199949765554283,794673275322896560,16213241370472790591,6918942243780952577,891431300081125983,16158916381864222768,10529167452372267805,3599487777560863225,7683]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w0,w2,w5,w6,w44,w67],[w126,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w49],[w77,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 122) (nx := s27_x_6) (decHints s27_P 215 [8607917604036955111,2180731725069527573,1128110981749099839,4553489138844632824,235383789889592911,8161708839574668026,1230730717377688951,1441452257907590511,2180273412912758388,16473733009909232353,2450971077136185201,17466915060863726656,4900515039783277296,17947551441241784399,6293629867162461318,46988731456946295,16473732038437896240,5639034629003419185,17472]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := ((s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2)) ++ (s27_d_7_3 ++ (s27_d_7_4 ++ s27_d_7_5)))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2)) (LevelN_append s27_l_7_3 (LevelN_append s27_l_7_4 s27_l_7_5)))
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 24 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 24) (nx := s27_x_7) (decHints s27_P 40 [14261592378927068571,2048217594977539157,14538830422568144764,14755002606817101274,77]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 18379489219460534288
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s28_B s13_B s13_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,3,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[4,12,16,20,24,25],[0,5,6,8,13,17,18])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,4096,65536,1048576,16777216,33554432]
def s28_QM : List Nat := [1,32,64,256,8192,131072,262144]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 6 7 128 34630287489 4398046511103 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 8608478184024274252
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[2,3,8,13,14,16,21,22,25],[0,5,7,9,11,15,19,23])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,256,8192,16384,65536,2097152,4194304,33554432]
def s29_QM : List Nat := [1,32,128,512,2048,32768,524288,8388608]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_7 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [118752]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 18446735170242344934
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (71777214294589695,5,[2,0,1,4],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
def s30_Z : List SliceD := [(71777214294589695,5,[2,0,1,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,2,5,6,7,8,9,10,12,15,16,19,20,27],[0,3,4,11])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,32,64,128,256,512,1024,4096,32768,65536,524288,1048576,134217728]
def s30_QM : List Nat := [1,8,16,2048]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 15 14 4 16 4803839602528529 72057594037927935 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [3552]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 8608475950641279812
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(361700864190383365,4,[1,3,4],false),(6148914691236517205,5,[2,1,3,4],false),(93823560602965,4,[2,1,3],false),(4222189076152335,3,[0,1,4],false),(264913582878960,3,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,6,8,12,13,14,16,21,25,26],[0,3,4,5,10,15,19,27,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,64,256,4096,8192,16384,65536,2097152,33554432,67108864]
def s31_QM : List Nat := [1,8,16,32,1024,32768,524288,134217728,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 5 5 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,4,3,2,5,6,7,9,8,10,11]]
def s31_d_3 : List (List Nat) := [[w0,w2,w6,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w210,w10,w2,w6,w44],[w83,w10,w2,w6,w44],[w90,w10,w2,w6,w44],[w171,w2,w5,w6,w44],[w90,w0,w2,w33,w44],[w0,w2,w5,w6,w36],[w0,w202,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 1) (nx := s31_x_3) (decHints s31_P 3 [1280]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 7 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w10,w2,w5,w6,w44],[w83,w0,w2,w6,w44],[w0,w2,w5,w6,w33,w44],[w38,w0,w2,w5,w6,w44],[w90,w0,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 7) (nx := s31_x_4) (decHints s31_P 45 [3593947288497573905,3027017672633483811,226172853790225152]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 5 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 5) (nx := s31_x_5) (decHints s31_P 32 [4139659208601719521,4827863200783410242,9268]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 8608473785977762124
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (16557098929935,4,[0,3,1],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (187647121205930,5,[2,3,1],false) := mkSlice (w := 1) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (225176545447116,3,[2,0,3],true) := mkSlice (w := 2) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (868082074056920076,3,[4,0,3],true) := mkSlice (w := 2) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(67555025218437360,3,[0,1,4],false),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[3,1,4],false),(16557098929935,4,[0,3,1],false),(4222189076152335,4,[0,1,4],false),(187647121205930,5,[2,3,1],false),(93823560602965,4,[2,1,3],false),(225176545447116,3,[2,0,3],true),(868082074056920076,3,[4,0,3],true),(12297829382473034410,7,[1,2,3,4],false),(71777214294589695,5,[0,2,1,4],false),(264913582878960,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2)]),(2,[(1,0,2)]),(3,[]),(4,[]),(5,[]),(6,[(0,0,1)]),(7,[]),(6,[]),(8,[]),(9,[]),(5,[(0,1,2)]),(5,[(3,1,2)]),(1,[]),(2,[]),(5,[(1,1,2)]),(10,[]),(5,[(3,0,2)]),(9,[(0,0,1),(1,4,2)]),(9,[(0,0,1),(3,4,2)]),(9,[(0,0,1),(1,4,3)]),(9,[(1,0,2),(2,4,1)]),(9,[(1,0,1),(2,4,2)]),(9,[(2,0,1),(1,2,3)]),(11,[]),(9,[(2,0,1),(0,1,2)]),(9,[(3,1,2),(2,0,1)]),(9,[(0,0,2),(1,0,2)]),(10,[(0,0,2)]),(4,[(0,0,1)]),(9,[(3,1,2),(1,0,2)]),(9,[(1,0,2),(0,4,1)]),(9,[(3,0,2),(1,4,3)]),(9,[(0,1,2),(1,4,0)]),(9,[(0,1,2),(3,4,0)]),(9,[(0,1,2),(1,4,3)]),(9,[(3,1,2),(3,4,0)]),(9,[(0,0,1)]),(9,[(2,0,1)]),(9,[(1,0,1)]),(9,[(0,0,2)]),(9,[(2,0,2)]),(9,[(1,0,2)]),(9,[(3,0,2)]),(9,[(0,1,2)]),(9,[(1,1,2)]),(9,[(2,1,2)]),(9,[(3,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,8,12,13,14,16,17,18,20,21,25,26,29],[0,1,4,5,7,9,10,11,15,19,23,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,64,256,4096,8192,16384,65536,131072,262144,1048576,2097152,33554432,67108864,536870912]
def s32_QM : List Nat := [1,2,16,32,128,512,1024,2048,32768,524288,8388608,134217728,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 48 48 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[4,5,16,7,0,3,8,12,10,15,9,17,24,11,58,21],[52,50,14,56,61,64,81,23,49,13,59,69,73,74,86,48],[51,60,66,67,68,70,71,72,41,53,57,62,65,75,76,82],[83,87,122,42,47,63,79,85,98,101,109,144,151,38,45,54],[55,80,84,31,90,96,107,110,111,112,117,118,120,137,143,153],[168,173,77,88,89,93,95,99,100,104,105,106,113,114,115,116],[121,123,124,125,126,131,132,136,138,139,141,142,149,150,152,156],[157,161,163,165,166,43,78,19,20,28,92,94,97,102,103,127],[128,129,35,135,140,145,146,147,148,154,155,160,164,169,170,171],[174,175,176,37,44,6,18,26,91,108,119,130,34,133,134,158],[159,162,167,172,177,178,179,180,39,40,46,1,2,22,25,27],[29,30,32,33,36,181,182,183]]
def s32_d_3 : List (List Nat) := [[w211,w0,w2,w212],[w140,w0,w213,w67],[w214,w0,w67,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 3 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w0,w2,w215,w67,w49],[w216,w0,w2,w67,w49],[w0,w2,w67,w49,w217],[w0,w2,w218,w67,w49],[w0,w2,w33,w203,w67],[w195,w0,w2,w5,w203],[w0,w2,w33,w219,w212],[w211,w0,w2,w6,w219],[w211,w0,w2,w49],[w0,w106,w33,w67,w49],[w0,w2,w67,w42,w107],[w220,w0,w2,w67,w42],[w195,w0,w106,w5,w49],[w0,w106,w5,w36,w49],[w140,w0,w5,w36,w49],[w38,w140,w0,w6,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 3) (nx := s32_x_3) (decHints s32_P 9 [1337370162956276]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w38,w0,w106,w67,w49],[w38,w140,w0,w67,w49],[w0,w2,w221,w6,w67],[w0,w222,w6,w41,w67],[w0,w213,w6,w41,w67],[w0,w2,w6,w209,w67],[w0,w2,w5,w209,w49],[w0,w202,w2,w67,w49],[w141,w0,w2,w67,w42],[w140,w0,w2,w67,w107],[w141,w140,w0,w2,w67],[w0,w222,w2,w67,w49],[w0,w223,w2,w67,w49],[w0,w2,w67,w224,w49],[w0,w2,w67,w225,w49],[w220,w140,w0,w2,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 3) (nx := s32_x_3) (decHints s32_P 6 [3679576145]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_2 : List (List Nat) := [[w0,w213,w2,w67,w49],[w89,w0,w106,w67,w49],[w0,w106,w67,w49,w42],[w89,w140,w0,w67,w49],[w214,w0,w5,w6,w44],[w214,w0,w5,w44,w49],[w140,w0,w223,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_2 : LevelN true s32_T 4 s32_d_4_2 := levelStep_fast (nl := 3) (nx := s32_x_3) (decHints s32_P 5 [241900981]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ (s32_d_4_1 ++ s32_d_4_2))
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 (LevelN_append s32_l_4_1 s32_l_4_2))
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 39 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w0,w2,w24,w6,w189],[w166,w0,w2,w6,w44],[w46,w0,w2,w6,w67],[w0,w2,w24,w67,w49],[w216,w0,w2,w5,w6,w44],[w78,w0,w2,w5,w44,w49],[w0,w2,w5,w215,w6,w44],[w0,w2,w5,w215,w44,w49],[w216,w0,w2,w5,w44,w49],[w0,w2,w5,w190,w44,w49],[w0,w2,w6,w124,w67],[w83,w226,w2,w6,w44],[w83,w0,w2,w6,w198],[w83,w0,w2,w67,w49],[w0,w2,w5,w44,w49,w217],[w0,w2,w5,w218,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 90 [14408366279375455,1459167797073482816,5482028932385784132,4818339415473588,1252093407046927155,6072475637514506246,96745136]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w52,w0,w2,w5,w6,w194],[w0,w2,w6,w194,w67],[w169,w0,w2,w5,w44],[w0,w87,w2,w6,w41,w67],[w0,w87,w2,w67,w49],[w170,w32,w2,w6,w44],[w38,w32,w2,w5,w6,w44],[w38,w170,w0,w2,w6,w44],[w0,w2,w33,w34,w44,w67],[w195,w0,w2,w5,w34,w44],[w0,w2,w5,w33,w44,w107],[w0,w2,w5,w33,w44,w203],[w90,w0,w2,w33,w44,w67],[w195,w90,w0,w2,w5,w44],[w0,w2,w6,w33,w219],[w0,w2,w6,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 84 [3688449199345569848,16358204174650901360,406941097622768132,34682665126063084,12921094856938561027,3827498816874459959,327733]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w0,w2,w6,w44,w227],[w211,w0,w2,w6,w44],[w170,w0,w2,w6,w44,w49],[w170,w0,w2,w44,w49],[w77,w170,w0,w2,w44],[w0,w2,w5,w33,w67,w49],[w0,w2,w6,w33,w67,w49],[w0,w2,w33,w67,w49],[w0,w2,w33,w44,w67,w107],[w220,w0,w2,w33,w44,w67],[w0,w2,w6,w67,w42],[w0,w2,w6,w228,w44],[w0,w106,w5,w6,w33,w44],[w195,w0,w2,w5,w6,w49],[w0,w106,w5,w33,w44,w49],[w141,w0,w2,w5,w33,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 94 [307523730881659955,4617952341361636404,1600494503649698880,10034940484285110550,10619406215285930259,229686894558163427,29255799875]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_3 : List (List Nat) := [[w195,w0,w2,w5,w49],[w99,w0,w2,w6,w44],[w89,w0,w2,w5,w6,w36],[w38,w0,w2,w6,w36,w67],[w38,w0,w2,w5,w36,w49],[w52,w0,w2,w5,w6,w36],[w0,w2,w5,w6,w36,w67],[w0,w2,w6,w36,w67],[w0,w2,w5,w6,w36,w49],[w0,w2,w5,w36,w49],[w38,w0,w106,w5,w6,w44],[w89,w0,w106,w5,w6,w44],[w38,w169,w0,w2,w5,w44],[w38,w0,w2,w6,w41,w67],[w38,w0,w2,w5,w67,w49],[w38,w0,w2,w6,w67,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_3 : LevelN true s32_T 5 s32_d_5_3 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 53 [9526295651039265603,33558268261466899,228425813849906049,11888898424900]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_4 : List (List Nat) := [[w38,w0,w2,w67,w49],[w38,w140,w0,w5,w6,w44],[w38,w0,w106,w5,w44,w49],[w38,w140,w0,w5,w44,w49],[w0,w2,w6,w197,w67],[w196,w0,w2,w67,w49],[w0,w2,w6,w34,w41,w67],[w0,w2,w5,w221,w6,w44],[w90,w0,w2,w6,w41,w67],[w88,w0,w2,w5,w6,w67],[w192,w0,w2,w6,w41,w67],[w0,w2,w91,w6,w41,w67],[w88,w0,w2,w6,w41,w67],[w88,w0,w2,w6,w67],[w0,w2,w6,w41,w67,w107],[w220,w0,w2,w6,w41,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_4 : LevelN true s32_T 5 s32_d_5_4 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 89 [1691437373059002647,985051483002321585,1288100966804566045,2864468240883552353,1239460789396481987,3459806352999907475,4216374172]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_5 : List (List Nat) := [[w0,w2,w5,w179,w34,w44],[w90,w0,w2,w5,w179,w44],[w229,w0,w2,w6,w44],[w230,w0,w2,w5,w6,w44],[w0,w2,w34,w67,w49],[w0,w222,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w209],[w0,w202,w2,w6,w44,w67],[w0,w202,w2,w5,w44,w49],[w0,w2,w6,w203,w67],[w90,w0,w2,w67,w49],[w0,w2,w134,w6,w67],[w0,w106,w2,w5,w67,w49],[w0,w2,w5,w67,w49,w42],[w89,w0,w2,w5,w67,w49],[w140,w0,w2,w5,w67,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_5 : LevelN true s32_T 5 s32_d_5_5 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 108 [11548356860646212352,144396942242365738,6542535141014375506,1441434803995261898,5769183398421991681,6936670494344208554,4630830732138038193,11840537600]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_6 : List (List Nat) := [[w0,w2,w67,w49,w107],[w141,w0,w2,w67,w49],[w0,w2,w67,w102,w49],[w192,w0,w2,w67,w49],[w0,w106,w2,w6,w67,w49],[w0,w2,w6,w67,w49,w42],[w89,w0,w2,w6,w67,w49],[w140,w0,w2,w6,w67,w49],[w140,w0,w2,w6,w67],[w220,w0,w2,w67,w49],[w0,w106,w2,w67,w49],[w0,w2,w67,w49,w42],[w89,w0,w2,w67,w49],[w140,w0,w2,w67,w49],[w0,w222,w2,w6,w44,w67],[w0,w213,w2,w6,w44,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_6 : LevelN true s32_T 5 s32_d_5_6 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 218 [4912613808596719174,1428824573372925251,3558231020618645764,5047889158874608708,4559525480279458065,14051530202039992507,3463560119805110975,15218599036022502173,436571013468901834,1593724373566772484,13496499961098386198,12818173839714378595,1672958842118561715,3727735106642361201,3653351973893248605,205126013437107507,26031685900]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_7 : List (List Nat) := [[w0,w106,w5,w6,w44,w42],[w77,w0,w106,w2,w5,w49],[w99,w0,w2,w6,w44,w49],[w77,w0,w2,w5,w49,w42],[w89,w140,w0,w5,w6,w44],[w89,w77,w0,w2,w5,w49],[w77,w140,w0,w2,w5,w49],[w0,w223,w2,w5,w6,w44],[w89,w0,w106,w5,w44,w49],[w0,w106,w5,w44,w49,w42],[w0,w2,w5,w44,w42,w107],[w141,w0,w2,w5,w44,w42],[w99,w0,w2,w44,w49],[w89,w0,w2,w5,w36,w49],[w89,w140,w0,w5,w44,w49],[w140,w0,w2,w5,w44,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_7 : LevelN true s32_T 5 s32_d_5_7 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 35 [1339556182095054607,14700794565302663601,994479354823263040,7261]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_8 : List (List Nat) := [[w141,w140,w0,w2,w5,w44],[w0,w222,w2,w5,w44,w49],[w0,w223,w2,w5,w44,w49],[w231,w0,w2,w6,w44],[w77,w231,w0,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_8 : LevelN true s32_T 5 s32_d_5_8 := levelStep_fast (nl := 39) (nx := s32_x_4) (decHints s32_P 18 [4412403573917402048,1127220035]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_5 : List (List Nat) := (((s32_d_5_0 ++ s32_d_5_1) ++ (s32_d_5_2 ++ s32_d_5_3)) ++ ((s32_d_5_4 ++ s32_d_5_5) ++ (s32_d_5_6 ++ (s32_d_5_7 ++ s32_d_5_8))))
set_option maxRecDepth 16384 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append (LevelN_append (LevelN_append s32_l_5_0 s32_l_5_1) (LevelN_append s32_l_5_2 s32_l_5_3)) (LevelN_append (LevelN_append s32_l_5_4 s32_l_5_5) (LevelN_append s32_l_5_6 (LevelN_append s32_l_5_7 s32_l_5_8))))
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 133 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := [[w0,w2,w5,w232,w44],[w233,w0,w2,w5,w44],[w0,w2,w5,w6,w189],[w0,w149,w2,w24,w6,w44],[w83,w0,w2,w24,w6,w44],[w38,w0,w2,w5,w24,w6,w44],[w0,w2,w24,w6,w44,w67],[w126,w0,w2,w24,w6,w44],[w0,w2,w5,w6,w80,w44],[w78,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 231 [16149439737411316575,2305934132680597077,16196064302654956990,8534272324453361,17429163631525691397,6115971857361592531,11957057366619709470,4468911135255626755,4746880543192122163,4918831293482271795,4689398071196648512,217017225394209092,5044897109799690596,4612894656592905862,153125035279859971,13554716453700640,3765927958465658944,288874447684]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w46,w0,w2,w5,w6,w44],[w0,w2,w5,w24,w6,w44,w49],[w0,w2,w5,w24,w44,w49],[w77,w0,w2,w5,w24,w44],[w0,w2,w5,w6,w190,w44],[w191,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w124],[w192,w0,w2,w5,w6,w44],[w83,w4,w0,w2,w6,w44],[w38,w83,w0,w2,w5,w6,w44],[w52,w83,w0,w2,w5,w6,w44],[w83,w0,w2,w155,w6,w44],[w83,w90,w0,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 290 [2396830976819947654,3762391634281768371,6937148992080589379,6644002076893393249,2306840494146269507,4746864381921525792,2315026708103905540,14123363971352240608,289356724984652047,793108798328881585,5836957635274245643,798053305123124251,9539822146156170049,811285805451863176,4661423818674488331,1132567346209151754,4800909779137474564,5764677935829106945,360407069099261700,1126750109059844,11536847868880946203,432]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : List (List Nat) := [[w83,w0,w2,w6,w44,w67],[w126,w83,w0,w2,w6,w44],[w83,w0,w2,w5,w6,w44,w49],[w83,w0,w2,w5,w44,w49],[w77,w83,w0,w2,w5,w44],[w226,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w194],[w0,w87,w2,w5,w33,w44],[w0,w87,w2,w5,w6,w44,w41],[w52,w0,w87,w2,w5,w6,w44],[w0,w87,w2,w6,w44,w67],[w0,w87,w2,w5,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 270 [4254565759491006742,838807598747685188,229125345586201412,12771652265033204491,5350870076952875184,3675044043118877530,14676416503772917937,13060643087959929035,437250150056861697,288301020110065728,16211584277158953446,12682245266563145314,1349587516871172786,2171493949734301719,2536450120403260081,3473122083620463107,120228397050989683,1153434633208529249,3099242628360963073,1161971728178602140,2308590346033041963,2]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : List (List Nat) := [[w32,w2,w5,w6,w33,w44],[w32,w2,w5,w6,w44],[w38,w0,w2,w5,w6,w33,w44],[w38,w0,w2,w5,w33,w44],[w0,w2,w5,w33,w34,w44],[w90,w0,w2,w5,w33,w44],[w0,w2,w234,w6,w33,w44],[w0,w2,w234,w6,w44],[w170,w0,w2,w5,w6,w44],[w170,w0,w2,w6,w33,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : LevelN true s32_T 6 s32_d_6_3 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 215 [16950047194432354457,3702860133312510515,16589787561185226470,8845806814460477345,2177528533956166178,11664498966055346978,2318259384425172002,11577180073183813674,9292931129191555106,216314565442617011,229684353872212798,6007247814340440547,16194195355673681973,2323894819176317011,306249447922930176,12911820861844227134,13568743547538484,5127104]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_4 : List (List Nat) := [[w170,w0,w2,w6,w44],[w0,w2,w5,w6,w33,w44,w67],[w0,w2,w6,w33,w44,w67],[w126,w0,w2,w6,w33,w44],[w0,w2,w5,w6,w33,w44,w49],[w0,w2,w5,w33,w44,w49],[w77,w0,w2,w5,w33,w44],[w0,w2,w5,w6,w44,w42],[w195,w0,w2,w5,w6,w44],[w38,w0,w2,w5,w84,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_4 : LevelN true s32_T 6 s32_d_6_4 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 289 [17416550331876418724,13019989206405723232,2175445535248659204,4452958557293630672,3766445400132698176,10592469635416069686,1810308484203887671,12985097294987202451,7017568150526353467,1842263832390533521,17376923988708815382,2457019356359922081,6715342261874525427,4114515390901967309,3612475384979890425,2457019356367958560,7161173179028681696,11029204067895777384,10626684565118518025,12985003836641282147,14497994509990828299,691882647384322545,2564]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_5 : List (List Nat) := [[w0,w2,w5,w84,w6,w44],[w191,w38,w0,w2,w5,w6,w44],[w38,w0,w2,w5,w6,w44,w36],[w0,w2,w5,w6,w44,w36],[w89,w38,w0,w2,w5,w6,w44],[w89,w0,w2,w5,w6,w44],[w38,w196,w0,w2,w5,w44],[w38,w0,w2,w5,w6,w44,w41],[w52,w38,w0,w2,w5,w6,w44],[w38,w0,w2,w5,w6,w44,w67],[w38,w0,w2,w6,w44,w67],[w126,w38,w0,w2,w6,w44],[w38,w0,w2,w5,w6,w44,w49],[w38,w0,w2,w5,w44,w49],[w77,w38,w0,w2,w5,w44],[w0,w2,w5,w6,w44,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_5 : LevelN true s32_T 6 s32_d_6_5 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 296 [4614502976890242624,121908631439541248,2288376019110873600,1363872948539585085,17583187036996783890,8581349130481301473,17836638116128158173,8302348061582044080,3617235073820942110,2527107784247018275,379517487697625581,8943895079048805391,15002340574677660495,8596816976703983487,8071296568062379793,3387536052768874384,1953157230214959345,8732786987204681488,17852536306943586583,8149107546240743392,7457732771835928610,17510561707401095272,1306379372422488130,34]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_6 : List (List Nat) := [[w196,w0,w2,w6,w44,w67],[w196,w0,w2,w5,w44,w49],[w52,w0,w2,w5,w6,w41],[w0,w2,w5,w6,w34,w44,w41],[w90,w0,w2,w5,w6,w44,w41],[w0,w2,w5,w6,w41,w67],[w0,w2,w6,w41,w67],[w53,w0,w2,w5,w6,w44],[w0,w2,w5,w91,w6,w44,w41],[w88,w0,w2,w5,w6,w44,w41],[w88,w0,w2,w5,w6,w44],[w0,w2,w5,w47,w6,w44],[w192,w52,w0,w2,w5,w6,w44],[w235,w52,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w179,w44],[w89,w52,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_6 : LevelN true s32_T 6 s32_d_6_6 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 283 [18844534092882192,1094430797433159697,2317425338252017679,1085139031544636176,2242256128506405406,1296859822238728864,11912324081579534912,11542784123887165269,71512923554642449,6016023299534869388,17690974068457551407,9826915767731638162,1444268189377630470,7130336253052142603,1236106651164942903,5977175518044242946,1158613025111376631,3545478890506175280,7078171499863302404,454675486049777768,1842950333772596227,223022358937]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_7 : List (List Nat) := [[w52,w0,w2,w5,w6,w34,w44],[w52,w90,w0,w2,w5,w6,w44],[w0,w2,w5,w157,w6,w44],[w168,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w198],[w0,w2,w6,w34,w44,w67],[w0,w2,w5,w34,w44,w49],[w0,w2,w5,w6,w44,w107],[w0,w2,w131,w5,w6,w44],[w0,w199,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_7 : LevelN true s32_T 6 s32_d_6_7 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 251 [4623559859315418447,216320693145380431,3539301756334637538,2171262933756420883,2449983420045923665,17429059177821447429,2336275300186202228,22521167858492702,4615276340539707936,2308991254606651140,162430921495086112,2497810811664269313,1425083806199632,9693512360073171201,296678216698965124,2585214096198600000,3476780235481948672,1297074076615469152,21546008901]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_8 : List (List Nat) := [[w0,w2,w201,w5,w6,w44],[w0,w202,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w203],[w90,w0,w2,w6,w44,w67],[w90,w0,w2,w5,w44,w49],[w126,w0,w2,w6,w67],[w0,w2,w5,w6,w67,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_8 : LevelN true s32_T 6 s32_d_6_8 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 244 [2450802770455201334,3545196994109648896,2162336396669903408,2306303650614665890,9663320461735686698,2567882035428438150,79658518490448386,153441336197009921,2256321041183999505,4414953702479171586,4819083551067935216,1297813988119220736,766087041726358053,2166829562338530037,4980432400271945472,18217065167216304212,5767755426167431360,162129861481934592,35330419073060]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_9 : List (List Nat) := [[w0,w2,w5,w67,w49],[w0,w2,w6,w44,w67,w102],[w192,w0,w2,w6,w44,w67],[w0,w2,w6,w67,w49],[w0,w2,w67,w49],[w0,w2,w6,w44,w67,w107],[w220,w0,w2,w6,w44,w67],[w0,w2,w134,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_9 : LevelN true s32_T 6 s32_d_6_9 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 239 [6127627076401901537,1377824405548496196,6171326013854994449,4847072985650438148,12985060817472540468,4901401165059875910,4663429084019886912,1444281418594862132,1139682095208071934,17383847236552560398,1100289253364088720,1219431766433536,5756996450065013217,7214573154855764991,17695474724827652452,4629775187842384966,24470938575036484,4967630867557130064,9655791132029027413,1166451008880107654,3462757047022460930,0]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_10 : List (List Nat) := [[w0,w206,w2,w5,w6,w44],[w126,w0,w2,w134,w6,w44],[w126,w0,w206,w2,w6,w44],[w0,w106,w2,w5,w6,w44,w49],[w0,w106,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w49,w42],[w89,w0,w2,w5,w6,w44,w49],[w140,w0,w2,w5,w6,w44,w49],[w140,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w49,w107],[w141,w0,w2,w5,w6,w44,w49],[w141,w0,w2,w5,w6,w44],[w77,w0,w2,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_10 : LevelN true s32_T 6 s32_d_6_10 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 255 [1224982465910703750,12731679450491592706,3472330151029682176,3539269861876264495,805584694777217811,16190734277579642390,428456612859023872,12752057133266434831,2455078696678081543,17393995444312293169,2267350648751387397,2589956474425964922,6859878552197736511,4902509628878688497,17524370508560274208,1593767664795923218,2387209070038761909,17596804568782754224,81647539039896694,2166319668933030916,7201784454814237666,33025069152063]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_11 : List (List Nat) := [[w0,w106,w2,w5,w44,w49],[w0,w2,w5,w44,w49,w42],[w89,w0,w2,w5,w44,w49],[w140,w0,w2,w5,w44,w49],[w0,w2,w5,w44,w49,w107],[w141,w0,w2,w5,w44,w49],[w0,w2,w207,w5,w6,w44],[w0,w208,w2,w5,w6,w44],[w77,w0,w2,w207,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_11 : LevelN true s32_T 6 s32_d_6_11 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 278 [12754670991127287318,5904886732787233058,7201505111165342963,17429816708882110006,3478453879143987698,17552567996632903733,1946317135623436192,3827940875735003163,4573251762432988659,1310832381195063656,6049233654422319795,7040977741305765683,4138638678523228513,5886292970272277275,12030013687682359323,1968074282786440475,5018405571687477685,2925202733999129008,2357335551987229470,2956929924525601297,1234587807534712711,2172713553485764465,2418821554468160291,1842267393504446866,9]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_12 : List (List Nat) := [[w77,w0,w208,w2,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_12 : LevelN true s32_T 6 s32_d_6_12 := levelStep_fast (nl := 133) (nx := s32_x_5) (decHints s32_P 24 [16150496603170550322,2003924753]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_6 : List (List Nat) := (((s32_d_6_0 ++ (s32_d_6_1 ++ s32_d_6_2)) ++ (s32_d_6_3 ++ (s32_d_6_4 ++ s32_d_6_5))) ++ ((s32_d_6_6 ++ (s32_d_6_7 ++ s32_d_6_8)) ++ ((s32_d_6_9 ++ s32_d_6_10) ++ (s32_d_6_11 ++ s32_d_6_12))))
set_option maxRecDepth 16384 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append (LevelN_append (LevelN_append s32_l_6_0 (LevelN_append s32_l_6_1 s32_l_6_2)) (LevelN_append s32_l_6_3 (LevelN_append s32_l_6_4 s32_l_6_5))) (LevelN_append (LevelN_append s32_l_6_6 (LevelN_append s32_l_6_7 s32_l_6_8)) (LevelN_append (LevelN_append s32_l_6_9 s32_l_6_10) (LevelN_append s32_l_6_11 s32_l_6_12))))
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 136 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w0,w149,w2,w5,w6,w44],[w0,w2,w5,w24,w6,w44],[w83,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 136) (nx := s32_x_6) (decHints s32_P 207 [9654213879351246848,1080897251871945184,15790148385559944706,414349986377302032,1457975470450030,5208108422594769899,4519277626882295734,16361229167434663360,17312105446113414977,4697834698125214800,3517482197157131067,17704776063693409124,1951220458625179862,14676301063468336157,2376968226237325552,13860742701411774640,13838168164323336200,13853565912260280330,188547794]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w4,w0,w2,w5,w6,w44],[w0,w87,w2,w5,w6,w44],[w0,w2,w5,w6,w33,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 136) (nx := s32_x_6) (decHints s32_P 197 [17295827391251775968,22535740112101590,240157393390107408,16164509907870059566,16643094376760737874,16335085941972430635,2170772541800301089,3157619278957199137,8482438909995822,4147008377712541773,1110368813629102345,137791727426116823,4120273400037712035,1081024379273282195,11673118715740935673,14489470475356274767,11321816503598636483,1727906370329]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_2 : List (List Nat) := [[w38,w0,w2,w5,w6,w44],[w196,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w41],[w52,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_2 : LevelN true s32_T 7 s32_d_7_2 := levelStep_fast (nl := 136) (nx := s32_x_6) (decHints s32_P 242 [17294423373966243548,7871166987236155188,9213907101195114381,15884773984170704321,7871203674255531634,11224901582242034,3397740450834099970,2893600311517311220,2170772541799977510,4554163904257679137,262328352644406794,2315446361756197406,2679397686722887714,4194400540131582242,3321354015531283983,3393514071213302517,1463564547825933849,8026806787525398334,373262310763385104,3613839873434166003,18309332762605450095,1242447296282244353,16222517550449235921,9]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_3 : List (List Nat) := [[w0,w2,w155,w5,w6,w44],[w0,w2,w5,w6,w34,w44],[w35,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_3 : LevelN true s32_T 7 s32_d_7_3 := levelStep_fast (nl := 136) (nx := s32_x_6) (decHints s32_P 197 [9395214857705007455,2459498789079478752,2354289699921538351,17663700350896563486,360338685718291092,2162258950251422208,3527867035067359234,16150051132111082255,6642636779812489393,4471844632822546946,14056225371078402,67554408883290128,360602439686352896,152576409661272320,2442393566383826208,2666693950833696770,0]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_4 : List (List Nat) := [[w90,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w67],[w0,w2,w6,w44,w67],[w126,w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_4 : LevelN true s32_T 7 s32_d_7_4 := levelStep_fast (nl := 136) (nx := s32_x_6) (decHints s32_P 212 [2500889922592997922,3264864668138783986,2170907772599259426,2243368491704506837,207818827838595625,2460076040728604674,1100294553472466450,1225313014909029444,6159872832136353839,135411386669002832,16231519737473994993,16213263506774901249,3391511726265529565,4544518295741862169,6156217234224398100,307966621323025,16149927050994516063,364510095912010018,1157730631532404764,7213327]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_5 : List (List Nat) := [[w126,w0,w2,w6,w44],[w0,w2,w5,w6,w44,w49],[w0,w2,w5,w44,w49],[w77,w0,w2,w5,w6,w44],[w77,w0,w2,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_5 : LevelN true s32_T 7 s32_d_7_5 := levelStep_fast (nl := 136) (nx := s32_x_6) (decHints s32_P 176 [17374332379714224609,18307188497255686416,6710412287285467151,1526490541296721885,8574529607379803934,5765716183579172861,2167426672567067634,9724501949842415360,6764728665716629985,6874170195126332827,2167708151301904119,1231205709076866805,9160933447850596376,18307728489855328810,2314618345231605763,2801557835222228498,3206329284790673905,274949023383621664,2017]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := ((s32_d_7_0 ++ (s32_d_7_1 ++ s32_d_7_2)) ++ (s32_d_7_3 ++ (s32_d_7_4 ++ s32_d_7_5)))
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append (LevelN_append s32_l_7_0 (LevelN_append s32_l_7_1 s32_l_7_2)) (LevelN_append s32_l_7_3 (LevelN_append s32_l_7_4 s32_l_7_5)))
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 22 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 22) (nx := s32_x_7) (decHints s32_P 30 [18358279321236590056,14966501684905578304,8939959358487075254,17603724]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 8608476809634739212
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s33_B s4_B s4_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[2,3,10,13,14,16,21,22,25],[0,5,6,9,11,15,23])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,1024,8192,16384,65536,2097152,4194304,33554432]
def s33_QM : List Nat := [1,32,64,512,2048,32768,8388608]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [118752]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 8608146311901235062
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (56294136361779,4,[2,3,0],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (3689348814741910323,5,[2,3,4,0],false) := mkSlice (w := 0) s34_B s1_B s1_L (by decide +kernel)
def s34_Z : List SliceD := [(71776119077928960,4,[0,1,2],false),(1085086035472220160,4,[0,1,3],false),(1229782938247303441,4,[4,2,3],false),(17294086455919964160,3,[0,1,4],false),(56294136361779,4,[2,3,0],false),(1095216660735,4,[0,1,2],false),(3689348814741910323,5,[2,3,4,0],false)]
set_option maxRecDepth 16384 in
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2),(1,3,0)]),(1,[(3,1,2),(1,3,0)]),(2,[(3,0,1)]),(1,[]),(3,[]),(4,[]),(0,[]),(5,[]),(1,[(1,1,2)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(2,[]),(6,[]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[],[2]],[1,2,4,5,6,8,9,14,17,18,20,24,28,29,30],[0,3,7,12,13,15,16,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,16,32,64,256,512,16384,131072,262144,1048576,16777216,268435456,536870912,1073741824]
def s34_QM : List Nat := [1,8,128,4096,8192,32768,65536,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 15 15 255 15 8 256 (ofL [72340172838076673,4521260802379792]) (ofL [1152921504606846975,1152921504606846975]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[3,12,11,6,4,5,7,2,8,15,16,17,0,9,13,26],[19,20,22,1,10,14,29,24,18,25,27,21,23,31,32]]
def s34_d_4 : List (List Nat) := [[w236,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 3 [9116443]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 1 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w126,w0,w2,w3,w6],[w126,w0,w2,w24,w6],[w126,w0,w2,w5,w33],[w46,w0,w2,w24,w6],[w237,w0,w2,w5,w6,w44],[w50,w0,w2,w5,w6,w44],[w238,w0,w2,w6],[w0,w2,w134,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 1) (nx := s34_x_4) (decHints s34_P 102 [4932695037227057159,3838285143353606149,4613238750112400227,11181078072344474688,16189098411243737385,8301070773105516627,3688453606601675232,0]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 8 = s34_d_5.length := rfl
def s34_d_6_0 : List (List Nat) := [[w0,w2,w5,w3,w6,w44],[w0,w2,w5,w24,w6,w44],[w0,w2,w5,w33,w44],[w4,w0,w2,w6,w44],[w0,w2,w5,w6,w41],[w151,w0,w2,w5,w6],[w0,w2,w5,w6,w34,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 8) (nx := s34_x_5) (decHints s34_P 177 [4633677492799013602,301184840206881248,289322195495032290,6936462826714189828,1395581393489117920,3847775246753482814,9079539569835271347,16221408447828992481,16293464479212084769,3703703820363108369,2603931649055793633,2163424029371008091,6945078597197366019,736]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1 : List (List Nat) := [[w0,w2,w39,w5,w6],[w126,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 8) (nx := s34_x_5) (decHints s34_P 63 [3316056934223577573,13490497926318981125,10377832117094037472,806988801181102080,3146547]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6 : List (List Nat) := (s34_d_6_0 ++ s34_d_6_1)
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append s34_l_6_0 s34_l_6_1)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 9 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 9) (nx := s34_x_6) (decHints s34_P 50 [2315743776457495073,3534176845343013398,216384349541171707,233061470502125691]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 8608392593915979636
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (93823560602965,4,[2,3,1],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (264913582878960,3,[0,1,3],true) := mkSlice (w := 4) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (17294086455919964160,3,[1,0,4],false) := mkSlice (w := 12) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (280375465148160,3,[0,1,2],true) := mkSlice (w := 8) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
def s35_Z : List SliceD := [(1229782938247303441,4,[2,3,4],false),(93823560602965,4,[2,3,1],false),(1085102592571150095,4,[0,1,3,4],false),(4222189076152335,3,[0,1,4],false),(264913582878960,3,[0,1,3],true),(17294086455919964160,3,[1,0,4],false),(280375465148160,3,[0,1,2],true),(56294136361779,4,[0,2,3],false),(6148914691236517205,5,[2,3,1,4],false),(1095216660735,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[]),(7,[]),(2,[(1,2,3)]),(8,[]),(9,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[2]],[2,4,5,6,8,9,10,13,16,17,18,20,24,28,29,30],[0,1,7,11,12,14,15,19,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,16,32,64,256,512,1024,8192,65536,131072,262144,1048576,16777216,268435456,536870912,1073741824]
def s35_QM : List Nat := [1,2,128,2048,4096,16384,32768,524288,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 12 12 511 16 9 512 (ofL [18049651735527937,144397213884223496,32832]) (ofL [1152921504606846975,1152921504606846975,16777215]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[7,2,8,0,6,10,4,11,5,3,12,9,18,14,20,21],[1,13,15,16,17,29,19,28,23,24,25,26,31,22,30,32],[33]]
def s35_d_4 : List (List Nat) := [[w30,w1,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 1 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w0,w1,w5,w6,w44],[w30,w2,w5,w6,w44],[w0,w2,w155,w34,w44],[w0,w239,w2,w5,w6,w44],[w0,w2,w131,w5,w6,w44],[w0,w2,w5,w6,w200],[w126,w0,w2,w6,w67],[w126,w0,w2,w6,w49],[w126,w0,w2,w5,w49],[w126,w0,w2,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 1) (nx := s35_x_4) (decHints s35_P 76 [4720307023754910627,4904729238365619225,4662424219543405633,6968159605933237348,16293467391187100128,33148027289777]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 10 = s35_d_5.length := rfl
def s35_d_6_0 : List (List Nat) := [[w0,w2,w5,w3,w6,w44],[w19,w0,w2,w5,w6,w44],[w0,w2,w5,w24,w6,w44],[w4,w0,w2,w5,w6,w44],[w0,w2,w155,w5,w6,w44],[w0,w2,w5,w6,w34,w44],[w35,w0,w2,w5,w6,w44],[w0,w2,w5,w6,w44,w67],[w0,w2,w5,w44,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 10) (nx := s35_x_5) (decHints s35_P 249 [8072813743028114773,5900739240148207172,3698885986835960853,13129458790924673049,4932046886831993654,1383472820698227206,2959763476033177364,1258782567932724510,8581346492449648737,3116934335593550998,13043621081863439937,12974942068555855127,4702902711052402969,8228694315975917060,12324150965083047492,16149380566352938567,4931524071228710433,831494]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w126,w0,w2,w5,w6,w44],[w126,w0,w2,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 10) (nx := s35_x_5) (decHints s35_P 57 [99432135875842053,121615199827583534,437994727162491008,13487720133550596123,1967280]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := (s35_d_6_0 ++ s35_d_6_1)
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append s35_l_6_0 s35_l_6_1)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 11 = s35_d_6.length := rfl
def s35_d_7 : List (List Nat) := [[w0,w2,w5,w6,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 11) (nx := s35_x_6) (decHints s35_P 44 [6824601975811028277,3513928350926843984,2070260212148252722,25979515150806091]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 18389603781545623348
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s36_B s14_B s14_L (by decide +kernel)
def s36_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[2,4,5,8,11,14],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,16,32,256,2048,16384]
def s36_QM : List Nat := [1,2,8,64,128]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 31 6 5 32 34636833 1073741823 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [2016]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def stop_T : Nat := 3689351034380678642
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,3,19),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (217020518514230019,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (57421771435671756,7,[5,0,4,2],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,5,2,3],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (23925738098196565,5,[1,4,5,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966855136706560,4,[2,4,0,1],true) := mkSlice (w := 40) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,9,[1,0,5,3,2],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (858993459,5,[4,0,3,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (868082074056920076,6,[0,5,4,3],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (56294136361779,5,[0,3,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (71776119077928960,4,[1,5,0,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4222189076152335,6,[1,4,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1095216660735,6,[1,0,5,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,4,0,1],true) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,0,4,3,2],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560602965,5,[1,2,5,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,4,5,2,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,0,5,4,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1080880403494997760,4,[4,1,5,0],true) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12297829382473034410,5,[2,4,3,5,1],true) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71777214294589695,8,[1,5,4,0,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919131752989213764,5,[5,4,2,3],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (723401728380766730,4,[4,5,3,1],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (281470681743360,4,[3,2,0,1],true) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (187647121205930,4,[2,5,3,1],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,0,3],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (252645135,5,[1,0,4,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3689348814741910323,6,[0,3,4,5,2],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (280375465148160,4,[2,1,5,0],true) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (12297829381041378645,7,[1,0,4,3,2],false) := mkEqSlice (src := 0) (dst := 5) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374966855153418495,9,[1,3,4,0,2],false) := mkEqSlice (src := 3) (dst := 5) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (12273903644374837845,8,[1,5,0,4,2],false) := mkEqSlice (src := 0) (dst := 3) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14106333703424951235,8,[5,1,0,3,4],false) := mkEqSlice (src := 1) (dst := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (14757226376558555955,8,[1,5,0,3,2],false) := mkEqSlice (src := 1) (dst := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (65535,5,[1,0,3,2],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
def stop_Z : List SliceD := [(217020518514230019,5,[0,3,4,5],false),(57421771435671756,7,[5,0,4,2],false),(6148820867675914240,4,[1,5,2,3],false),(23925738098196565,5,[1,4,5,2],false),(18374966855136706560,4,[2,4,0,1],true),(281470681808895,9,[1,0,5,3,2],false),(858993459,5,[4,0,3,2],false),(868082074056920076,6,[0,5,4,3],false),(56294136361779,5,[0,3,5,2],false),(71776119077928960,4,[1,5,0,2],false),(4222189076152335,6,[1,4,0,5],false),(1095216660735,6,[1,0,5,2],false),(1085102592318504960,4,[3,4,0,1],true),(14757395258967641292,8,[5,0,4,3,2],false),(93823560602965,5,[1,2,5,3],false),(6148914691236517205,6,[1,4,5,2,3],false),(1085102592571150095,9,[1,0,5,4,3],false),(1080880403494997760,4,[4,1,5,0],true),(12297829382473034410,5,[2,4,3,5,1],true),(71777214294589695,8,[1,5,4,0,2],false),(4919131752989213764,5,[5,4,2,3],false),(723401728380766730,4,[4,5,3,1],true),(281470681743360,4,[3,2,0,1],true),(187647121205930,4,[2,5,3,1],true),(1085086035472220160,4,[1,5,0,3],false),(252645135,5,[1,0,4,3],false),(3689348814741910323,6,[0,3,4,5,2],false),(280375465148160,4,[2,1,5,0],true),(12297829381041378645,7,[1,0,4,3,2],false),(18374966855153418495,9,[1,3,4,0,2],false),(12273903644374837845,8,[1,5,0,4,2],false),(14106333703424951235,8,[5,1,0,3,4],false),(14757226376558555955,8,[1,5,0,3,2],false),(65535,5,[1,0,3,2],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,3)]),(0,[]),(1,[(1,1,3),(1,2,3)]),(2,[]),(3,[(3,1,2)]),(4,[(1,0,1)]),(5,[(0,0,1),(1,5,3)]),(2,[(1,2,3)]),(6,[(3,0,1)]),(7,[(1,0,1),(2,4,2)]),(7,[(1,0,1),(1,4,3)]),(8,[(2,1,3),(1,0,3)]),(8,[]),(9,[]),(10,[(1,2,3),(2,4,1)]),(1,[(2,1,3)]),(8,[(2,0,3),(1,1,3)]),(10,[(1,2,3),(2,4,0)]),(11,[(1,1,2),(2,4,0)]),(12,[]),(4,[]),(13,[(1,1,4),(1,1,3)]),(3,[]),(6,[]),(14,[]),(15,[(0,0,2)]),(1,[(1,0,1)]),(14,[(0,0,2)]),(15,[(3,0,2)]),(1,[(2,0,1)]),(16,[(0,0,1),(1,5,4)]),(15,[]),(0,[(1,1,3)]),(3,[(0,0,2)]),(17,[]),(18,[]),(1,[(1,0,1),(2,4,2)]),(19,[]),(1,[]),(8,[(1,0,2)]),(20,[(2,0,1)]),(13,[(1,0,1),(2,5,2)]),(1,[(1,1,3),(1,0,1)]),(8,[(1,0,3)]),(8,[(2,0,3)]),(1,[(1,0,1),(1,1,2)]),(1,[(2,1,2),(1,0,1)]),(8,[(2,1,3)]),(16,[(1,1,2),(2,5,3)]),(8,[(1,1,3)]),(1,[(1,0,1),(0,4,2)]),(21,[]),(22,[]),(23,[]),(0,[(2,1,2)]),(5,[]),(24,[]),(25,[(2,1,2)]),(26,[]),(13,[]),(5,[(0,0,1)]),(19,[(1,1,3),(2,5,2)]),(19,[(2,1,3),(1,1,3)]),(1,[(2,0,1),(1,0,1)]),(5,[(1,1,2),(1,5,3)]),(27,[]),(28,[(2,1,2)]),(28,[(0,0,1)]),(28,[(3,0,1)]),(20,[]),(29,[]),(5,[(2,0,1),(1,1,2)]),(29,[(1,1,3),(2,5,2)]),(5,[(0,0,2),(1,1,2)]),(20,[(1,0,3)]),(1,[(3,0,1)]),(5,[(1,1,2),(0,5,0)]),(16,[(1,1,2),(0,5,0)]),(16,[(1,1,2),(2,5,0)]),(5,[(1,1,2),(2,5,0)]),(5,[(1,1,2),(0,1,2)]),(30,[(2,1,2)]),(1,[(0,0,1),(1,0,1)]),(16,[]),(31,[]),(32,[]),(16,[(0,0,1),(1,5,2)]),(5,[(0,0,1),(1,5,2)]),(30,[]),(16,[(0,0,1),(3,5,2)]),(5,[(0,0,1),(3,5,2)]),(16,[(1,1,2),(0,0,1)]),(16,[(0,0,1)]),(16,[(2,0,1),(1,5,2)]),(19,[(2,0,3),(1,5,1)]),(16,[(2,0,1),(3,5,2)]),(5,[(2,0,1),(3,5,2)]),(16,[(2,0,1),(1,1,2)]),(5,[(1,1,3)]),(29,[(1,1,3)]),(30,[(1,1,2)]),(16,[(1,1,2),(1,5,4)]),(16,[(1,1,4),(2,5,2)]),(5,[(1,1,3),(2,5,2)]),(13,[(1,1,3),(2,5,0)]),(16,[(2,1,4),(1,5,2)]),(5,[(2,1,3),(1,5,2)]),(28,[]),(16,[(1,1,2),(2,1,4)]),(16,[(3,1,2),(2,1,4)]),(16,[(1,2,4),(2,1,4)]),(5,[(1,2,3),(2,1,3)]),(16,[(0,1,2),(2,1,2)]),(16,[(3,1,2),(0,1,2)]),(16,[(0,1,2),(1,1,2)]),(16,[(0,1,2)]),(16,[(1,2,4),(0,1,2)]),(5,[(1,2,3),(0,1,2)]),(16,[(2,1,2),(1,1,2)]),(5,[(1,1,2),(3,1,2)]),(16,[(1,1,2),(3,1,2)]),(16,[(0,0,2),(1,1,2)]),(16,[(2,0,2),(1,1,2)]),(5,[(2,0,2),(1,1,2)]),(29,[(3,1,3)]),(16,[(1,1,2),(2,5,4)]),(5,[(1,1,2),(2,5,3)]),(5,[(1,1,2)]),(16,[(2,1,2),(1,5,4)]),(5,[(2,1,2),(1,5,3)]),(16,[(0,0,2),(2,1,2)]),(5,[(0,0,2),(2,1,2)]),(25,[]),(33,[]),(29,[(0,0,1)]),(16,[(2,0,2),(3,1,2)]),(29,[(2,0,1)]),(5,[(2,0,2),(3,1,2)]),(16,[(0,0,2),(1,5,1)]),(5,[(0,0,2),(1,5,1)]),(16,[(0,0,2),(3,5,1)]),(16,[(2,0,2),(1,5,1)]),(5,[(2,0,2),(1,5,1)]),(1,[(0,0,1)]),(16,[(2,0,2),(3,5,1)]),(16,[(1,2,4),(0,5,1)]),(29,[(0,1,3)]),(16,[(1,2,4),(2,5,1)]),(29,[(2,1,3)]),(5,[(1,2,3),(2,5,1)]),(16,[(2,0,1)]),(5,[(2,0,1)]),(16,[(1,1,4)]),(16,[(2,1,4)]),(5,[(2,1,3)]),(16,[(2,1,2)]),(5,[(0,1,2)]),(16,[(3,1,2)]),(16,[(1,1,2)]),(5,[(2,1,2)]),(5,[(3,1,2)]),(16,[(0,0,2)]),(5,[(0,0,2)]),(16,[(2,0,2)]),(5,[(2,0,2)]),(16,[(1,2,4)]),(5,[(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,4,6,7,8,10,13,14,15,17,19,20,22,24,25,26,27,32,33,34,36,37,40,42,44,45,48,49,52,56,57],[0,3,9,11,16,18,35,38,39,41,43,46,47,50,51,54,58,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,64,128,256,1024,8192,16384,32768,131072,524288,1048576,4194304,16777216,33554432,67108864,134217728,4294967296,8589934592,17179869184,68719476736,137438953472,1099511627776,4398046511104,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,8,512,2048,65536,262144,34359738368,274877906944,549755813888,2199023255552,8796093022208,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,288230376151711744,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 167 167 262143 31 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,281476050456576,4398063288384,18014467229220865,281476050456576,4398063288384,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,262143]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,20,58,22,26,1,31,38,51,12,59,35,37,24,29,3],[69,34,52,0,19,8,27,83,55,41,25,48,77,36,4,70],[132,78,61,53,5,30,57,73,92,71,115,155,64,6,40,33],[107,133,76,110,147,152,158,60,111,121,127,75,114,145,157,125],[176,56,98,100,168,171,88,153,165,167,172,177,39,109,9,10],[174,181,199,161,163,175,28,198,79,126,2,170,178,184,197,200],[65,101,149,150,169,14,192,193,202,205,210,218,54,95,99,105],[122,141,166,173,180,182,190,195,196,201,203,214,233,74,86,89],[102,119,120,135,138,159,7,179,187,188,189,191,194,204,207,208],[209,211,215,216,93,116,128,130,160,32,206,212,213,219,220,221],[222,223,225,226,227,228,232,234,236,239,241,91,143,183,42,185],[186,45,217,224,229,231,235,237,238,240,242,243,62,81,85,103],[124,139,144,154,13,17,46,50,230,72,250,251,253,268,275,281],[84,97,106,108,112,123,129,140,148,151,156,162,164,15,43,44],[66,244,249,252,254,256,258,267,269,274,279,80,96,113,118,142],[11,18,47,63,245,246,247,248,255,257,259,260,261,262,263,264],[265,266,270,271,272,273,276,277,278,280,282]]
def stop_d_4_0 : List (List Nat) := [[w240,w241,w2,w3,w242],[w243,w2,w3,w244,w242],[w241,w0,w2,w245,w242],[w240,w241,w246,w3,w242],[w243,w246,w3,w244,w242],[w241,w0,w246,w245,w242],[w247,w0,w246,w5,w242],[w240,w11,w246,w248,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w0,w246,w248,w249,w242],[w243,w0,w246,w248,w242],[w243,w250,w246,w3,w242],[w243,w246,w3,w6,w251],[w243,w0,w246,w34,w251],[w243,w252,w0,w246,w242],[w243,w253,w3,w6,w251],[w243,w253,w0,w34,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 16 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w2,w3,w111,w67,w242,w254],[w255,w2,w3,w111,w44,w242],[w240,w2,w5,w3,w111,w242],[w0,w2,w5,w111,w249,w242],[w0,w2,w5,w245,w111,w242],[w240,w256,w0,w257,w5,w6],[w258,w2,w3,w6,w242],[w258,w0,w2,w34,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 14 [4344719421041931659,3183757440527772]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w0,w246,w259,w6,w67,w242],[w146,w246,w3,w6,w67,w242],[w240,w0,w257,w5,w6,w260],[w255,w0,w257,w2,w245,w6],[w243,w257,w2,w3,w6,w254],[w243,w0,w257,w2,w34,w254],[w243,w0,w257,w2,w6,w261],[w240,w255,w257,w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 4 [13408271029]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w240,w255,w0,w257,w2,w34],[w241,w2,w3,w44,w242,w254],[w2,w3,w244,w67,w242,w254],[w255,w2,w3,w244,w44,w242],[w240,w2,w5,w3,w244,w242],[w240,w11,w2,w5,w244,w242],[w240,w241,w0,w2,w5,w242],[w0,w2,w5,w244,w249,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 18 [17693482907135505803,16211005425803923265,168197846268207]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w243,w0,w2,w5,w244,w242],[w0,w2,w5,w262,w244,w242],[w0,w2,w5,w245,w244,w242],[w243,w246,w2,w3,w6,w242],[w243,w0,w2,w263,w6,w242],[w243,w0,w246,w2,w34,w242],[w264,w265,w0,w2,w5,w242],[w241,w246,w3,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 12 [11286857461429553423,213286847436697500]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w246,w3,w244,w67,w242,w254],[w255,w246,w3,w244,w44,w242],[w240,w246,w5,w3,w244,w242],[w240,w11,w246,w5,w244,w242],[w240,w241,w0,w246,w5,w242],[w0,w246,w5,w244,w249,w242],[w243,w0,w246,w5,w244,w242],[w0,w246,w5,w262,w244,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 14 [11599225416580341643,17888185295655989295,40096]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w0,w246,w5,w245,w244,w242],[w11,w246,w248,w44,w242,w254],[w0,w246,w248,w67,w242,w254],[w255,w0,w246,w248,w44,w242],[w240,w0,w246,w5,w248,w242],[w250,w246,w3,w67,w242,w254],[w255,w250,w246,w3,w44,w242],[w240,w250,w246,w5,w3,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 14 [2256848843543609103,2256572859513020927,3760189941]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w240,w11,w250,w246,w5,w242],[w250,w0,w246,w67,w242,w261],[w250,w0,w246,w5,w249,w242],[w243,w250,w0,w246,w5,w242],[w250,w0,w246,w5,w262,w242],[w266,w250,w0,w246,w5,w242],[w250,w0,w246,w267,w242,w254],[w250,w0,w246,w5,w245,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 8 [2256577887386268959,27632]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w0,w246,w268,w6,w67,w242],[w269,w246,w3,w6,w67,w242],[w243,w240,w0,w246,w34,w242],[w243,w0,w246,w5,w6,w251],[w243,w246,w3,w6,w242],[w243,w0,w246,w263,w6,w242],[w243,w0,w246,w34,w242],[w240,w252,w0,w246,w5,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 12 [2279086598228603183,10662623535328512448]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w240,w0,w246,w270,w5,w242],[w264,w265,w0,w246,w5,w242],[w240,w253,w0,w5,w6,w251],[w243,w240,w253,w0,w34,w242],[w243,w253,w0,w5,w6,w251],[w243,w253,w3,w6,w242],[w243,w253,w0,w34,w242],[w243,w0,w2,w268,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 11 [2277521761765384689,3434306861507]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w243,w269,w2,w3,w6,w242],[w243,w0,w271,w2,w34,w242],[w240,w0,w2,w272,w34,w242],[w273,w2,w3,w6,w242],[w273,w0,w2,w34,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 5 [198991460125596]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ stop_d_5_6) ++ (stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 stop_l_5_6) (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 77 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w2,w5,w3,w111,w44,w242,w254],[w0,w257,w5,w111,w44,w254],[w0,w2,w5,w111,w67,w242,w254],[w255,w0,w2,w5,w111,w44,w242],[w240,w0,w2,w5,w111,w242],[w0,w257,w5,w111,w44,w274],[w275,w0,w2,w5,w111,w242],[w256,w0,w257,w5,w6,w44,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 82 [652987806633555339,18139179609021296427,10055336264182395616,14924745263449617332,17632391108769794505,1349161565243411344,266914032527555601,5556983516545093888,13911983648123064576,64688468467]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w240,w256,w0,w2,w5,w6,w242],[w240,w9,w0,w257,w5,w6,w254],[w9,w0,w2,w5,w245,w6,w242],[w240,w0,w2,w5,w7,w6,w242],[w240,w9,w2,w5,w3,w6,w242],[w240,w9,w0,w2,w5,w34,w242],[w276,w0,w277,w5,w6,w242],[w0,w2,w5,w278,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 29 [13416118832290795281,11743469503522058932,12766598726352313167,7381785555174]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w258,w0,w2,w5,w6,w242],[w276,w2,w5,w3,w6,w242],[w276,w11,w2,w5,w6,w242],[w276,w0,w2,w5,w34,w242],[w0,w246,w5,w259,w6,w44,w242],[w146,w246,w5,w3,w6,w44,w242],[w146,w0,w246,w5,w6,w67,w242],[w146,w0,w2,w5,w245,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 48 [13022228051575663435,11285013085418014388,13021235005157501771,13165084623752179942,1425027221141828854,17699697456828061179,40016]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w240,w0,w2,w5,w259,w6,w242],[w240,w146,w2,w5,w3,w6,w242],[w279,w0,w2,w5,w280,w44,w242],[w281,w282,w2,w5,w44,w242,w283],[w284,w257,w2,w5,w285,w44,w254],[w265,w257,w2,w5,w285,w44,w254],[w240,w0,w257,w2,w5,w285,w254],[w0,w257,w5,w244,w44,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 30 [13939121005819276107,315636899690674,303744716157185]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w240,w0,w257,w246,w5,w6,w254],[w286,w240,w0,w257,w5,w6,w254],[w0,w257,w2,w5,w245,w6,w254],[w243,w0,w257,w2,w5,w6,w254],[w240,w257,w2,w5,w3,w6,w254],[w240,w11,w257,w2,w5,w6,w254],[w240,w83,w0,w257,w5,w6,w254],[w240,w0,w257,w2,w5,w34,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 20 [3400774827984728381,14192565996004295921,3212178274748986143,639]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w240,w0,w257,w2,w5,w6,w261],[w240,w255,w0,w257,w2,w5,w6],[w2,w5,w3,w244,w44,w242,w254],[w11,w2,w5,w244,w44,w242,w254],[w2,w5,w244,w44,w147,w242,w254],[w118,w2,w5,w244,w44,w242,w254],[w241,w0,w2,w5,w44,w242,w254],[w0,w2,w5,w244,w67,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 43 [2880685190525400607,396114397731747211,17631383589047563183,11209197721782132708,5727440817905775151,17698192442765559807,24499]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w103,w0,w2,w5,w244,w242,w254],[w255,w0,w2,w5,w244,w44,w242],[w240,w0,w2,w5,w244,w44,w242],[w240,w0,w2,w5,w244,w242],[w0,w246,w2,w5,w245,w6,w242],[w243,w0,w246,w2,w5,w6,w242],[w240,w246,w2,w5,w3,w6,w242],[w240,w11,w246,w2,w5,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 33 [17320726802415203065,15344063408906537815,18027842235188256335,15274572788741717781,17140261798080863]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w240,w0,w2,w5,w263,w6,w242],[w240,w0,w246,w2,w5,w34,w242],[w265,w0,w2,w5,w244,w44,w242],[w264,w0,w2,w5,w244,w242],[w246,w5,w3,w244,w44,w242,w254],[w11,w246,w5,w244,w44,w242,w254],[w246,w5,w244,w44,w147,w242,w254],[w118,w246,w5,w244,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 42 [3432571758639651903,10605720621534328499,13975654303930192273,17923833089352726303,17323079610689433409,10194705]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w241,w0,w246,w5,w44,w242,w254],[w0,w246,w5,w244,w67,w242,w254],[w103,w0,w246,w5,w244,w242,w254],[w255,w0,w246,w5,w244,w44,w242],[w240,w0,w246,w5,w244,w44,w242],[w240,w0,w246,w5,w244,w242],[w0,w246,w5,w248,w44,w242,w254],[w250,w246,w5,w3,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 48 [17579730026184096799,2735264543633094431,3428719227930910255,17374376321174160126,5043819506208419811,7345706205629994487,356821216184958751]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w11,w250,w246,w5,w44,w242,w254],[w250,w246,w5,w44,w147,w242,w254],[w118,w250,w246,w5,w44,w242,w254],[w250,w0,w246,w5,w67,w242,w254],[w103,w250,w0,w246,w5,w242,w254],[w250,w0,w246,w5,w44,w242,w261],[w255,w250,w0,w246,w5,w44,w242],[w250,w0,w246,w5,w287,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 28 [6886133524020786271,4573393902477706997,17980052582268301200,14479477366176322870,701551]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w250,w0,w246,w5,w44,w242,w288],[w240,w250,w0,w246,w5,w44,w242],[w240,w250,w0,w246,w5,w242,w254],[w240,w250,w0,w246,w5,w242],[w276,w0,w246,w5,w6,w242],[w0,w246,w5,w268,w6,w44,w242],[w0,w246,w5,w6,w44,w289,w242],[w269,w246,w5,w3,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 26 [1226093381413418687,9754520792695227999,9175643439998533816,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w269,w11,w246,w5,w6,w44,w242],[w269,w246,w5,w6,w44,w147,w242],[w118,w269,w246,w5,w6,w44,w242],[w269,w0,w246,w5,w6,w67,w242],[w269,w103,w0,w246,w5,w6,w242],[w0,w246,w5,w245,w6,w242],[w243,w240,w0,w246,w5,w6,w242],[w243,w0,w246,w5,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 38 [8013584382633662063,8037948670861671301,9842327300536502199,10951003888403057263,164219036]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w240,w246,w5,w3,w6,w242],[w240,w11,w246,w5,w6,w242],[w240,w0,w246,w5,w263,w6,w242],[w240,w0,w246,w5,w34,w242],[w240,w90,w0,w246,w5,w242],[w290,w0,w246,w5,w6,w242],[w264,w0,w246,w5,w6,w242],[w32,w0,w246,w5,w244,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 62 [13260002751954848904,9833043739923914368,9907786618334091887,1237548683387309848,1436999612031349224,1268206128042426265,266540]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w265,w0,w246,w5,w244,w44,w242],[w264,w0,w246,w5,w244,w242],[w253,w0,w5,w245,w6,w242],[w243,w240,w253,w0,w5,w6,w242],[w243,w253,w0,w5,w6,w242],[w240,w253,w5,w3,w6,w242],[w240,w11,w253,w5,w6,w242],[w240,w253,w0,w5,w34,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 79 [1439341256025796356,1242731339253223743,5699454555066071473,9195092307602081713,10191514229987095035,9843915001180429448,9273988190397986956,14335494305467796254,1685820917752]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w240,w0,w277,w5,w6,w242],[w118,w240,w269,w2,w5,w6,w242],[w291,w240,w269,w2,w5,w6,w242],[w269,w0,w2,w5,w245,w6,w242],[w243,w269,w0,w2,w5,w6,w242],[w240,w0,w2,w5,w268,w6,w242],[w240,w269,w2,w5,w3,w6,w242],[w240,w269,w11,w2,w5,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 16 [17351665134226377608,4062953657572582]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w240,w0,w2,w5,w6,w260,w242],[w240,w0,w2,w5,w292,w242],[w243,w0,w271,w2,w5,w6,w242],[w240,w11,w271,w2,w5,w6,w242],[w240,w0,w2,w5,w272,w6,w242],[w240,w0,w271,w2,w5,w34,w242],[w240,w11,w2,w5,w6,w293,w242],[w281,w294,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 23 [17371709838248237995,13726844537237752672,934213798283756727]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w284,w2,w295,w5,w285,w44,w242],[w265,w2,w295,w5,w285,w44,w242],[w290,w0,w2,w295,w5,w285,w242],[w290,w0,w2,w5,w285,w242],[w290,w0,w257,w2,w5,w6,w296],[w0,w2,w5,w297,w6,w242],[w273,w0,w2,w5,w6,w242],[w290,w2,w5,w3,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 36 [9562470831857846679,5425702820861674680,13279861619498653944,9366061154180]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w290,w11,w2,w5,w6,w242],[w290,w0,w2,w5,w34,w242],[w298,w265,w2,w5,w285,w44,w242],[w299,w0,w257,w2,w5,w285,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 77) (nx := stop_x_5) (decHints stop_P 16 [13040371700455486648,3035611269368]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)) ++ ((stop_d_6_13 ++ stop_d_6_14) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)) (LevelN_append (LevelN_append stop_l_6_13 stop_l_6_14) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 140 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w2,w5,w111,w44,w242,w254],[w0,w257,w5,w111,w44,w242],[w0,w2,w5,w111,w44,w242,w274],[w256,w0,w2,w5,w6,w44,w242,w254],[w9,w0,w257,w5,w6,w44,w254],[w240,w9,w0,w2,w5,w6,w242,w254],[w240,w9,w0,w2,w5,w6,w242],[w9,w0,w295,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 241 [17501093731572805135,3400627228529262736,8318993141434335929,724818624252809939,12819309402301079078,2306002369877359551,13474775585307195326,3705140945025547161,2314866766070903667,12401443011909076775,1355914440888824171,18016157936458484525,70657511785738321,2233991026282070155,18139179609020695477,10055336264182395616,17378120050414697284,13021228954880905121,3398822499264954866,3105811466007134897,3146656778375887932,4365108143621689131,13524311752158425010,1989280]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w240,w10,w0,w2,w5,w6,w242],[w0,w246,w5,w6,w72,w44,w242],[w269,w0,w2,w5,w72,w44,w242],[w240,w0,w2,w5,w6,w72,w242],[w0,w277,w5,w6,w72,w44,w242],[w276,w0,w2,w5,w6,w72,w242],[w281,w2,w5,w6,w44,w242,w300],[w0,w277,w5,w6,w44,w242,w300]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 258 [3101585447307656523,4328306739305581355,840813082411995403,4922351909161633853,15354250257424796939,13496474118739966084,12784442925943292224,807048893335450433,12953254362845746243,4326617911991253120,1241933697125519659,7727635730595561788,4774181790774543437,1244883234799829314,7713324762878235028,12954239020035033963,4328306945564610836,7740348639130928065,13770021543884599473,16247605030376119832,1204625700786975537,5861072849720316993,2240462857086189931,278]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w277,w5,w6,w44,w242],[w269,w0,w2,w5,w44,w242,w300],[w276,w0,w2,w5,w6,w242,w300],[w276,w0,w2,w5,w6,w242],[w0,w301,w5,w6,w44,w242,w302],[w0,w301,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 214 [2440984609983189474,6773951629766230270,13166892637424927795,7740352145160384694,14318826343069980337,797338030027382039,13913342264218516497,2168114981737933842,17730472911592762955,12952656778205547427,13020105193766899988,13912946035200303856,14317720323987936435,9156876601873645843,12817696513593195541,1223572753340676537,5861920573185391428,13239370947380659355,18110657823244169151,2441157687899803572,13518041494218670334,5112832]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w146,w0,w246,w5,w6,w44,w242],[w240,w146,w0,w2,w5,w6,w242],[w303,w279,w0,w2,w5,w6,w44,w242],[w146,w303,w0,w2,w5,w280,w44,w242],[w146,w303,w0,w2,w5,w44,w242,w283],[w146,w281,w0,w2,w5,w44,w242,w283],[w146,w281,w2,w5,w44,w242,w283],[w240,w304,w0,w2,w5,w6,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 111 [18146409942767303675,18104677191894388661,1450083987324921072,3104304716570162420,16938796084522336075,12894897600022387377,17415722957445730603,12983950002207351746,4256940783818457395,4268061503257537387,12662770958788029291,1034619669]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w240,w304,w0,w2,w5,w6,w242],[w304,w0,w246,w5,w6,w44,w254],[w240,w304,w0,w2,w5,w6,w254],[w253,w304,w5,w6,w44,w242,w254],[w240,w304,w2,w5,w6,w242,w254],[w305,w0,w246,w5,w6,w44,w242],[w305,w240,w0,w2,w5,w6,w242],[w305,w0,w246,w5,w6,w44,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 200 [5457284450315094827,3146656778810407723,804803002850094012,4376420290634263484,3315565077381255088,5570249857866500895,15181946311847447483,14415471738096759475,4674474594068443139,13483497019226888980,840936260162402234,1851431419506530993,13113246242895429662,1133710544309910303,15077505855295060891,1491055483998157236,16216364609125134635,3142310862710420147,18089591774251133713,15110128381754145723,1902964226948]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w305,w240,w0,w2,w5,w6,w254],[w269,w303,w0,w2,w5,w6,w44,w242],[w240,w303,w0,w2,w5,w6,w242],[w253,w303,w5,w6,w44,w242,w254],[w240,w303,w2,w5,w6,w242,w254],[w306,w0,w257,w5,w6,w44,w254],[w240,w0,w257,w2,w5,w6,w242,w254],[w240,w0,w257,w2,w5,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 200 [13279755257060856497,4331920450255567796,3164987311988520524,840777925366844203,10308937187499445163,1732525947421985566,6907933881995953,9836323510038823040,9330201600407376257,1923249294156017931,12686552189877360670,10055311643094221832,1244188164099177339,14176973947412421305,13604191188158690494,14685880702976701114,13892122437125586619,12356818183247567539,13594979326581533611,735188859948]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w257,w2,w5,w285,w44,w254],[w0,w257,w246,w5,w6,w44,w254],[w240,w0,w257,w2,w5,w6,w254],[w307,w2,w5,w6,w44,w242,w254],[w308,w2,w5,w6,w44,w242,w254],[w306,w240,w0,w2,w5,w6,w242],[w306,w0,w307,w2,w5,w6,w44,w254],[w306,w307,w2,w5,w6,w44,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 207 [15275153904703120624,10026402840451346719,17599657726139449408,10086673039869681408,13093570366116274059,11817465144913379336,12379394756160274059,13604474179951703087,12332543804619944626,18353245808636137899,3239761514539717090,12733940230739325791,1297599653912514567,7113043154793760897,3142159118939578464,798458176159685041,12961654507043492529,12761707775997450681,4280020610816590106,13238534175004667914,1185019920391]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w306,w308,w2,w5,w6,w44,w254],[w306,w0,w246,w5,w6,w44,w254],[w306,w240,w0,w2,w5,w6,w254],[w0,w2,w5,w244,w44,w242,w254],[w240,w0,w246,w2,w5,w6,w242,w254],[w240,w0,w246,w2,w5,w6,w242],[w0,w2,w5,w244,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 205 [412000994394637744,16211551288279216384,12983323261415240772,2170366869453947880,13380611876156308459,1851309377295817401,31355809504908785,2314863535756271632,6295756239084470304,1808509989906046801,16968465052601513977,13741818030725398193,8009364684475642548,13740687731182318259,12350823740189132528,14108283413189049356,13743506922079853239,3208808898089627930,137772055100543458,2164512913657094686,403886764521]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w0,w246,w5,w244,w44,w242,w254],[w250,w0,w246,w5,w44,w242,w254],[w309,w0,w246,w5,w6,w44,w254],[w0,w246,w5,w6,w44,w242,w300],[w269,w0,w246,w5,w6,w44,w242],[w240,w0,w246,w5,w6,w242,w254],[w240,w0,w246,w5,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 278 [61072919121820015,1459167112223530497,2048945765148457599,1981462415509885185,2179817845167295855,5548706313848421759,6246299787456889824,18212446665346881983,4912881493389315962,10066093690259766155,9273398791762590478,1459466107939916564,12773361180786038596,18091252110891620635,4706695871058868992,11164699731686432699,4689618026787773887,827327507067781396,797436991675399048,9361609997889810193,13236273612448694552,2085394756988221370,12326821860844798671,17887436493273369515,797606673042377548,13967617013405044651,1643559512028477682,8473597261426476]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w246,w295,w5,w6,w44,w242],[w0,w246,w5,w6,w244,w44,w242],[w0,w246,w5,w244,w44,w242],[w250,w0,w246,w5,w44,w242],[w0,w246,w5,w6,w44,w242,w283],[w0,w2,w5,w6,w310,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 198 [18095473839707454242,10428537631531984162,12975226652761764511,5774780487579728719,1845272010870563454,17574486251736390393,4477105926600343932,14924526609067175460,16806961303322484889,2203356560262971393,11212659068099240416,152560260752281620,295466354979062018,810783976480309312,2314888554205393080,10511829332790471440,17644073328049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w311,w240,w0,w2,w5,w6,w242],[w253,w5,w3,w6,w44,w242,w254],[w11,w253,w5,w6,w44,w242,w254],[w253,w5,w6,w44,w147,w242,w254],[w118,w253,w5,w6,w44,w242,w254],[w253,w0,w5,w34,w44,w242,w254],[w253,w0,w5,w6,w44,w67,w242,w254],[w253,w0,w5,w6,w67,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 257 [9330802091172100017,17994158748968292545,14449811891259932471,13168727680893880008,13168719580576659648,14087244175739125984,13168728448169328824,16553080487493558453,7812769171676615106,12824878914845837000,9273448243419053947,827267443766376459,53232902888009758,6557253200859892571,2285855122542975867,16698097805372667837,4950013578091155953,4700369432689018132,1734286184138173572,13937534102740787564,13170126984410059030,1255403439153135847,9822850819361893484,14538438301784246380,14540022896697838022,7850329343622159494,7820158284189178732,2203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w103,w253,w0,w5,w6,w242,w254],[w240,w253,w0,w5,w6,w242,w254],[w240,w253,w0,w5,w6,w242],[w312,w2,w5,w6,w44,w242,w254],[w281,w2,w5,w6,w44,w242,w254],[w240,w0,w2,w5,w6,w242,w283],[w0,w277,w5,w6,w44,w242,w254],[w240,w0,w2,w5,w6,w242,w300]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 276 [9779714786459105208,11207354029836114796,13238501995107121128,15126442281346250880,1765710881587167415,15037716870024388993,3207583191196990339,795988672967814161,16942174475033591531,850322555063188971,14922689533958623549,11177399573585603613,11182967131065049782,12757438120949559595,17410970036306229168,8869866439005749016,1246115877069468641,1202763128993717115,899627771573120124,34634069570591505,9818308991174987265,17400661639680001301,1707282657493979386,13911813935713008783,12820360533734265543,33088714079262]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w276,w0,w2,w5,w6,w242,w254],[w240,w269,w0,w2,w5,w6,w242],[w291,w240,w2,w5,w6,w242,w254],[w286,w240,w0,w2,w5,w6,w242,w254],[w291,w240,w0,w2,w5,w6,w242],[w286,w240,w0,w2,w5,w6,w242],[w240,w0,w271,w2,w5,w6,w242],[w240,w0,w2,w5,w6,w293,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 244 [1283825791159241501,1351373531177815003,8940420605292441900,17073510659596489067,12789126805411656863,13915544140901329680,16221399686060052673,13884905244170719409,9866273028405332878,830926276002515835,2159407075477287096,3110839088425053169,14175163026229628491,8952112753927304368,12733004542569553451,13021235302674772148,6986414207213548722,12754790016854199371,13022609882865976260,1093331596665468090,16976649065384817846,2440805498697239467,17924522988916622017,12907843250916368925,18064240143607513290,1230812624076947997,1346940579622732092,14394044345176821937,16669798672]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w313,w240,w0,w2,w5,w6,w242],[w314,w240,w0,w2,w5,w6,w242],[w305,w307,w2,w5,w6,w44,w242],[w305,w281,w2,w5,w6,w44,w242],[w0,w2,w295,w5,w285,w44,w242],[w290,w0,w257,w2,w295,w5,w6,w242],[w290,w0,w257,w2,w5,w6,w242],[w290,w0,w2,w295,w5,w6,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 231 [1923576981380338865,1246196322467059215,1259904747463307595,1923576973023188145,1246196322467059215,2450024248351112123,1154246114290962843,1289044764069662363,3544614705101380507,16092806382066178971,8224136528844945185,2157762369220924530,2186216666522581394,13343200453349519849,13613142848418004670,11045935270248701884,11225672509871144171,3183087958210300312,13590082028138576569,13373875235270147116,12358081444479809677,9274240990262114571,13452448627658110987,142652592]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w290,w0,w2,w5,w6,w242],[w298,w0,w2,w5,w285,w44,w242],[w308,w0,w257,w5,w6,w44,w242],[w284,w0,w257,w2,w5,w285,w44,w242],[w0,w257,w2,w5,w285,w315,w44,w242],[w316,w0,w257,w2,w5,w285,w44,w242],[w265,w0,w257,w2,w5,w285,w44,w242],[w0,w2,w5,w6,w44,w317,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 187 [1102138080700746571,5444044767493234166,13378870183962889004,17635570432680367280,5407498289464209949,11437431795625970443,224602500124817899,3218854975575868104,1473210510708222764,5919823381124292247,166362230447613173,13545455169350803024,1134824788933147643,8583945564595560960,14119435133307089522,3593757208555562227,2842335360454903618,4545009400504321831,12761853872385012669,325798573243]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w312,w2,w5,w6,w44,w242,w300],[w312,w0,w2,w5,w44,w49,w242,w283],[w0,w277,w5,w6,w44,w242,w283],[w276,w0,w2,w5,w6,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 96 [2670056850417234795,1239359273724228065,5095466398294750001,4684308890302629073,18018894083353451,12789215150212878736,1246115864134144276,12766597924679827723,404107630262]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ stop_d_7_15))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 stop_l_7_15))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 118 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w10,w9,w0,w5,w6,w44,w242],[w9,w0,w2,w5,w111,w44,w242],[w0,w2,w5,w111,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 147 [12294948074611942634,7306630969051017698,8599467220883597158,2193781189748211287,13220224493915611762,2315451444333716001,16674132070670168098,12402476517385313889,7054710703492554910,7121913373469879468,16686112489567481901,135900378813819585,194028517679]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w318,w0,w2,w5,w6,w44,w242],[w0,w2,w5,w6,w44,w242,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 173 [16310337055284405794,14000649050956545201,4105350859883393572,6224504658987954658,3833651936849037542,170575910859433267,3914559789064320544,4656728740777342518,144680345676152992,3026911676833333282,3816030284357503490,5696124304748008271,122407062981364483,527166406364502788,35782875]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w309,w0,w2,w5,w6,w44,w242],[w320,w0,w2,w5,w6,w44,w242],[w9,w0,w2,w5,w6,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 241 [3220674422513739298,2427917261318857243,7053202361701012187,3525790744260961878,16149400152985252691,2495170264136958118,121820390871731376,5827391492859412556,4969194431322980362,7112932268448900175,144680345676422665,3838460732586861058,16160315503414670651,571957594530462513,3099655280480223680,12695366286903870128,27781798518849635,5344119229808324102,13871047454699489274,3156227074251229181,106120036166605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w9,w0,w257,w5,w6,w44,w242],[w321,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 136 [8224228100131400362,279946801167005479,6896523626293621730,1081070600433901173,2172836356527620106,360356515574938282,14636175567952013056,5497806745221866066,2491294481650951362,12962806349363817906,713220353083478499,1577183518]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w2,w5,w6,w44,w242,w322],[w311,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 151 [13068139443376168962,409837854073925909,2314885530984516158,155939474130477088,6870627804205412698,12739326588740802041,16185463029943552773,12743865339735638450,2027222033473002245,2603558645117824178,2171737303317355298,2180838562128387035,10511575656345502185,385054]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w323,w2,w5,w6,w44,w242],[w10,w0,w2,w5,w6,w44,w242,w254],[w0,w2,w5,w6,w72,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 273 [5934336945271382016,13339199569996693339,721174076231554485,914230878719902250,17355467445703589915,2314885522456051739,17455758787706101792,2590202358170645795,10502143612815556501,3476809723083245280,6557247310926644656,432526579963568642,3316338566636002059,17771000306103132674,834419883798213993,3510004088042197177,4697645163364955702,5136162897201923075,7386209845593060119,3467511245617437489,1959541046848270641,17378067163364045891,112231547933040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w303,w0,w2,w5,w6,w72,w44,w242],[w0,w2,w5,w6,w72,w44,w242,w300],[w0,w2,w5,w6,w44,w242,w300]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 250 [13164224481502640945,1946031897217806513,12804212355399617307,3906363286688413890,265769223540902707,7530875144630416307,3508307593757145286,4877735995068821555,5136290440550761523,3940949731958666007,3544667291741421811,13913606146800824638,3389860543328763672,3711233498535046966,795787142907501835,11404033736493637435,4200242489187083250,13127820250533094132,7738012189624066806,4855714638549152203,2099508950078866205,1284048290053954833,230624713542278619]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w324,w0,w2,w5,w6,w44,w242],[w0,w2,w5,w6,w44,w242,w302],[w146,w0,w2,w5,w6,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 272 [11791306745634206563,12955505057117025059,3787313651106853681,10247183655733812019,11192840696181437583,17622439326843461427,3712670271821282120,11192840696177571151,5256608622874808187,4567886318576056035,13129741804133303284,15448584958703466994,3595004800812718949,5354304783011169092,17488660719451392578,1268682429811670851,17995453116443237275,4734202624553993027,15792851831975320372,208988537665714673,7112932157120536676,2191176367851585579,17649963462234628787,1255144792641718087,12906050930569582751,12966192884648885041,102]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w146,w303,w0,w2,w5,w6,w44,w242],[w146,w0,w2,w5,w44,w242,w283],[w305,w304,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 191 [2447150298102498806,1181579362012903046,12835014806490018742,1953211492332663222,2189346894942776251,3611670552476279475,4499344189929206303,15568722601000359603,4039470220689542973,17381659343686762737,15243995559192448128,3548235983467919032,17392681923407461423,10199926383077769000,15090310082393378155,1287428137299045144,17753718185482132445,7929043776419980953,12912833826367987755,3593920585532043963,385054]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w325,w0,w2,w5,w6,w44,w242],[w303,w304,w0,w2,w5,w6,w44],[w304,w0,w2,w5,w6,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 185 [2678711464254153250,2428040923908852514,3038278478272303835,3906403620515880480,3525790744176531094,16182439643212756309,359731630157725864,3166938599595884390,3151159832031769395,3466646977876722147,420470839369183280,3126451872002536990,1222082696723849910,1151804473541857523,3099007621438439361,15272475654759362747,394031]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w304,w0,w2,w5,w6,w44,w254],[w304,w2,w5,w6,w44,w242,w254],[w304,w0,w2,w5,w6,w44,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 189 [6944656569363990118,459469817722724448,217023462044994022,6582856088306823211,12758464352381636403,13501290352992238514,1098323189584046891,16167180895650803201,1221338680392871999,76327663692746539,1373872425236798238,13775136875711946771,8575704716337983760,342750417925070592,554038471541083212,6917562263695735552,11959976464748512099,3850823585455824892,3480081071008121600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w305,w0,w2,w5,w6,w44,w242,w254],[w305,w0,w2,w5,w6,w44,w254],[w303,w0,w2,w5,w6,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 186 [3906340967141491168,7351671978155795126,3391310649509283280,1741656317192679453,12806933567235537329,4544901343577092795,13780568784020135535,3595479794934574691,1323877674911513374,13525210438500201905,16393410694708149234,3318641840287300533,13853917101808425992,828864770525375240,52003290890703247,3351716842893542912,805007382629845771,6932711877737756239,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w303,w2,w5,w6,w44,w242,w254],[w0,w257,w2,w5,w6,w44,w242,w254],[w0,w257,w2,w5,w6,w44,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 234 [5035135403480642528,17398796811271273994,17850145728622972696,13208918571368964212,12817277601618956055,418840672990225655,12685739439269609572,233976081922481669,6582855291888206896,11673909879407641604,10082729223227548834,321004911059135824,6903064719386528972,17295611775264229110,17103525614364935328,14755407341825418379,4650820593525923340,1034644894549016943,306319579012942000,5350456698434535492,17135223808759515322,17117036413260188811,129686215058669]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w306,w0,w2,w5,w6,w44,w242,w254],[w306,w0,w2,w5,w6,w44,w254],[w0,w246,w2,w5,w6,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 280 [2110375271009024,193790036859273371,13383090744693760032,68386187542771641,700789242039246880,8390280914274683057,284144116643664132,5113186701991174160,4629853286370848518,741476163393357744,6049940958038503492,17706640437280892043,4629853286397148073,10036905794125971520,6049811541825115124,13309613649115970443,8868056022676427769,15114573222728959599,126131842275346391,193792240916135744,4629771490061975616,7998393277516628032,2036124286244372485,15671842687232886044,1601468606938519]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w246,w2,w5,w6,w44,w242],[w0,w246,w5,w6,w44,w242,w254],[w0,w246,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 261 [16510832038931219106,3220603827055566403,2985677790470939173,15790228519752768286,5918383169020756642,10530139554581725730,16797874539326472738,4689441402047393281,13974682277586471803,17366372865649303312,5694714304910016678,1279385426156122112,1279393654511034820,1459237752913641925,10930255036434107007,1510913389974617469,2645849551078890607,15658821638505488837,2676581643912779735,2965951854204681583,13962597302882029600,668741685655750993,40751877743]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w311,w0,w2,w5,w6,w44,w242,w254],[w253,w0,w5,w6,w44,w242,w254],[w0,w2,w5,w6,w44,w242,w254,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 231 [126241647322591408,17017696613242503940,34634069643909888,6378245237407624705,8005070380121081937,818278663999865103,13092496327788838783,17705251821902850800,6862090852248170818,14698552383662453828,13937666340517771192,5135308014068722710,17370051674683545524,11527241557917954513,8897728147359488784,1204229867193762563,8390345121268122015,11173830466551758912,12977970063718682908,15931395744768203585,16391714147725835025,12804687447834958657,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w0,w2,w5,w6,w44,w242,w254,w300],[w269,w0,w2,w5,w6,w44,w242,w254],[w269,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 249 [1202796665509070859,3335618193134317835,7748514920283356944,1455862528164874257,17374061754015892015,4521352140765080490,4679526162354281294,450407371107471809,18311426357140069171,8004097339273974753,1255168338124942923,3405902395982746639,3727557594317725461,11827608434777014707,4679592916286514340,17667580742730042219,4907601659538043361,4680382629633176419,17528907085220888819,17528945426055438305,1099861561380562165,3416896159265538884,3761688828082602229,1017551088792066292]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w240,w0,w2,w5,w6,w242,w254],[w240,w0,w2,w5,w6,w242],[w0,w326,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 239 [936414191970680204,8940063341246409707,12735915705018093947,1711562337752760510,16353102372489392305,16196456320184180491,17372458979157940161,14335326529992518502,11527243341463756465,16195244292498526400,17400833710277856272,16356861759767167402,16999730691125018109,14253695972677829583,13742804547594608599,12966197012839834110,16195894186275450748,4605782705111480257,10339309233536814768,6207682302754562606,6557406629350233445,3220674422513737728,2967223559113781787,2675879395568311074,3612453023254731566,16182439643212756309,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w2,w5,w6,w327,w44,w242],[w305,w0,w257,w2,w5,w6,w44,w242],[w305,w306,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 259 [7162468793631258166,3898767927883908662,1106596014031334303,3619260355876959920,12758714421714727610,4278204905752490805,3128794457377027019,17525307931578776415,11474523014997140409,1959967650911826747,2451090350863749419,1113897388623966138,412461137191859632,16094675395299138308,12737854166501012352,12703250678715191305,14263709651299577867,2449959228329553935,12295143651208227489,1709521878531133984,459381109277343769,12703250476921035520,4467858591914242059,269543857]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w305,w0,w2,w5,w6,w44,w242,w283],[w328,w0,w2,w5,w6,w44,w242],[w303,w0,w2,w5,w6,w280,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 209 [3682655015866429440,4013687146282169151,12804687447818181476,7160779497563961777,72340113004106595,230135553534407003,3036328554523197443,2460421913950954043,15790097628628366027,2317711284519445138,2202792054543754162,2202788663328121312,13970283716591752928,17324505209937003716,13488011758578434130,14103268729936022371,4251413838782020485,13174949421337295725,7682]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w303,w0,w2,w5,w280,w44,w242],[w303,w329,w0,w2,w5,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 131 [414331563237654272,490892827534930864,809253050052032590,3314852463617555247,14251742573170253917,10096513774524324997,4613027112847961453,6629304986036629504,2175239088171831296,4265950854977892832,818588334033863603,6668951657340678323,403823970396]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w303,w0,w257,w2,w5,w6,w44],[w306,w303,w0,w2,w5,w6,w44],[w303,w0,w2,w5,w6,w44,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 176 [11575060972947112960,468619806783160800,13098092451975792302,15399730935846651333,3315690426807221766,13899152727133388859,136152274883167691,17293999178240624222,13393854885304459396,4277439936989201653,11387023700560665374,9580775866582907707,4620195709991635023,16483204782647936880,3458899783011998464,13115327377145447875,9639325762932718432,12682189343185815644,12999374546]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w257,w2,w295,w5,w6,w44,w242],[w0,w2,w295,w5,w6,w44,w242],[w298,w0,w257,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 282 [11048774799880204834,2676587726398029888,2317428718964682562,2315573972102162978,17977509797536669266,4624733510664759692,17344820273184317216,10307492582104456084,2450058527883457974,5931885307237616511,13597776859987329602,16436815607790867696,7561752396864393650,11591028281578213260,6072423449782278980,386193905463654735,12835424758174618697,8207012830183040037,18115149474148367,10759938704080511658,17448393159812864777,196796239863262976,17306860716003842853,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w298,w0,w2,w5,w6,w44,w242],[w306,w0,w257,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 175 [14553042868373185250,7040927450014725734,7234646715593307867,14552927162889577990,434146565991610086,2318142774189380178,6674100809137517360,229716773941816251,2443829463139201712,12259406362709205586,17294360361082101290,16318637630732370162,5765704249199012513,8061349888]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w0,w257,w2,w5,w285,w44,w242],[w306,w0,w307,w2,w5,w6,w44,w242],[w0,w307,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 242 [16656320139345195554,18085840157894721105,2482169490321703401,2963968576627810898,8227639113064282402,16789424911051878958,7328019866099662449,10561569100638868002,15463698857583106,2204295669121100450,3337204844727018416,815753737214755760,833697774245885503,2362971126726592859,4542948202889585586,3331286292999061382,10718439895954471195,5931804362404462811,13042990299360207794,7203014282755531763,4268163771962638229,163548063546121]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w306,w308,w0,w2,w5,w6,w44,w242],[w308,w0,w2,w5,w6,w44,w242],[w312,w0,w2,w5,w6,w44,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 235 [4175648685568538034,3148739833333174866,16821251502208852512,6581203814046128897,9152129190093407984,17783415487915549185,13143252053943281272,7350115824657947489,17753794883939772074,2739991220171892344,4175605589883430181,3121895561267359776,16358614194414376847,8575751695882007297,3801514944633114416,1947723194133335116,1093866800497242139,3625175831853216536,3607201985011442047,2958286491755995663,3696253853124595187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w312,w0,w2,w5,w6,w44,w242],[w0,w2,w5,w6,w44,w242,w283,w300],[w330,w0,w2,w5,w6,w44,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 208 [1111463485174587878,7261575431743825506,6948410350034073115,3342250634041734683,16365618591312080483,17524040219395013553,13486909735994340128,13487079522329300779,11462641245141822251,1179451875719711540,1038996107398156767,1388025038269803281,1709029273765876756,7269866557855699421,4554101530877718579,3941849534127373107,3542346309939985203,16623654499777449999,12806850932903424272,210107]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w281,w0,w2,w5,w6,w44,w242,w283],[w281,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 179 [1975846160963170369,17848242183571033503,7147242411544489842,14119824279310409117,4262922262057890577,11351842507223440734,11474004114349995823,17344267267293247693,12843038782628541537,1962646522270944432,4266249928190041915,8282321129588853531,223827254310591372,836888674283762611,807053805294924723,16407351427934662835,11329711838193400626,9932909557443703611,4268065747860314269,8284590521578107827]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ ((stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)) ++ ((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ stop_d_8_13)))) ++ (((stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16)) ++ ((stop_d_8_17 ++ stop_d_8_18) ++ (stop_d_8_19 ++ stop_d_8_20))) ++ ((stop_d_8_21 ++ (stop_d_8_22 ++ stop_d_8_23)) ++ ((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ stop_d_8_27)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6))) (LevelN_append (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)) (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 stop_l_8_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16)) (LevelN_append (LevelN_append stop_l_8_17 stop_l_8_18) (LevelN_append stop_l_8_19 stop_l_8_20))) (LevelN_append (LevelN_append stop_l_8_21 (LevelN_append stop_l_8_22 stop_l_8_23)) (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 stop_l_8_27)))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 78 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w9,w0,w2,w5,w6,w44,w242],[w10,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 137 [12893186423756222954,12819376456320097148,3399570024136757681,4514927960350396160,17302492349081701903,14371525867336238673,11667935924852651901,11468468526280216350,11363174696099498837,17316607592126951071,16924803123406631425,18347543829628333906,17833667409760684521,3428790693770262402,714366304317353736]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w2,w5,w6,w72,w44,w242],[w146,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 165 [16265553606888731111,3967513986489626865,16691452245986834191,8621990914097787313,3522301793372858279,12806243735793741259,3810528035239342321,13190886024466075611,4559880479158783037,12067129236200158403,1111280460882147239,15808121840612389115,5507254435831123755,8415837581393525519,13906006706208437790,10316445894044487195,9101613559665168232,13903088919494138654,13903369527559392795,17487725564864109358,143600520]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w304,w0,w2,w5,w6,w44,w242],[w0,w2,w5,w6,w44,w242,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 215 [17339034499854218230,14698900428671463429,13668454782447923632,12894046715085126130,18189985869389824783,18171790724427036412,6560389007550463765,16153010742778070448,12749623198976244785,3116384499915296706,5904267463956354032,2252294507243061060,14050881123421312246,17807164701868814687,13637396853618581314,5561914706187174628,3890934031434776383,17508378172917957727,15839665476314447178,14686743961760874955,5466205228931734705,1964483433942926589,13857319805807423599,15978733814534819806,6878685342841360351,52060566264]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w305,w0,w2,w5,w6,w44,w242],[w303,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 213 [13432649929079960566,940514347362711541,1962178968701482699,15792897897541057974,15446051182539305775,17489225808715014352,17523422544997447332,12923938240382000577,8010677737380577525,950506719748224434,11885894475652664619,11885761993248813747,1084193435553517355,17514440700065352197,8006006721748201520,8571393253822990326,6849235980989242139,12948126774165464317,17560132111601639171,15419585586377150371,16560913896340129359,4252436240679320320,17559700904795374512,2446315769239375664,220448723227964175,5709392195231019791,454817314219126534]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w257,w2,w5,w6,w44,w242],[w306,w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 174 [13184991428956062450,16726177609259045106,4542173728033859409,11623694358002258686,13243773271274380466,2427917281108193137,5669391160159435227,3359877936926599199,2258405138236088655,6349895189575074296,17361949877355381232,15563454131645905791,6481403298601112826,18004020987608923317,10517399012837487130,17334828971109283102,18080429612490448883,2258405206955059732,10518472528745566713,2562895006736133]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w2,w5,w6,w44,w242,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 86 [2169482809003528679,18291158179000729423,9216329043299164115,647128529052366590,8133983729054807727,2004367579819768494,1143225809160342798,18210548152146131165,13623337181670870992,1953238899185938865,15842946598234479948,8356217847154997055,3611]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 11 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w5,w6,w44,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 11) (nx := stop_x_9) (decHints stop_P 44 [3394375788185431567,17364207938479784697,8798816215273437247,13425506062796828090,140101634514599404,517688347]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3689351034380678642
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 7) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127334__k13

theorem PEqualNP.Outside.V_meta_127334__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689351034380678642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689351034380678642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127334__k13.upper, PEqualNP.Outside.V_meta_127334__k13.lower⟩
