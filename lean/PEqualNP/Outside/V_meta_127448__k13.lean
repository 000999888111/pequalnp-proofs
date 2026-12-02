import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127448__k13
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xff000000ff00,0xaaaaaaaa00000000,0xaa00aa00aa00aa,0xaaffaa00aaffaa,0xc0c0c0c0c0c0c0c0,0x8888888888888888,0x4444444444444444,0xffaaffaaffaaffaa,0xff000000ff000000,0xaa00aa00aa00aa00,0xaaaaaaaa,0xfcfcfcfcfcfcfcfc,0xa0a0a0a0a0a0a0a,0x4c4c4c4c4c4c4c4c,0xeaeaeaeaeaeaeaea,0xffaaaaaaff000000],[0xeeeeeeeeeeeeeeee,0xf0f0fff0f0f0fff0,0xaaaa00aaaaaa00aa,0xc0c0c0c0c0c0c0c,0xccccffccccccffcc,0xffaaffaaff00ff00,0xffff00aaffff00aa,0xaaaaffaaaaaaffaa,0xffccffccffccffcc,0xcccc00cccccc00cc,0xaa88aa88aa88aa88,0xffffaaaaffff0000,0x5050505050505050,0xff44ff44ff44ff44,0xc8c8c8c8c8c8c8c8,0xaaaaffaa0000ff00],[0xcc00cc00cc00cc,0xffffff00ffffff00,0xfafafafafafafafa,0xafafafaf00000000,0xffaaffaa00000000,0x4444554444445544,0xcceecceecceeccee,0xffc0ffc0ffc0ffc0,0xf8f8f8f8f8f8f8f8,0xa000a000a000a,0xeeeeeeee00000000,0xa8a8a8a8a8a8a8a8,0xfff0fff0fff0fff0,0xffaa0000ffaa,0x2a2a2a2a2a2a2a2a,0xe0e0e0e0e0e0e0e],[0xff88ff88ff88ff88,0xaaaa0000aaaa,0xf0f000f0f0f000f0,0x8888aa888888aa88,0x5555555500000000,0x5500550055005500,0xf0f0f0f00000000,0x5544554455445544,0xee00ee00ee00ee,0xeaeaeaea00000000,0x5a5a5a5a5a5a5a5a,0xaaffaa00000000,0xaa0aaa0aaa0aaa0a,0x55550000ffff0000,0xeeeeeeeecccccccc,0xff550000ff550000],[0xc0c0ffc0c0c0ffc0,0xffffaaaaffffaaaa,0xc0e0c0e0c0e0c0e,0xecececececececec,0xa0a0a0aaaaaaaaa,0xc0eac0eac0eac0ea,0x8a8a8a8a8a8a8a8a,0xaeaeaeaeaeaeaeae,0xaaaaffaa00000000,0xaaeeaaeeaaeeaaee,0xe8e8e8e8e8e8e8e8,0x8888ff888888ff88,0xa0a0a0a00000000,0xea00ea00ea00ea,0xffaa00aaffaa00aa,0xcacacacacacacaca],[0xffa0ffa0ffa0ffa0,0xaa00aa00000000,0xcccccccc00000000,0xa0a0a0a0a0a0a0a0,0xe0e0e0e0e0e0e0e0,0xff55ff55ff00ff00,0x4444ff444444ff44,0xeeeeeeee44444444,0xff88ff88ff00ff00,0xaa88aa88aa00aa00,0xffaa0000ff00,0x88008800880088,0xfcfcfcfc00000000,0xcc44cc44cc44cc44,0x55aa55aa55aa55aa,0xff0aff0aff0aff0a],[0x4c4cff4c4c4cff4c,0xff00aa00ff000000,0xc0c8c0c8c0c8c0c8,0x88888888aaaaaaaa,0xfc00fc00fc00fc,0x55005500ff00ff00,0xffaaffaa55005500,0xf8f8faf8f8f8faf8,0x4c4c444c4c4c444c,0xacacacacacacacac,0xaa00ff000000ff00,0xe0e0e0e0c0c0c0c,0x5454545454545454,0xf0f0f0f000000000,0xff55ff5500000000,0xaa00aaaaaaaaaa],[0x88aa88aa88aa88aa,0x55000000ff00,0x88ff880088ff88,0x44ee44ee44ee44ee,0xcc4ccc4ccc4ccc4c,0xc8c8c8c8c0c0c0c0,0xeeee00eeeeee00ee,0xaa80aa80aa80aa80,0xfaf8faf8faf8faf8,0xeeeeeeeeaaaaaaaa,0x2222222222222222,0xaff0a000aff0a,0xf0f8f0f8f0f8f0f8,0xa000a00aa00aa,0xaaa0aaa0aaa0aaa0,0xffccffccff00ff00],[0xffaa0000ffaa0000,0x4466446644664466,0xea00ea00ea00ea00,0xafafaaaf00000000,0x444c444c444c444c,0x4c4c4c4ccccccccc,0xf8f8f8f8f0f0f0f0,0xafafafafaaaaaaaa,0xff50ff50ff50ff50,0xa0aff0a0a0aff0a,0xff0aff0aff00ff00,0xff0cff0cff0cff0c,0x44444444cccccccc,0x8888888800000000,0xffff00ffffff0000,0xff00ff00000000],[0xff00ff0000000000,0x5a5a5a5a50505050,0xa0a0aaa0a0a0aaa0,0xfcfc00fcfcfc00fc,0xae00ae00ae00ae,0xeaeaeaea,0xaaafaaaf00000000,0xaaeeaaee00000000,0xaeaeaeae00000000,0xcceeccee00aa00aa,0xeac0eac0eac0eac0,0xffa8ffa8ffa8ffa8,0xaaeeaaee00cc00cc,0x5540554055405540,0xf000f000f000f00,0xaaa8aaa8aa00aa00],[0xaa55aa00aaffaa,0x4c4c5f4c4c4c5f4c,0xe0e0e0e0c0c0c0c0,0xfffcfffcff00ff00,0xc0c0f0c0c0c0f0c,0xc8c8fac8c8c8fac8,0xc8c8ffc8c8c8ffc8,0xaa02aa02aa02aa02,0xf0faf0faf0faf0fa,0xabababab00000000,0xee00ee00aa00aa,0x2020202aaaaaaaa,0xfff0fff0ff00ff00,0x88cc880088cc88,0xcc440044cc440044,0xcc888888cc000000],[0xeaeaeaeac0c0c0c0,0xdddddddd00000000,0x8888008888880088,0x3030303030303030,0xff000000ff0000,0xaaaaaaaaaa000000,0xc0e0c0e0c0e0c0e0,0xa0aff0a0000ff00,0xfafffaf00000000,0xbbbbaabb00000000,0xaabbaabb00000000,0xaaffaa0000ff00,0xffc00000ffc00000,0xffaaffaa,0x3f3f3f3f00000000,0x5f5f5f5f00000000],[0xcfcfcfcf00000000,0xaaffaaff00000000,0xffffaaaa00000000,0xfaf0faf0faf0faf0,0xf0a0f0a0f0a0f0a,0xffeeffeeffeeffee,0xaaffaa,0x4040554040405540,0xc0c8ffc8c0c8ffc8,0xc0c0f0c0c0c0f0c0,0xcc4c0c4ccc4c0c4c,0xf0a0a0a0f000000,0xfafafafaf0f0f0f0,0x44444444eeeeeeee,0xeeeeaaee00000000,0xaf00af00aa00aa],[0xaaa0aaa0aa00aa00,0xffddffddff00ff00,0x4c4ccc4c4c4ccc4c,0xee44ee44ee44ee44,0xff54ff54ff54ff54,0xeaea00eaeaea00ea,0xeaeac0eaeaeac0ea,0xff880000ff00,0xaaaaaaaa00aa00aa,0xc0c0ccc0c0c0ccc0,0xccee00eeccee00ee,0xee00ee00cc00cc,0x5050ff505050ff50,0xeae0eae0eae0eae0,0x2a002a002a002a,0xf0e0f0e0f0e0f0e],[0xa0aaa0a0a0aaa0a,0xeeeeaaeeeeeeaaee,0xa0a000a0a0a000a,0x4444cc444444cc44,0xeeeecceeeeeeccee,0x8888cc888888cc88,0xffeeffee00000000,0xffc00000ffc0,0xccffcc00ccffcc,0xc0c0eaeac0c0eaea,0x44004400440044,0xcc88cc88cc88cc88,0xffcc0000ffcc,0xafaaafaaafaaafaa,0xfafafafa50505050,0xffff00eaffff00ea],[0xffeaeaeaff000000,0xcc66cc66cc66cc66,0xccecccecccecccec,0x8080aa808080aa80,0xfafafafa00000000,0x606060606060606,0x6666666666666666,0x4848484848484848,0x4c4c0c4c4c4c0c4c,0x44444400cccccc,0x8888ff880000ff00,0xaaaaffaa0000ffaa,0xc0cff0c0c0cff0c,0xaaaa00aa00000000,0xcceeccee00000000,0xffddffdd00000000],[0xaabfaabf00000000,0xf050f050f050f050,0xaa08aa08aa08aa08,0xeee0eee0eee0eee0,0x3f2a3f2a3f2a3f2a,0x4444004444440044,0xff22ff22ff22ff22,0x5544554455005500,0x44004400cc00cc,0xcc88cc88cc00cc00,0xffafffaf00000000,0xaaaaeeeeaaaaeeee,0xeeaaeeaaeeaaeeaa,0xffaaffaaaaaaaaaa,0xffffccccffffcccc,0xf0c0f0c0f0c0f0c],[0xf0f8fff8f0f8fff8,0xc0eff0e0c0eff0e,0xc0e000e0c0e000e,0xc0ecc0e0c0ecc0e,0xcceeffee00000000,0xf0f8fcf8f0f8fcf8,0xe0e0a0e0e0e0a0e,0xe0eee0e0e0eee0e,0xe0eff0e0e0eff0e,0xc8c888c8c8c888c8,0xf8f800f8f8f800f8,0xf8f888f8f8f888f8,0xe0e0ffe0e0e0ffe0,0xe0e0e0e04040404,0x444c444c44cc44cc,0x5a5a005a5a5a005a],[0x5a5af05a5a5af05a,0xa8a8ffa8a8a8ffa8,0xfaf8faf8faf0faf0,0xc8c8c8c840404040,0xfcfefcfe00aa00aa,0xeaeaffeaeaeaffea,0xececccecececccec,0xfafaf0fafafaf0fa,0xfafa00fafafa00fa,0xa0f0a000a0f0a,0x3322222233000000,0x5a005a005a005a,0xff22ff22ff00ff00,0xcceeffeecceeffee,0xeeffee00eeffee,0x3020302ffaaffaa],[0xdd88dd88ffaaffaa,0xfaf8faf800000000,0xff5f000aff5f000a,0xffeeeeeeffcccccc,0xeaea0000eaea,0xc0ccc0c0c0ccc0c,0xfcfcf0fcfcfcf0fc,0xff5fff5f00000000,0x5050f0505050f050,0xa0a0f0a0a0a0f0a,0xa0a0ffa0a0a0ffa0,0xe0e0c0e0e0e0c0e,0x2a2a002a2a2a002a,0xeeeeffeeeeeeffee,0xf8f8fff8f8f8fff8,0xc8c8c0c8c8c8c0c8],[0xf8f8f0f8f8f8f0f8,0xaeae00aeaeae00ae,0xc4c4f5c4c4c4f5c4,0xd5d5d5d5c0c0c0c0,0xfefefefeaaaaaaaa,0xff44ff4400000000,0xff440000ff44,0xff880000ff88,0xccc8ccc8ccc8ccc8,0xa000aaaaaaaaa,0xaaaaaaaaaa00aa00,0xffaa0000ff000000,0xff110000ff110000,0xffff00eeffff00ee,0x80a080a080a080a,0xeecceecceecceecc],[0xf0a0f0affaaffaa,0x3f2a3f2a3f003f00,0x3f3f2a2a3f3f0000,0x55405540ffc0ffc0,0xf8faf8faf8faf8fa,0xaa0aaa0aaa00aa00,0xc8fac8fac8fac8fa,0xff440000ff440000,0xff880000ff000000,0xff880000ff880000,0xff88ff88ffaaffaa,0xffaa00aaff000000,0xffcc00ccffcc00cc,0xffeeffeeff44ff44,0xffffeaeaffff0000,0xffeeffee55005500],[0x3322332233223322,0x3300330033003300,0xaaa0aaa0aaa0aaa,0xffccffcc00000000,0x44cc44cc44cc44cc,0x5555444455554444,0xaaaa0a0aaaaa0a0a,0xaaaa8888aaaa8888,0xc0ccc0ccc0ccc0cc,0xff0fff0fff00ff00,0xffff00ccffff00cc,0xf3f0f3f0f3f0f3f0,0xaaaaeeee00000000,0xafaaafaa00000000,0xeeaaeeaa00000000,0xffeeffeeff00ff00],[0xcccc0000cccc,0x55005500000000,0xcc00cc00cc00cc00,0x3232323232323232,0xb0b0b0b0b0b0b0b0,0xf2f2f2f2f2f2f2f2,0xf000f000f000f000,0xaaffaaaaaaffaaaa,0xff00aa00ff00aa,0xe8e8ffe8e8e8ffe8,0xcc4c004ccc4c004c,0xcc4c0f4ccc4c0f4c,0xcc660066cc660066,0xf5a5a5a0ff0f0f0,0xff500050ff500050,0xc8c8ffc84040ff40],[0xffbfaabfff000000,0xeae8eae8eac0eac0,0xc0c800c8c0c800c8,0xc0c8f0c8c0c8f0c8,0xf0f800f8f0f800f8,0xc0e0f0e0c0e0f0e,0xc0c8ccc8c0c8ccc8,0xeaffea00eaffea,0xc0c000c0c0c000c,0x3c3c003c3c3c003c,0x5a5a0f5a5a5a0f5a,0x5a5aff5a5a5aff5a,0xe0e0eee0e0e0eee0,0xcacaffcacacaffca,0xecec00ececec00ec,0xececa0ecececa0ec],[0xececfcecececfcec,0xfafafffafafafffa,0x22002200aa00aa,0xf0500050f0500050,0x44554400ccffcc,0xf0700070f0700070,0xaaaaaa00000000,0xaaffaa00005500,0xaaaaffaa00aaffaa,0xffbbaaaaff110000,0xc2c2c2c2eaeaeaea,0x2020202eaeaeaea,0xd0e0d0e0d0e0d0e,0xf0e0e0e0f0c0c0c,0xf0e0f0e0d0c0d0c,0x143c143c143c143c],[0x3f2a2a2a3f000000,0xff222222ff000000,0xff440044ff440044,0xffbbaabbff000000,0xffff005affff005a,0xfaf8faf850505050,0xeae0eae0eac0eac0,0xff88aa88ff880000,0xffc0aa80ffc00000,0xc0e8c0e8c0e8c0e8,0xccc8c8c8ccc0c0c0,0xcf8a8a8acf000000,0xff0aaa0aff000000,0xffeeaaaaff440000,0xff88aa88ff000000,0xffaeaeaeff0c0c0c],[0xffeaeaeaffc0c0c0,0xffeeaaeeffcc00cc,0xffafaaafff000000,0xffeeaaeeff000000,0xea02ea02ea02ea02,0xffe8ffe8ffe8ffe8,0xeeeceeec,0xeeeceeeceeeceeec,0x5a5a00005a5a,0x5050005050500050,0xe0e0f0e0e0e0f0e,0x2a2a0a2a2a2a0a2a,0x2a2a3f2a2a2a3f2a,0x2a2aff2a2a2aff2a,0x4c4c004c4c4c004c,0x5454ff545454ff54],[0x8a8aff8a8a8aff8a,0xafafffaf00000000,0xc8c8ccc8c8c8ccc8,0xeeeeffee00000000,0xf8f8fcf8f8f8fcf8,0xeaeaeeeaeaeaeeea,0xff0a0000ff00,0xffee0000ff00,0xffa0ffa0ff00ff00,0x2a002a2a2a2a2a,0x44554400445544,0x44cc440044cc44,0x44ffee0044ffee,0x88aa880088aa88,0xaaaaaa00aaaaaa,0xff55005500000000],[0x550a550a550a550a,0x55aa55aaffaaffaa,0xcc4ccc4c4c4c4c4c,0xea00eaeaeaeaea,0x50a050a050a050a,0xf0a0f0a05000500,0xf5a0f5a0f5a0f5a,0x15150000ffff0000,0xffff002affff002a,0xffff2a2affff0000,0x3f153f153f003f00,0x5070507050705070,0x55445544ff44ff44,0x55550044ffff00cc,0x55aa55aa55005500,0xddeeddeeddeeddee],[0x55dd00ccffff00cc,0x5a005a005a005a00,0x5f0a5f0a55005500,0x5f0a5f0a5f005f00,0x5f5f0a0a5f5f0000,0xaa80aa80ffc0ffc0,0xeac8eac8eac8eac8,0xd5c0d5c0ffc0ffc0,0xdd88dd88ff88ff88,0xff0a0000ff000000,0xff0a0a0aff000000,0xff0faa0aff0f0000,0xff888888ff000000,0xffaaaaaaffaa0000,0xffeaffeaffc0ffc0,0xc0eac0eaeaeaeaea],[0xcc880088cc880088,0xffeeffeeddccddcc,0xffeeffee00440044,0xff550055ff000000,0xaaeeaaee,0x2a2a00002a2a,0xff0a0000ff0a,0x88008888888888,0xcc44cc4444444444,0x5000500ff00ff00,0xa080a080a080a08,0x2a002a002a002a00,0x2a2a2a2a00000000,0x2f222f222f222f22,0x3f3f2a2a3f3f2a2a,0x44cc44cccccccccc],[0x5504550455045504,0x5505550555005500,0xffffffff55445544,0x55dd55dd00cc00cc,0x5f005f00ff00ff00,0x5f0a5f0a5f0a5f0a,0xaaaaaaaaaaaa0000,0xaaaaeeee0000cccc,0xcccc8888cccc0000,0xeeaaeeaacc00cc00,0xffff00aaffff0000,0xffff0a0affff0000,0xffff8888ffff0000,0xffffaa00ffff0000,0xfaf0faf0f0f0f0f0,0xaaaaafaf00000000],[0xaafeaafeaafeaafe,0xd5c0d5c0d5c0d5c0,0xdd88dd88dd88dd88,0xddd0ddd0ddd0ddd0,0xffffeeeeffff0000,0xff0a0000ff0a0000,0xff0aff0affaaffaa,0xff2aff2aff2aff2a,0xff44ff4444444444,0xff88ff8800000000,0xff88ff8888888888,0xff8aff8aff8aff8a,0xffc0ffc000000000,0xffc0ffc0c0c0c0c0,0xffeaffeaffeaffea,0xffeeffeeaaaaaaaa],[0xffeeffeeffaaffaa,0xaaaa00000000,0xaa00aa0000000000,0xfffff0f0fffff0f0,0xff0fff0f00000000]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1818181818181818
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d2_0 := decStates n1_I wBank 10 8 [0xb98d0b870380612,0x5ae82c2b1c0800a5,0x431aba8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
def n1_x2 := toC16 n1_d2
set_option maxHeartbeats 0 in
theorem n1_len2 : 8 = n1_d2.length := by decide +kernel
def n1_d3_0 := decStates n1_I wBank 10 7 [0x1479663c7a1e060f,0x8878203c531e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 8) (nx := n1_x2) (decHints n1_P 10 [0x7806504321]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
def n1_x3 := toC16 n1_d3
set_option maxHeartbeats 0 in
theorem n1_len3 : 7 = n1_d3.length := by decide +kernel
def n1_d4_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 7) (nx := n1_x3) (decHints n1_P 12 [0x7531b6120b4a90]) n1_cfg n1_l3 n1_len3 rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2e2e2e2e2e2e2e2e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x20]
def n3_QM : List Nat := [1,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d2_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 := lowSearch n3_B n3_l2 (by decide +kernel)

def n4_T : Nat := 0x6e6e6e6e6e6e6e6e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20,0x40]
def n4_QM : List Nat := [1,0x10,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 7 5 3 8 0x1249 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x188018801880188
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n1_B n1_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,0x80,0x100]
def n5_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n5_d5_0 := decStates n5_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l5_0 : LevelN true n5_T 5 n5_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0xcfe0]) n5_cfg (LevelN_nil true n5_T 4) rfl rfl (by decide +kernel)
def n5_d5 : List (List Nat) := n5_d5_0
theorem n5_l5 : LevelN true n5_T 5 n5_d5 := n5_l5_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 6 := lowSearch n5_B n5_l5 (by decide +kernel)

def n6_T : Nat := 0x1ea01ea01ea01ea
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x303030303030303,3,[0,3],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n6_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n6_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,1,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(3,1,3)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x20,0x40,0x80,0x100]
def n6_QM : List Nat := [1,4,0x10,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 6 6 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[2,0,1,3,4,5,6,9,8,7]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n6_d4_0 := decStates n6_I wBank 10 3 [0x43cad0f1b0b09e2b,0x30]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4_0 : LevelN true n6_T 4 n6_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 7 [0x2055501]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_d4 : List (List Nat) := n6_d4_0
theorem n6_l4 : LevelN true n6_T 4 n6_d4 := n6_l4_0
def n6_x4 := toC16 n6_d4
set_option maxHeartbeats 0 in
theorem n6_len4 : 3 = n6_d4.length := by decide +kernel
def n6_d5_0 := decStates n6_I wBank 10 2 [0x607c9e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l5_0 : LevelN true n6_T 5 n6_d5_0 := levelStep_fast (nl := 3) (nx := n6_x4) (decHints n6_P 43 [0x2230322261e01331,0x2e04141040422620,0x98020202707]) n6_cfg n6_l4 n6_len4 rfl (by decide +kernel)
def n6_d5 : List (List Nat) := n6_d5_0
theorem n6_l5 : LevelN true n6_T 5 n6_d5 := n6_l5_0
def n6_x5 := toC16 n6_d5
set_option maxHeartbeats 0 in
theorem n6_len5 : 2 = n6_d5.length := by decide +kernel
def n6_d6_0 := decStates n6_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l6_0 : LevelN true n6_T 6 n6_d6_0 := levelStep_fast (nl := 2) (nx := n6_x5) (decHints n6_P 14 [0x627280902002de1]) n6_cfg n6_l5 n6_len5 rfl (by decide +kernel)
def n6_d6 : List (List Nat) := n6_d6_0
theorem n6_l6 : LevelN true n6_T 6 n6_d6 := n6_l6_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 7 := lowSearch n6_B n6_l6 (by decide +kernel)

def n7_T : Nat := 0x246024602460246
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xff00ff00ff00ff,4,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n7_B n2_B n2_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0,2]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,0x40,0x200]
def n7_QM : List Nat := [1,8,0x10,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n7_d4_0 := decStates n7_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x5e0]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 := lowSearch n7_B n7_l4 (by decide +kernel)

def n8_T : Nat := 0x24e024e024e024e
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n8_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n8_B n3_B n3_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x40,0x200]
def n8_QM : List Nat := [1,0x10,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0,3,1,2]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d3_0 := decStates n8_I wBank 10 1 [0x2017]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
def n8_d4_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 := levelStep_fast (nl := 1) (nx := n8_x3) (decHints n8_P 4 [0x3210]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 := lowSearch n8_B n8_l4 (by decide +kernel)

def n9_T : Nat := 0x3aa03aa03aa03aa
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,0x20,0x80,0x100,0x200]
def n9_QM : List Nat := [1,4,0x10,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 1 [0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x7aa07aa07aa07aa
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400]
def n10_QM : List Nat := [1,4,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x5e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0x8f808f808f808f8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n11_B n3_B n3_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[0]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x800]
def n11_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 1 [0]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0xefe0efe0efe0efe
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n12_B n3_B n3_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n12_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 1 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n13_T : Nat := 0x18f818f818f818f8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n13_B n1_B n1_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[0]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x800,0x1000]
def n13_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d5_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0x8fe0]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n14_T : Nat := 0x1afa1afa1afa1afa
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n14_B n2_B n2_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000]
def n14_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0x5e0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x2efe2efe2efe2efe
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n15_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n15_B n3_B n3_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,0x100,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[3,0,2,1]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 10 2 [0x40797617]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxHeartbeats 0 in
theorem n15_len3 : 2 = n15_d3.length := by decide +kernel
def n15_d4_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 2) (nx := n15_x3) (decHints n15_P 4 [0x3210]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0xa8eca8eca8eca8ec
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n16_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 := lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0xeac8eac8eac8eac8
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n17_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x3d5c00003d5c0
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x5555555555555555,7,[3,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n18_B n6_B n6_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[6,7,8,10,12,14,15,16,17],[0,1,2,3,4,5,9,11,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [0x40,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x20000]
def n18_QM : List Nat := [1,2,4,8,0x10,0x20,0x200,0x800,0x2000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n18_d7_0 := decStates n18_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l7_0 : LevelN true n18_T 7 n18_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 2 [0x1afe0]) n18_cfg (LevelN_nil true n18_T 6) rfl rfl (by decide +kernel)
def n18_d7 : List (List Nat) := n18_d7_0
theorem n18_l7 : LevelN true n18_T 7 n18_d7 := n18_l7_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 8 := lowSearch n18_B n18_l7 (by decide +kernel)

def n20_T : Nat := 0x2a5f2a002a5f2a
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x3333333333333333,5,[0,2,4,3],false),(0xcccccccccccccccc,5,[0,3,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false),(0xaaaaaaaaaaaaaaaa,4,[3,2,1,4],true),(0xffff0000ffff,5,[3,1,0,2],false),(0x333300003333,4,[3,0,2],false),(0xf0f00000f0f0,4,[3,1,0],false),(0x3030303030303030,4,[0,4,3],false),(0x303030303030303,3,[0,3,4],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n20_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 2) n20_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n20_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n20_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n20_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n20_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n20_B n3_B n3_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(2,1,3)]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,3,5,8,9,10,11,12,14,17,19,21],[0,2,4,6,7,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x20,0x100,0x200,0x400,0x800,0x1000,0x4000,0x20000,0x80000,0x200000]
def n20_QM : List Nat := [1,4,0x10,0x40,0x80,0x2000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 11 11 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0,2,4,3,11,1,7,5,6,12,13,14,9,8,15,10]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n20_d3_0 := decStates n20_I wBank 10 1 [0xa60100062]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
def n20_d4_0 := decStates n20_I wBank 10 5 [0x1c53000960100047,0x5e298045a024002,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 1) (nx := n20_x3) (decHints n20_P 3 [0x444]) n20_cfg n20_l3 n20_len3 rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxHeartbeats 0 in
theorem n20_len4 : 5 = n20_d4.length := by decide +kernel
def n20_d5_0 := decStates n20_I wBank 10 4 [0x7e298ec021f8002f,0x48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 5) (nx := n20_x4) (decHints n20_P 36 [0x5087664a69782287,0x330e1b2b1140b23b,0xa05962b4b0b3]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
def n20_x5 := toC16 n20_d5
set_option maxHeartbeats 0 in
theorem n20_len5 : 4 = n20_d5.length := by decide +kernel
def n20_d6_0 := decStates n20_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l6_0 : LevelN true n20_T 6 n20_d6_0 := levelStep_fast (nl := 4) (nx := n20_x5) (decHints n20_P 30 [0x23930b1e1a1051e0,0x5e14e050052e0323,0x241e2]) n20_cfg n20_l5 n20_len5 rfl (by decide +kernel)
def n20_d6 : List (List Nat) := n20_d6_0
theorem n20_l6 : LevelN true n20_T 6 n20_d6 := n20_l6_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 7 := lowSearch n20_B n20_l6 (by decide +kernel)

def n21_T : Nat := 0x3faeae003faeae
def n21_R : List Nat := [0,1,2,3,4]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,16,24),(4,0,16)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0x5555555555555555,5,[1,4,2,3],false),(0xf0f0f0f0f0f0f0f,4,[1,0,4,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,4,1,2],false),(0x303030303030303,3,[0,4,3],false),(0xcccccccccccccccc,4,[4,2,3,0],true),(0x55005500550055,3,[4,1,2],false),(0xf000f000f000f0,3,[0,4,1],false),(0x505050505050505,3,[1,4,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n21_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 4) n21_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n21_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n21_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n3_B n3_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,1,3)]),(6,[]),(0,[(2,0,2)]),(7,[]),(8,[]),(3,[(0,2,3)]),(3,[(1,0,1)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[1,2,3,5,7,9,10,11,13,15,16,17,18,19,20,21],[0,4,6,8,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,0x20,0x80,0x200,0x400,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n21_QM : List Nat := [1,0x10,0x40,0x100,0x1000,0x4000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 13 13 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0,3,1,2,5,4,16,14,13,15,6,18,19,12,7,8],[9,10,11,17]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n21_d4_0 := decStates n21_I wBank 10 7 [0x58042d0a60996853,0xac20968565dcb42,0x85a104132d082bc,0x410]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 1 [0x3b]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxHeartbeats 0 in
theorem n21_len4 : 7 = n21_d4.length := by decide +kernel
def n21_d5_0 := decStates n21_I wBank 10 4 [0x7c020ec131d96837,0x208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 7) (nx := n21_x4) (decHints n21_P 40 [0x4b0b223387a611a9,0x2326b1b5485b4554,0xb2b62b0b1b77b542,8]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxHeartbeats 0 in
theorem n21_len5 : 4 = n21_d5.length := by decide +kernel
def n21_d6_0 := decStates n21_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6_0 : LevelN true n21_T 6 n21_d6_0 := levelStep_fast (nl := 4) (nx := n21_x5) (decHints n21_P 29 [0x1e12733920006be0,0x82e1323232324545]) n21_cfg n21_l5 n21_len5 rfl (by decide +kernel)
def n21_d6 : List (List Nat) := n21_d6_0
theorem n21_l6 : LevelN true n21_T 6 n21_d6 := n21_l6_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 7 := lowSearch n21_B n21_l6 (by decide +kernel)

def n22_T : Nat := 0x1eaffea01eaffea
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,9,25)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 16) n22_B n6_B n6_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[1]],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,24],[0,2,4,16,18,20,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000]
def n22_QM : List Nat := [1,4,0x10,0x10000,0x40000,0x100000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n22_d7_0 := decStates n22_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l7_0 : LevelN true n22_T 7 n22_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x1cfe0]) n22_cfg (LevelN_nil true n22_T 6) rfl rfl (by decide +kernel)
def n22_d7 : List (List Nat) := n22_d7_0
theorem n22_l7 : LevelN true n22_T 7 n22_d7 := n22_l7_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 8 := lowSearch n22_B n22_l7 (by decide +kernel)

def n23_T : Nat := 0x8f8fff808f8fff8
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n23_B n15_B n15_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0]],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,16,17,18,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n23_QM : List Nat := [1,2,4,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n23_d5_0 := decStates n23_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0x8e0]) n23_cfg (LevelN_nil true n23_T 4) rfl rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 := lowSearch n23_B n23_l5 (by decide +kernel)

def n24_T : Nat := 0xa8ecececa8ececec
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,10,26)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 16) n24_B n16_B n16_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[3]],[2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,27,29,31],[0,1,4,8,9,12,16,17,20,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def n24_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n24_d4_0 := decStates n24_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 1 [0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 := lowSearch n24_B n24_l4 (by decide +kernel)

def n26_T : Nat := 0x4042554240eaffea
def n26_R : List Nat := [0,1,2,3,4,5]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24),(5,3,35)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xffff0000ffff,8,[3,2,1,0,5],false),(0xffffffff00000000,8,[4,2,1,3,0],false),(0xffff00000000,7,[3,2,1,0],false),(0xffffffff,6,[1,2,0,3,4],false),(0xff000000000000,5,[1,2,0],false),(0x3333333333333333,7,[0,2,5,3,4],false),(0xcccccccc,5,[2,0,3,4],false),(0xcccccccccccccccc,7,[2,3,4,5,0],false),(0xf0f0f0f0f0f0f0f,7,[0,1,5,3,4],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[1,3,4,5,0],false),(0x2222222222222222,4,[3,5,2,4],true),(0xff00000000,5,[1,2,0],false),(0x333300000000,4,[3,2,0],false),(0xf0f00000000,4,[3,1,0],false),(0xffff000000000000,6,[2,1,3,0],false),(0x3030303,3,[0,3,4],false),(0x3030303030303030,5,[3,0,4,5],false),(0xa0a0a0a0a0a0a0a,4,[3,5,1,4],true),(0xffff0000,4,[1,2,0,3],false),(0x30300000000,3,[0,3],false),(0xcccc0000,3,[2,0,3],false),(0xf0f00000,3,[1,0,3],false),(0xcc00cc00cc00cc00,4,[0,4,5,2],true),(0xf000f000f000f000,4,[0,4,5,1],true),(0xff00ff00ff00ff00,5,[0,4,5,2,1],true),(0xf0000000f0,3,[1,0,5],false),(0xc0c0c0c0c0c0c0c,5,[3,0,4,5],false),(0xcc000000cc,3,[2,0,5],false),(0xc0c00000c0c,3,[3,0,5],false),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,3,[0,3,4],false),(0x303000003030,3,[3,0,5],false),(0xcc000000cc0000,3,[2,0,5],false),(0xf0000000f00000,3,[1,0,5],false),(0xff000000ff0000,6,[1,2,0,5],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n26_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 32) n26_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 32) n26_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 48) n26_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 32) n26_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 32) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 32) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 48) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 32) n26_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 18) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 20) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 10) n26_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 12) n26_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 8) n26_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 18) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 20) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n13_B n13_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(0,0,1)]),(13,[]),(14,[]),(9,[(1,0,1)]),(6,[(1,0,1)]),(15,[(0,0,1)]),(12,[(2,0,2)]),(16,[]),(12,[(0,0,2)]),(12,[(0,1,2),(2,0,3)]),(7,[(1,0,4)]),(17,[]),(18,[]),(19,[]),(10,[(2,1,2)]),(5,[(2,3,4)]),(7,[(2,1,2)]),(8,[(2,3,4)]),(20,[]),(21,[]),(22,[]),(6,[(0,2,3)]),(23,[]),(10,[(2,1,2),(1,0,4)]),(8,[(2,3,4),(2,0,3)]),(8,[(2,3,4),(2,0,3),(0,0,2)]),(10,[(2,1,2),(3,3,4)]),(8,[(2,3,4),(0,0,2)]),(24,[]),(25,[]),(5,[(2,3,4),(2,0,3)]),(26,[]),(12,[(2,1,2)]),(27,[(2,0,2)]),(12,[(2,0,1)]),(2,[(1,2,3),(3,1,4)]),(5,[(2,3,4),(0,0,2)]),(12,[(3,1,2)]),(12,[(0,1,2)]),(12,[(3,0,2)]),(5,[(0,0,3),(2,3,4)]),(9,[(0,2,3)]),(12,[(1,1,2)]),(5,[(2,3,4),(2,0,3),(0,0,2)]),(4,[(1,0,2)]),(12,[(1,1,2),(0,0,3)]),(2,[(3,1,3)]),(8,[(2,3,4),(0,0,3)]),(28,[]),(7,[(0,1,2)]),(17,[(2,0,2)]),(12,[(1,0,2),(0,1,3)]),(29,[]),(12,[(0,0,2),(1,1,3)]),(15,[(3,0,1)]),(12,[(3,0,1),(2,2,3)]),(12,[(2,0,1),(1,2,3)]),(12,[(1,0,1)]),(12,[(1,0,2),(3,1,3)]),(7,[(2,1,2),(1,0,4)]),(12,[(3,0,1)]),(12,[(0,0,1),(1,0,1)]),(10,[(0,1,2),(1,0,4)]),(15,[(1,0,1),(0,0,1)]),(7,[(2,1,2),(3,3,4)]),(2,[(3,2,3)]),(12,[(3,1,2),(2,1,2)]),(7,[(0,1,2),(3,3,4)]),(15,[(1,0,3),(0,1,4)]),(15,[(0,1,3),(1,0,4)]),(10,[(0,1,2)]),(2,[(1,2,3)]),(15,[(1,0,3)]),(27,[]),(12,[]),(30,[]),(31,[]),(5,[(0,0,2)]),(8,[(0,0,2)]),(4,[(2,0,2)]),(4,[(0,0,2)]),(4,[(0,1,2),(2,0,3)]),(12,[(1,0,2)]),(32,[]),(7,[(1,0,4),(0,1,2)]),(10,[(0,1,2),(3,3,4)]),(10,[(1,0,4)]),(8,[(2,0,3)]),(8,[(2,0,3),(0,0,2)]),(10,[(3,3,4)]),(5,[(2,0,3)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(5,[(0,0,3)]),(4,[(1,1,2),(0,0,3)]),(5,[(2,0,3),(0,0,2)]),(2,[(3,1,3),(1,1,3)]),(8,[(0,0,3)]),(33,[]),(4,[(0,0,1)]),(7,[(3,3,4)]),(7,[(3,3,4),(1,0,4)]),(10,[(1,0,4),(3,3,5)]),(17,[(2,1,3)]),(10,[(3,3,4),(1,0,4)]),(27,[(2,1,3)]),(34,[]),(8,[(2,0,3),(1,4,5)]),(5,[(2,0,3),(1,4,5)]),(15,[(1,0,1)]),(4,[(1,0,2),(3,1,3)]),(4,[(0,0,2),(1,1,3)]),(7,[(3,3,4),(1,0,5)]),(35,[(0,1,2)]),(1,[(1,1,4)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[1]],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,30,33,38,40,42,44,46,49,54,62],[0,2,4,16,18,20,24,25,26,27,28,29,31,32,34,35,36,37,39,41,43,45,47,48,50,51,52,53,55,56,57,58,59,60,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x40000000,0x200000000,0x4000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x2000000000000,0x40000000000000,0x4000000000000000]
def n26_QM : List Nat := [1,4,0x10,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x1000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 127 127 68719476735 28 36 68719476736 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[4,13,6,9,3,14,2,30,11,31,32,56,1,34,19,25],[33,41,0,86,40,24,18,20,49,27,53,5,12,28,89,15],[7,42,21,60,83,48,43,58,85,23,10,70,29,46,88,91],[26,55,69,57,92,47,73,87,8,62,17,65,44,45,102,107],[94,52,16,99,51,36,61,112,105,111,90,93,39,38,101,109],[120,35,50,104,82,98,63,132,22,77,137,37,130,128,146,129],[133,131,141,148,245,247,134,147,142,186,154,155,318,502,135,138],[143,151,219,236,465,136,144,140,185,152,153,374,76,127,145,173],[159,180,187,194,166,139,214,224,149,156,168,455,71,323,157,178],[184,164,189,195,197,201,258,211,74,232,230,223,281,165,235,305],[246,226,228,239,248,322,100,983,174,162,179,163,181,190,170,161],[262,202,206,207,212,225,183,222,150,240,231,367,358,243,278,446],[218,448,304,308,608,158,257,188,196,199,200,204,205,210,171,172],[213,220,351,160,282,321,317,328,233,241,368,244,277,449,527,533],[227,550,500,507,251,567,309,376,626,407,372,369,478,253,191,169],[259,203,215,221,217,238,280,291,175,300,319,320,312,337,234,365],[229,357,250,242,249,350,801,428,467,287,330]]
def n26_d3_0 := decStates xRoots6 wBank 10 11 [0x9000389f000e0,0x20694062022008c,0xce02d44200cc20,0x3384a019c08804a,0x2003400012040331,0x81a01a00088023,0x4c4004a100cc4044,0x8c001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxHeartbeats 0 in
theorem n26_len3 : 11 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 11) (nx := n26_x3) hs n26_cfg n26_l3 n26_len3 rfl
def n26_d4_0 := decStates xRoots6 wBank 10 48 [0x3028c310803318c3,0x20680438a082100,0x4800b31c02001200,0x4002401404a01000,0x4020010419c2500,0x8d001000a00024,0x4010340200140044,0x2002508040020808,0x40801180020010,0x40028000922010,0x500800500b600405,0x5601000a01440080,0x40200102010010,0x8209401000708d2,0x3400384010340300,0x701215800900942,0x40b0380102400500,0x4800708940480070,0x490109f000e11505,0x94001c225002001,0x2a4391280032482,0x85181c001c2bc80,0xa5020040d0085a4,0x201852630020e006,0x1001070021ed022d,0x18048204a018e47,0x41c2dc0240801034,0x12040ca22011c200,0xd00904044011580,0x20680482002350,0x24100f034023301f,0x40012400d82a0680,0x4460008e1044921,0x11c249880011c2,0x1801018a03183232,0x2029406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := n26_g4 (decHints n26_P 23 [0xfb2f52fc1f42f12f,0x2ff1fa3f22f33f22,0x24f724f6d33ff1f2,0x22f7c62fe40dfb3f,0xc3f]) (by decide +kernel)
def n26_d4_1 := decStates xRoots6 wBank 10 48 [0x30ed04108030ecc3,0x6601876820281280,0x3842529003390140,0x2210066183289006,0x600330d1300ca300,0x10285c006628225,0x3410110040600d,0x80c01a080a00203,0x40cc2500ce40600,0x6820280084a01a,0x115803318142e425,0x660198c408065280,0x44921a003480011,0x201998088d0019c2,0x1411034033840103,0x10c00194a508065,0x403410110040500d,0x80a01a080a00202,0x40043300cc60980,0x6720280086601a,0x70503300d2032433,0x66300225806630c,0x98b500cc60041a0,0x6019860890601986,0x41408c033141108,0x6400652816200067,0x4a600ca529403294,0x500670822bd00670,0x32957b00ca5044c,0x18608a2801986be0,0x505003384110a803,0x22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_1 : LevelN true n26_T 4 n26_d4_1 := n26_g4 (decHints n26_P 13 [0x3f33fb2f52fc1f0d,0x34f52f32fc2ff1fa,0x12fc1f]) (by decide +kernel)
def n26_d4_2 := decStates xRoots6 wBank 10 28 [0x400ce14401400ce1,0x633828019c21402,0x3d7d22c2703ccb3,0x2820300381e03208,0x40d330071840103,0x6480e0781a6609c0,0x40f2448b04401180,0x2802159b00787445,0x1f2e00e004a73604,0x202bf02241986071,0x65fc8d0b01803c04,0x4ec010e0789e459d,0x88c303c50330c30,0x45482c25152078a0,0x2c0e325811e4ef12,0x649e00581c6481e0,0x3c2210c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_2 : LevelN true n26_T 4 n26_d4_2 := n26_g4 (decHints n26_P 8 [0x24f722f42fc1f62f,0x2e7]) (by decide +kernel)
def n26_d4 : List (List Nat) := (n26_d4_0 ++ (n26_d4_1 ++ n26_d4_2))
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := (LevelN_append n26_l4_0 (LevelN_append n26_l4_1 n26_l4_2))
def n26_x4 := toC16 n26_d4
set_option maxHeartbeats 0 in
theorem n26_len4 : 124 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 124) (nx := n26_x4) hs n26_cfg n26_l4 n26_len4 rfl
def n26_d5_0 := decStates xRoots6 wBank 10 48 [0x3318c700c29318c7,0x401000052061300,0x4142f00800029031,0x52820680400014,0xa4140b0100200,0x10000520a310040,0x4740080002905078,0x52063e0040001481,0x28c70a0020000,0x196268000518e4a0,0x70000a32c3a0000a,0x120581c000148489,0x28c7088430000a4,0x6010f60518e01852,0xc0a31c021c80a31,0x2034060148c04c0,0x40a2740b1140a364,0x298e541e4051b278,0xe000954244d0009,0x20300438a0c058,0x133401014021c506,0x3a008e263802068e,0x41c00829001420,0x63802220fa0020c,0x3002001420047d00,0x600400284008382,0x4440080041801070,0x104a098040024800,0x240045304c020014,0x9084a52004002,0x20080040c1944802,0x3221004002420088,0xe344c02000e30,0x28b0040024288804,0xc011ac020010306,0x85e010008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := n26_g5 (decHints n26_P 34 [0x6d22f24f0d0dfa8f,0x7170df22f711f7ac,0x4f42f2bfd6f44f77,0xe6f02f02fb8f35f5,0x7ff6f45fd2f043f,0x7f17f07f64f]) (by decide +kernel)
def n26_d5_1 := decStates xRoots6 wBank 10 48 [0x38c190bc0200121,0x300100071a2e0100,0x41c0d802001424,0x40024863804001cc,0x1802001240cc0600,0x80c01000a10340,0x40101802001420c8,0x2002030040028808,0xb00406008005101,0x300080c01000a20,0x20012433402000c7,0x4a010009200a1280,0x42500800418330,0x40a0021280400288,0x1442e4250080041,0x20c0a172128040,0x20012400456008,0x310201000728fc42,0x490011cc020010,0x4002c0490d0010,0x8004841124868,0x680680400248088d,0x4100103402001050,0x4002180081a01000,0x3402001140040d00,0x81a01000920020,0x1050440d00800484,0x1000728024280400,0x618002000e52840,0x8300236004002,0x700800418010dc02,0x4c1d004001c65d06,0x800508f3008003,0x201000a10640080a,0x1402001440440101,0x2804002880a0020,0x4050080051026004,0x300a010009087c00,0x1500500800484b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_1 : LevelN true n26_T 5 n26_d5_1 := n26_g5 (decHints n26_P 57 [0xdf6dd3f65f55f12f,0xfc1f74f62fe2fa01,0x3bf65f6d27f75fc8,0xc0df02f00c0df52f,0xf6db2f37f84f4bf1,0x42f94f6df1f47fb3,0x7fd8f7c85f02f33f,0xf6c0dfa3f95f33f3,0x401dfe8f02ff1f37,0xfa4f52fa5f5bff8f,0x53fa4f9bc3f57]) (by decide +kernel)
def n26_d5_2 := decStates xRoots6 wBank 10 48 [0x4180118c0200106,0x400288008660100,0x80049014004330,0x2198040024802066,0x670cc020012232,0x30ce0a06601000b,0x4180112c02001,0x58040020c0088c01,0x40ac02001210042,0x20c0087801000830,0x2001410041a00800,0x40020a058080080,0x40200105188010,0x20f00201000828ea,0x1031d0010080041,0x1000818f8008040,0x10080040c86004,0x308e008040020c14,0x41887004020010,0x40018e2b802010,0x31c970080031c96,0x5201000719520100,0xc726002000c71,0x2418040020641804,0xc1908c020010504,0x20a08846010008,0x20012105023008,0x6008010009092602,0x2102c40008004845,0x90864c1004002,0x2008004843218802,0x4ac1804001ca368c,0x800484c8008003,0x40f0040024219232,0x146d07802001210c,0x10007294a010007,0x13c02000e3298]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_2 : LevelN true n26_T 5 n26_d5_2 := n26_g5 (decHints n26_P 43 [0xfb5f6bf02f67f02f,0x2f6d77fc1f19f09,0xf87f072f53f72f6d,0x1df701df72f6d02,0xd0dfd2f02f00e6d8,0xf97f2b39fc5f29f1,0x59f2b49f49f12f39,0x7bfb4f9b49f]) (by decide +kernel)
def n26_d5_3 := decStates xRoots6 wBank 10 48 [0x414ce0640200105,0x40020a150320100,0xe402000c73d0190,0x400206670040018e,0x5c02000c70442a00,0x1c6c2004001c62,0x51b0080038d1a008,0x242140280100090,0x20012119c140080,0x860100090816070,0x38c4200c0038c22,0x5e0180071b0a0180,0x1062e003000c70,0x2018007280203006,0x1c01014030010603,0x180090846018006,0x46200c003940b010,0x180072b0c0180072,0x6532803000e50780,0x60018e3a006001,0x38c2a00c0031d14,0x2a01800718f80180,0xc70a003000e34,0x20099e0018e00928,0x109288010800042,0x26800638a8008400,0x1210e44d000c7004,0x3800538160709a00,0x424012a80031d8,0xc8001d202002320,0x3a4042ac003a40e,0x3c22000749ec7a80,0x47188000e90]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_3 : LevelN true n26_T 5 n26_d5_3 := n26_g5 (decHints n26_P 67 [0xfc1fa7f62fc4f8bf,0xb9b53fb30df53f60,0xb7f2b9b0d2b9b0d2,0xdf55fd3f27f6b0df,0xf8f77fb3f1d8f6c0,0x7f29fc5fc01dfe8f,0x7bf9b59f9b59f2b9,0x69f2b9b2b9bf2b9b,0x4f9bc7f9b2b8bf2b,0x5b9b2b34f5b5b9bc,0x720fa9b92bd5f]) (by decide +kernel)
def n26_d5_4 := decStates xRoots6 wBank 10 48 [0x5000cb34013000e3,0x2048d6002062ba3,0x418010242f001030,0x2001d20081217000,0x140b31c003a44062,0x12800749a2030007,0xe519c25000e90a0,0x8e60018e6823c00,0x4303a3dc003a40,0x1f00019a0b8027c0,0x5044011a00042448,0x860020481a0020,0x3400424010480d0,0x60081a0021808802,0x34070040d0010c05,0x680066890068006,0x1051540d000e5090,0x800668020490a00,0x1048d20010c004a,0x5580230000668,0x1000cb628002ad1f,0x1604874001c60092,0xe8003a4010e8003,0x558281d00074832,0x12162c002ad2000,0x2800848a80480a0,0x101400424a2004,0x1d2c600a001d22a,0x5412c003a51c0140,0x2120201215800908,0x3000e9010010ac00,0x5207056001d22005,0x4484003]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_4 : LevelN true n26_T 5 n26_d5_4 := n26_g5 (decHints n26_P 42 [0xf6dc1f62f12f17ed,0xd33fe5f6d6db2fe5,0x1fe5f6da3f6df5f6,0x1f63fc3fa82f43ff,0xf32f82ff2f7f2f76,0x732fedf2f7772f63,0x9f2f]) (by decide +kernel)
def n26_d5_5 := decStates xRoots6 wBank 10 48 [0x502c040040900141,0x828ea008120020,0x240040c1e004090,0x8120020643002,0x1c0e00409001060a,0x480071952048006,0xe326009000c71a4,0x48120018e2781200,0x2102c0e024004843,0x6384421812002,0x548859000e300459,0x3e0014e080b2001c,0x32c1d00412001062,0x600800658d200800,0x1c88064010010513,0x80063932008006,0x10335001000c734c,0x8008183a0880200,0xe00400424880440,0x442180200212058,0x31c1d05c0100106,0x104b0006383a2400,0x10322083000c72,0x6020007091008906,0xe13b923000cd28,0x63b1a001565603c0,0x524000a70e482000,0x50005481c2500074,0x6902c0e208004844,0x1ac001d2059aa001,0x102c0e0e4004240b,0x1c001d24981c001d,0xb494003a45c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_5 : LevelN true n26_T 5 n26_d5_5 := n26_g5 (decHints n26_P 62 [0xc2f32f6cc2f6dc2f,0x7fd4f6c82fa0f82f,0x63f563fc2f15d2fd,0x7f703f995b999abf,0xffbaaae7f79792bd,0x3f34fe3f7a9b111d,0x3f53f82f777f2f7f,0x703f7f3f77e3f76]) (by decide +kernel)
def n26_d5_6 := decStates xRoots6 wBank 10 48 [0x7000e90898e000e9,0x5293a4c001d21131,0x640003a52810c003,0x663802c91ae63b22,0x1802169060045935,0x80a010b4830020,0x45a31c010345a334,0x18061d8526383a00,0x30a4c7070030a4e,0x1c60c806149ca008,0x200c2938d9300c29,0x767182801a527286,0x4021ecc7070021,0x43d9c60c8043d9ca,0x3c0f4a8f93343200,0x719ee9597207b284,0x32b4e5044032b4,0x118e13006569ca0a,0x150087238c010087,0xe453864010e471b,0x131c1400c7239403,0x2018a2638061d8a,0x8c701c0f144c70,0x601b2c0118e00940,0x6c02414bb0ec0231,0x18760118e0c8061,0xc7044030ec0240c,0x9760118e01b2e01,0x2418b800c0231c0,0x6011ca0080c018,0x40500c024180d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_6 : LevelN true n26_T 5 n26_d5_6 := n26_g5 (decHints n26_P 44 [0xb31dfe4fbbf6d2e7,0x71f35fdbb41df35f,0xf54f54fbcdb751df,0x1dfc7f651df9b079,0xf06f9b06d9b73f55,0xdf3e0600089f451d,0xba5f047fbb16f0c0,0xd11dfc]) (by decide +kernel)
def n26_d5_7 := decStates xRoots6 wBank 10 48 [0x2414010480300906,0x60118e0c8020180,0x440100c0240c010,0x46382e008060120c,0x5403008c62d40300,0x118e240060118e5,0x4ca00c023942300c,0x3004830025b80463,0x101802418011a80,0x2580080c012280f8,0x60090603c06008ce,0x222b004718360a80,0x91400481008dc0,0x206804860023281a,0x200103402430010f,0x607e0081a012180,0x402430160040d009,0x81a012280d80206,0x210040d009140540,0x483002488046d0,0x101402418011a805,0x6c0080a012300f80,0x338a200405009182,0x2028048301e02804,0x58013e80231c1b05,0x158048c002258046,0x4010480241804004,0x282e008240120c0f,0x231c1907c010090,0x3e008048183e008,0x231cfb0040231c11,0x320080482b300080,0x5c1f00402418140,0x118e34802011b4,0x1f1200231c1f36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_7 : LevelN true n26_T 5 n26_d5_7 := n26_g5 (decHints n26_P 41 [0xc41df99f0d0dfce0,0x52f65f0be6f00a8f,0x6d7a0dff5f26f42f,0xf4f42ff4f6d6d01f,0x1df121df43f6de4f,0x1df2cbf0c3fa4f22,0xd2f2e072f36f6d42,0]) (by decide +kernel)
def n26_d5_8 := decStates xRoots6 wBank 10 48 [0x8f11b81f008c7,0x45a9900116a0588,0x31c1503c0231ca60,0x6250045c80e07804,0x1c01280c7004a021,0x1d98e090061d98e0,0x42600c3b31c1400c,0x1876638dc0187663,0x65044030ecc30600,0x26019ca0a018019,0x329c142900339414,0x651884019667e00,0xcce2e00323c420,0x20880c019c60080c,0x1803394140180339,0x7202812806728300,0x45600ca70502500c,0x701a0195a3980653,0x500ce30040500cc,0x1ca0a00a019ca088,0x50cc0329c2601403,0x66019c80a066019c,0xca712c0329c140,0x6638027e80663834,0x41200cc60041200,0x198e0a0020198e0,0x46e0040331c26004,0x806618300080663,0x440]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_8 : LevelN true n26_T 5 n26_d5_8 := n26_g5 (decHints n26_P 114 [0x3e053f792f066111,0x921dfa21df44fd6f,0xebfd21df2e0dbf00,0x22f64f24fdbf045f,0x55ff41df000be2f0,0x1df0e2fd3fe41df0,0xb89fbbc8f2b74fd4,0xfbbcb74fbb0b0df2,0xb27f0bbbb45f2b75,0x9f9bfbf85f0c0df9,0x3bff8f0cfc4fe8fa,0x3fa7f67f9b0a5f9b,0xcb1b0dfcb6bf74f1,0x2b09fb9f19fbb74f,0xf00087f9b077f9b0,0x4f0a5f0b67fd3ff8,0xfe8f3e087fe2f006,0x1cf741df55]) (by decide +kernel)
def n26_d5_9 := decStates xRoots6 wBank 10 48 [0x10100338c2300c8f,0x6538226c8067182,0xce31140329c400,0x20a15c019ca0895c,0x740338c182b80339,0x19ca65006568222,0x4a806403394da064,0x50065384c2900672,0x1900ca73f80329cd,0x67182213006719,0x338c7600ca70452d,0x1a7f806538220800,0xf8203340f4a8203,0x25c81e080406681e,0x608f03cdb23c4a13,0x17146cc8704781e1,0xd903801190d9045,0x4b34559720707232,0x390399b2e40e2acb,0x107b1ea74808979,0x4030cb03c1c130cb,0x160a1b8061d20783,0x70b732c0f0100c3,0x2558020496e63802,0x4ccd100892acdc22,0x658bc21166078200,0x5e670b30fc01108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_9 : LevelN true n26_T 5 n26_d5_9 := n26_g5 (decHints n26_P 53 [0xf02b97f009bc9f2b,0x46ff6f231df0331d,0x9f9b2cfbb00b9b9b,0x8bf9b251df9b06,0xf0b90b934f756f77,0xf5d9f4c4c3b4c783,0x4cfe6f21f5be9f3c,0xa70df5]) (by decide +kernel)
def n26_d5_10 := decStates xRoots6 wBank 10 48 [0x31986b26c0f1ac8b,0x1e0e1966581e1791,0x6748b03c0432ccb0,0x4cf9723333c4d81e,0x3da023c0f0b88f26,0x320cd08020319a0,0x1018ce01c61004,0x328898002031b827,0x63341801c080040,0xe0780c67030078,0x1158cb68814094e5,0x5a0b8022b19c0880,0x43016204ad0fc812,0x40699a038021e81a,0x34010480d370011a,0x81a6683e0081a6,0x4cd03c01034cd184,0x400206a180b00206,0x1b01c010350c01c0,0x100699a0f81a568,0x70348d1380d2b424,0xa468360a81a6681,0x3a401048d23700f2,0x6088c054822490c0,0x6da30dc8f03c3723,0x6d0100092265a3e3,0x10e8cb01c01244,0x307455b481d15604,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_10 : LevelN true n26_T 5 n26_d5_10 := n26_g5 (decHints n26_P 38 [0x4ff40df1666f5b55,0xf176f076fe2f76f4,0xcf194f26f65fa61d,0x7ff5f5cf85ff7f15,0xc4bf1f4f117a0dff,0x3cfd9f7ce5f37f7]) (by decide +kernel)
def n26_d5_11 := decStates xRoots6 wBank 10 48 [0x718401015064807b,0xa7489c0080a6700,0x5854014e9058b60,0x299a0787c0299a,0x1c0703c053380f04,0x909667002049f46,0x44623c7612cad004,0x59d207012159f007,0x391142b2e4160102,0x1c008128c134159,0x13c49b010093c40b,0xe250125c8a00f01,0x4a73641d0046a3,0x21e1b20714e5c808,0x64b903c3c23c7500,0x381000834830a82,0x1a3640e0041a370,0x51360783447a620f,0x123380427cb96941,0x162002474880008,0x507c0131ca6048ad,0x580c01002002a083,0x4d926c04004d90,0x2280ea009b20588a,0x3c0132c500780136,0x4e82c3a002668102,0x49b6980126cf1004,0x386030802639ba00,0x9c61004c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_11 : LevelN true n26_T 5 n26_d5_11 := n26_g5 (decHints n26_P 69 [0xf9b261dfd6f161df,0x4f18f708ffb6cf92,0x2f4c10361df7f9f0,0x3b40f4c36fcd92f3,0xf3b83f82f3b4cc2f,0xb70f87fd4f24c083,0xf3bcd15fb0170df3,0x1719d7fde0df22a2,0xb36f7286fa8d19bd,0x11e9f773]) (by decide +kernel)
def n26_d5_12 := decStates xRoots6 wBank 10 48 [0x769c0123d320048f,0x1e1800263b500091,0x50309c0f004c70,0x11002818a004198,0x64a83c8013645002,0x5934009b2250024,0x5090200b03801424,0x603e478101108600,0x1d07ca715c1f23c9,0x2004784e04200638,0x71248f03c9c23cbc,0x1e2391e0b0d25581,0x3c0432c4e08c8f0,0x5481e0580864858,0x14b9115a92e49310,0xf11a078ea468b82,0xaf3341613cab03c,0x681e0815e6681e1f,0xf2bccd0600f2bcc,0x3564781ed511a998,0x72c08f0e4dd26c0f,0x600711e0781c4781,0x3c8a23c0f6b08f3,0x6079164781e2f91e,0x3dad0748f03c1d23,0x1e2c11e07b5c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_12 : LevelN true n26_T 5 n26_d5_12 := n26_g5 (decHints n26_P 82 [0xb3b70af5728f108f,0x5796f163f73b3b73,0xf5b86f05b8cf77cf,0xb775b115b15b7196,0x5b1fb77939fbd975,0xfb1e1fb7fb77fb11,0x1779f075b75bfb77,0x15b96f15b5b1fb71,0x5b5b9cf]) (by decide +kernel)
def n26_d5_13 := decStates xRoots6 wBank 10 33 [0x76bc0f23c0f0c08f,0x1ed801e4784e0791,0x3c04f6c84f6c40f2,0x60d82a0e98ed989e,0x1c0f0c08703c5821,0x381e638360a8606,0xf31c2703c87060,0x58361382a638580c,0x3903c2822c0f2188,0x1721c8944c904251,0x62e40b354b9039b4,0x100581c1ca12059a,0x38e90580b038e90,0xc0100724277816,0x540e2e49b038b90b,0x13a4c5c94607172d,0x2210ce94a0432e5,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_13 : LevelN true n26_T 5 n26_d5_13 := n26_g5 (decHints n26_P 59 [0xf5b115bfb505b15b,0x5acf11076f1711f9,0x4f5b115b1186f66f,0xb3b73be3f4cfb110,0x92f79cf3b3bf3f73,0xdf4c70e4c74c56f,0x92f3b3b4c03fde]) (by decide +kernel)
def n26_d5 : List (List Nat) := (((n26_d5_0 ++ (n26_d5_1 ++ n26_d5_2)) ++ ((n26_d5_3 ++ n26_d5_4) ++ (n26_d5_5 ++ n26_d5_6))) ++ ((n26_d5_7 ++ (n26_d5_8 ++ n26_d5_9)) ++ ((n26_d5_10 ++ n26_d5_11) ++ (n26_d5_12 ++ n26_d5_13))))
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := (LevelN_append (LevelN_append (LevelN_append n26_l5_0 (LevelN_append n26_l5_1 n26_l5_2)) (LevelN_append (LevelN_append n26_l5_3 n26_l5_4) (LevelN_append n26_l5_5 n26_l5_6))) (LevelN_append (LevelN_append n26_l5_7 (LevelN_append n26_l5_8 n26_l5_9)) (LevelN_append (LevelN_append n26_l5_10 n26_l5_11) (LevelN_append n26_l5_12 n26_l5_13))))
def n26_x5 := toC16 n26_d5
set_option maxHeartbeats 0 in
theorem n26_len5 : 657 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 657) (nx := n26_x5) hs n26_cfg n26_l5 n26_len5 rfl
def n26_d6_0 := decStates xRoots6 wBank 10 48 [0x290700c02318c7,0x3600014838041480,0x30020000a41c021,0x483826010000520e,0xa41c060080002,0x10000520e028040,0x45d0080002907010,0x520e130040001483,0x2907040020000,0x700001463816010,0x242c1c030000290b,0x521a020180001,0xbc00028cb040130,0x519a170000519e,0x40050000a4340d00,0x519e230000519e0,0x4040000a42447000,0x519e0f0000519a05,0x1d0000a31c0e0000,0x146d85000014658,0x2374de0289f40429,0x6010146384c2d81,0x28db10802028db0,0x206804051ba17804,0x28dd02c040080a46,0xf004051ba310040,0xa35c740080a374,0x584e010146b86001,0x2028db1f002028d,0x144f9280513e140,0x24641a0300a3784d,0xc051ba0c0080601,0x7e2100a3741a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 := n26_g6 (decHints n26_P 248 [0xdf4d1df00005f000,0xdf013df22f5e05d1,0x1fb3f34f0024f113,0xf813dfa3f90f32f7,0x413dff1f6d0b6d74,0xaf42f613dfc2fc1f,0xbc1f12f713dfbb1,0x1e0bf40df2e0b9,0xc21f72fe40dfc3fa,0xdad99adad5e13dfa,0xc11112f0d771e0da,0x62f7c1157c17c11a,0xdf17023dfd13dfac,0x143f0ad440dfa340,0x11721f1b40df1e19,0xf71c1fbd21f71d2f,0x1f1050df1e1a1721,0xf11b2f8d21f71172,0xc1a4f05d2f1ac721,0xa100117bb1bb1e1a,0xf11721f1150df1e1,0x3df71f1f00f1023d,0x7823dfd7f6072,0xfc2f5e093f09c1df,0xda70dfb3f423dfbc,0x40f12f7a70df42f0,0xf271d4f62f7c101f,0x1a60df37c1f1b40d,0x1fb2f1050df3752f,0x3df0811011b33f10,0x70dfa3f1b70df182,0x3f603f1f1150df11,0x2170df82f2a4f604,0x7c2370df2282f]) (by decide +kernel)
def n26_d6_1 := decStates xRoots6 wBank 10 48 [0x74080a27c3a0289b,0x80d0146e8ee0513,0x28de1e01a028db0,0x44d88a0513e11034,0x7c2c0380a36c4f02,0x28044051b6818144,0x40a3640b0380a364,0x781c0012a6784421,0x2c0389536c4d2549,0x36c6e8160712a6c8,0x131cdf2f49b6dc7e,0x2030e267802010e,0x1c4cf004051c4cf0,0x26e874dc17602002,0x6c3a0c4bb0040d0c,0x581c189f2278625,0x1343e42210c313e4,0x6004148009181607,0x25004020a40041c1,0x9183201052002,0x30a40039c3200829,0x538883e8007380,0x39c034a40039c7d0,0x42d800838043d800,0x480216c0048c0100,0x1ce018b6001ce1,0x4021c80039c032b4,0x20e008042880083,0x2000c700c3b0080,0x2018040020e1d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_1 : LevelN true n26_T 6 n26_d6_1 := n26_g6 (decHints n26_P 250 [0x32c3f5ab7553353,0xfda2df82f38d5312,0x32170df55370df00,0xdf37871e533d4f2,0x170df3f0f72f5717,0x157f0f2470df2b1f,0x1e78771e13c3c14c,0x54c5d2f17170df78,0x53f581e755f0f855,0xe3f60e3f05f3f14b,0x14c14c1b1f270df7,0x7270df781e78771e,0xd0d22cd8c1f3f1,0xe023f0602df3c1df,0x23dfc23dff2f03f9,0xd23dfaf2f035f0bb,0xdf1b1df77571903f,0xfbc643df553dfba1,0xfc73dfccf2b1dfa8,0xf71fda1df3b1dfa8,0xdf2b71ffa1df4b1d,0xdb71ffa1df9bda1,0xdb54fdbdb9bb30df,0xbdb6b71f6b1edb6b,0x6b02b2bdb89fa0f9,0x3b1df2bdb9b0b1df,0xdfbb1df004b1df9b,0x1df6d183dfe9fb73,0x2b48fa0f38f90fdb,0xfbb3dfd21df90f9b,0x1df8b1df9b1df048,0x9b6c2b48fab3dfe2,0xc1dfa0f9b00db1df,0x6c1df954df002afa,0x5f000754df8c1df,0xfc1dfdcf8e05c1df,0xf2d1df0d1df364df,0x2e0164d]) (by decide +kernel)
def n26_d6_2 := decStates xRoots6 wBank 10 48 [0x41c010800200107,0x400246008980100,0x3002001070700c0,0x2020180100091802,0x1230640c0080049,0x100092864060040,0x4440080039c14030,0x1ce191c00100091,0x90080039ce00080,0x20e2982601000919,0x2001230041300800,0x2601000918640980,0x5013008004946d0,0x92820098040024a,0x80048c142900200,0x7e004001ce1926a0,0x38c42008003cc,0x185e010007988401,0x2001230bc02000e,0x6c01000838381b0,0x7010360080048c01,0x4001ce17004001c,0xd00600800498be0,0x83002030040020e,0x800438010180200,0x30040022c0080c0,0x4010180200126004,0x2461900c0100091,0x200125044060080,0xc0100092828030,0x706006008004940b,0x73802460040020,0x940200125094020,0x9204a0100073028,0x80039c140940200,0xe601000738ac0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_2 : LevelN true n26_T 6 n26_d6_2 := n26_g6 (decHints n26_P 208 [0xdf09d1df6db73df9,0x2fe6fb4fbc47f073,0xe02df2be01dfe6f0,0xba0f0a0f07f000db,0x3df0af26f2b7cf09,0xf65f3af2b26f6d87,0xf012dfa0ff93df60,0x2df009b6c112df94,0x312df2bd11df0d21,0x4f1e0d4bf2b9b39f,0xb1b0df2becf742ff,0x12fd6f0d0ddbf2b9,0x73df92fa0f45f0bc,0xd1affcf6d02b45f0,0xcc1df121df333df6,0x55ff2fbd1df6d84f,0xd6d95f6b0dfb7f6d,0xf0e6d56f6df23df6,0xaf6dd3f233df6d02,0xdf6d0bb8b6de2f04,0x6b0dff83df00b343,0xdf00b0fd1df612df,0xdf00b712dfb7f193,0x3df6c8c55f64f093,0xf17f0b812dfd3fb8,0xd83df000b6d6d0e2,0xb912dfbb27f2bc8f,0xb3bf2b75fe83df00,0xb2b8c0b1ebb2bbbb,0xf2b0c0dfbbc8fbb2,0xbbba12df2b0ebb65,0x75f2b2b8c0bbbbb2,0xbb94f2b1c0dfbbcb,0xbfd1df6cb12dfbb,0x8c6cc12df84f0bb,0x95f9ba0f0]) (by decide +kernel)
def n26_d6_3 := decStates xRoots6 wBank 10 48 [0x2000f503402000ed,0x4e06804001ca0680,0x80039c6c008003,0x9306e010007306e,0x80041c050d00200,0x5f804001ce008680,0x1070048d0080041c,0x1000830020280400,0x500800438010140,0x2028040022c008,0x48c010140200126,0x4002461900a0100,0x140200125044050,0x21300a0100092828,0xe7040050080049,0x19804001ce318040,0xe60503300800494,0x1804002481980400,0x6712c02000e70503,0x4001ce23004001,0x3983c0080039c2b,0x3401000738780100,0x10706802000e60,0x401000838027e804,0x412008004180104,0x39b0008040020e0,0x41c1f00402001,0x8040020e0b80201,0x5d00402001070100,0x20a0c80201000838,0x2001070640100800,0x201000838a40080,0x98010080041c140,0x8387c008040020e,0x80031c100040200,0x20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_3 : LevelN true n26_T 6 n26_d6_3 := n26_g6 (decHints n26_P 308 [0x1f109f7c7cd12df,0xdc1df221df19f01f,0xca0f87f7c7c6c29f,0xf62f6bf77f67f7c7,0xdf00bc5f9cf08ca5,0x1ebb6bbbbb97f883,0xa53df6d59fbb8c0b,0xdf133df000f1df00,0x28f6d163df8cf433,0xfec1dfcbf6db53df,0xd58f03fbe1df6df5,0x6d73f008d0df9bf6,0x9fc53df02f2e6d00,0xe12df633df6d6d6,0xe53df1f1df0d53df,0xfbbf0f53df0cb8b,0x3df9bf12df8d0dfa,0x3df16f022df9bf26,0xd8f122df58fc8f06,0x763df60f8bf73f9b,0xf0a0f9b0c7fda3df,0x64fa0f9b0222df06,0x3df99f322dfcbc4f,0xcb2bcbcba7f75f95,0x76f64fcb2b2b001e,0xdf2bcb2b66f753df,0xb2b00cbcb2bcb422,0xaf853df5cfbb75f2,0xf9b0cb6c522df2b5,0x5f9b2bf7f6cf5fa0,0xdb3cfa0f9b00d9fe,0x9b6b6b001edb6bdb,0xa0f9b006af2b2bdb,0xcb6bcbcb36f17f2b,0xf9b17fcb6b6b001e,0x23f722df2b9b453d,0x1df0067af822df00,0x3f1df7af0922dffc,0x1df02f02f6d6d6e0,0x1df8af2e09f1dfdf,0xf1df5f1df884df3f,0x6d0607af00684df7,0x1df6d6d083f02f0e,0xf1df0d1df01e6daf,0x6d6d3e0af1df1e05,0xf481df743df963df,0x2df6d433df2b133d,0xc4f55f58faf1dfa2,0xdf6d073fb22df27f,0x73df6d069ff4fe73,0xdf6d74f581df44ff,0x8e023f93f0d6f083,0x2f02f6d6d]) (by decide +kernel)
def n26_d6_4 := decStates xRoots6 wBank 10 48 [0x41c0b0040200107,0x40020e370020100,0x40200107054010,0x60c002010008380e,0x106044010080040,0x10008382e008040,0x4480080031c17120,0x1000738920100073,0x4f08c02000c711c0,0x4001ae11804001,0x39c230080039c23,0x8010009190e0100,0x2c04008004c4110,0x918160200400242,0x80039c113640200,0x728c4010007a8800,0x402000e718802000,0x1ca0f004001ea22,0x5d0080048c1e0080,0x222e80400246190,0x2000e51d002000f5,0x340c8040024a3a00,0x4942606402001253,0x40024a7083201000,0x6402001250401900,0x1103201000929500,0x1254d81900800494,0x1000928160c80400,0x5200800494261480,0x1ce6d004001ce080,0x10080039cfe00800,0x4e0884c010009193,0x80039cc0008003,0x7381c0100073962,0x1d80200]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_4 : LevelN true n26_T 6 n26_d6_4 := n26_g6 (decHints n26_P 227 [0x3fc5fe5fa43dfd3f,0x6000ff1dfc22df8,0xf36fe2facd22df06,0x1dfe22df2d1df097,0x9bf1e0b84df3e07f,0xcf0053df273dfb7f,0x6d6d5e07af008afd,0xdf6d1df2e002f02f,0xf60f096fbb6e0ef1,0x1df421df09af2b0a,0xf0dfef0df001df7d,0x22df0010f10fa0ff,0xdf0a0f92fbc510ff,0x1002df2b373df032,0x8f2b6c5bf2b521df,0x6cb11df1e2bbdbdb,0xf2b6cc1f83f2bd9f,0x9b473df132df2bb5,0xf6f7bfa0f6c232df,0x621df1102df5bf00,0x501df9b6c801df9b,0xf9be63df2b2b8d8d,0x9b57f2b9b52fde0d,0x202df2b2b9b332df,0xb6cd01df9b821df1,0xdf9b9b8d8da01df9,0xf6c9bb2f86f9bf63,0xba21df1aaf9bb01d,0x7f7c7ca0f9b6c2b6,0x3df2b2b932df33fe,0xbf693df2b7a0df59,0xf01df49fa93dfbb4,0x11dfdbfb93dfbb0,0x10fb33df6ca32df0,0xc6c0111df143df6c,0xb2b793df6bb32df6,0xf02bc32df0c93dfb,0xe32df0bd32df9ba0,0x90f09b893dff32df,0x11df2bb11df9b60f,0x9ba0f012b142df02]) (by decide +kernel)
def n26_d6_5 := decStates xRoots6 wBank 10 48 [0x2000c738402000e7,0x4e15004001ae1500,0x80039c2a008003,0x60882001000918f2,0x80039c930080039,0x63a6e01000738b80,0x402000e709002000,0x1c63e004001e67f,0x28008003cc7c0080,0x6385001000718,0x703003000e700c3b,0x6001ce09806001c,0x31c0500c0039c060,0x18007380201800,0xe72b803000e701,0x13006001ce2e8060,0x40039d2d00c0039c,0x3816018007382001,0x272500029c94000b,0x166100008699e001,0x50f8010800043401,0x74820008400021,0x384d000e7150200,0x6268005389a0016e,0x280029c792a80039,0x1ce009b60019e5,0x4010e00031c120e0,0x4000738021c00067,0x6306438000e505c3,0x70001c619070001,0x11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_5 : LevelN true n26_T 6 n26_d6_5 := n26_g6 (decHints n26_P 318 [0xbf0311df9ba0f0bb,0xf411df011df2b2be,0xb1006d6d0b0b2a3d,0xd93dfbb242df02bb,0xb8f9b2b0411df9b,0xe06b0b5f6b591df0,0xbd21df190f342df5,0xf00f38f9b6c2b6,0x9ba3fe9f6c2b6b6b,0xb6c16f9bf21df12b,0x9b9b00f00f711df9,0xb9bf1f28f6cda3df,0x802df005f068f09,0x4df000e94df902df,0x2df9b6e0d02dfa9,0xdf9b3af0112df9be,0xb612df712df0b12,0x2df121df5b3df010,0xdf1f12df022df052,0x93f0cbf3b3dff21,0x2df822df000722df,0xfb4dfa22df092,0x61e0e22dfbb4df,0x4b3df121dfcbf006,0x1c4df0232df2b3df,0x32df2b521df032df,0xb02b1b3df0432df5,0x2dfc32df02b0aaf2,0xf7b3df0b0bc4dff3,0x42dfc32df2bd11d,0xfe11df8b3dfbb00b,0x2df142df02b0b21d,0xebfecf9b3df1024,0x7bcd521df02b9b2b,0x20f9b6c2b6b040df,0x59b72b5543f78f00,0xb231df5b5b546f00,0xfb0f7b1f0331df15,0xbb1f1e9778c1e7b1,0xb631df9b07331df2,0x6b731df7be3fbaf2,0x4f88f00a0f9b6c2b,0x1e0b6b0b0b2b0a,0x95b9907b05b0b1cf,0x7b005b990b0b005e,0xb0b90b8c0b0b99,0xb0e0b040df0b0b90,0xbb42df9b0b0b9009,0xb9009b0e0]) (by decide +kernel)
def n26_d6_6 := decStates xRoots6 wBank 10 48 [0x11900033d2e000a7,0x57808320007480,0x42d38388003acab0,0x20e0083826000,0x680c001290040913,0x483806000918083,0x1290041c0300042c,0x6000948320e01800,0x5c030003ac140700,0x2460081206000839,0x40010b0100903000,0x806000948080081,0x50c9030004a4140,0x1d620018001d6,0x3c13110003ac0e03,0x2200067002220006,0xeb08844000eb004,0x6112001d6dca7200,0x3b404224003ac1,0xa6098009184a098,0x30045304c0042c09,0x260020e9d026001d,0x241300125004090,0x6080020980086820,0x4c003b4ac04c0038,0x7484a52000768ec0,0x13b000eb06516000,0x1c6008d60019609,0x120bc003ac090bc0,0x7580217800658,0x30642f000e905c2f,0x2e001560bb74001d,0x118000ab4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_6 : LevelN true n26_T 6 n26_d6_6 := n26_g6 (decHints n26_P 227 [0xbb42df9b0e0b5b0b,0xf5b0b90b97b7b0b0,0xc1e7bdb0f7bd931d,0x2bbd7a31df1e9778,0x4b66b066777931df,0xf752df261dfb31df,0x852df47f21f5d51d,0x9bacf61f15f971f0,0xdfe6f21f79fe40df,0x2df161df552df061,0xccaf361df552df95,0xf915f915f9281df8,0x61f9391df5eda52d,0x1fa89f06692bada5,0xa665b55e4b07fdb1,0xb6994b4b54fdb11f,0xf952dfc51dfb9fa9,0xc9391dfa52df361d,0xf9181df8c04f65f7,0xc904df920f520f26,0x911f1314dfb30df6,0xfbf7955a20f5b51e,0x94f7c520f20f792b,0x2b0d0d949f0d72e9,0x44fa9fad95b7e90d,0xd0d2b4e0d7ad0d0d,0x5b7e90d2b70da6f0,0x2bad90dd6fa6fad9,0xd0d9dbf0d72e9ad9,0xf0d72e90d92b0d90,0xd0d999a90d90b0d,0xd91b0df]) (by decide +kernel)
def n26_d6_7 := decStates xRoots6 wBank 10 48 [0x3ac01070360010b,0x5a9e0005781c1b00,0xb80039c146ec003,0x758021700067812,0x3dbc000af0442e00,0x57a080015ede8005,0x40141400438c7000,0x1da2420a0019e0b,0x90180041c330180,0x160480c0024a008,0x60010e06806000ed,0x203000858020900,0x44010180042c320,0x868280080c0021a,0x18004340b0040600,0x80c0021c0c0020,0x407004060010e05c,0x3000678900300067,0x6d15406000e70900,0xc001da5880c001,0x7004092300041d06,0xa128007699a0011,0xcf0cc25000ed0,0x84a0021a0084a,0x10d2e425000cf05,0x12800738285c84a0,0x1d0502500125074,0x19e008247180087,0xb158003b4011580,0x538fc42000768,0x3b53a6f8003b473,0x24340007682e7c00,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_7 : LevelN true n26_T 6 n26_d6_7 := n26_g6 (decHints n26_P 184 [0xf25f1561f45f21f5,0x1dff6f4b60100125,0xb6d0b81df0bdaf54,0x1df64fed00c81df0,0x704df60f2b6d0b58,0xb6d0081df17fed0,0x172df6b0df0414df,0xdf0bb7f0781df0b0,0x14dfac14f55f0914,0xf0dafe2f00b1d3f2,0xb6d0b62df6d0b81d,0xb000b06b0c81df00,0x9919b0f641df4b00,0x1974fbb9111665b1,0xfc9f0c8f741df019,0x4df0b27f0ac00b75,0xbbf14df4b63bf091,0xdfbb024df00c0df,0x2dfbbf14df10bb1c,0x81dfbb024dfbb007,0x172dfacdaf6d00,0x7c7c9757ed84f6ac,0xc0e8c0b003e0b85f,0xb0b6c8c0bfcf8c6,0x1c41df7c7c97720f,0x6c0df7c91d41df6c]) (by decide +kernel)
def n26_d6_8 := decStates xRoots6 wBank 10 48 [0x3a4112486800129,0x6806800768223400,0xed0240d000e50,0x20081a0019a0901a,0x34003b4010340037,0x7682e06800768020,0x40d000e901c0d000,0x15a0090a0019a08,0x2d048d2000ed2840,0x1236000738c0001,0x7000af0046c000cf,0xe001ce4e80057b7,0x33c010dc0033c7f4,0x21b800739741b800,0xbb07434000e707,0x15e1d000558740,0x401048b20010e3cc,0x6800839c85900076,0x90140041c010248,0x200480a0024a008,0x42c01048050010e,0xa00216190020280,0x4050010d044010,0x21f0020280086828,0x10e040010140043,0x28008702e0080a0,0x4480140033c07004,0x2800738480280067,0x6d15005000e91540,0xa002523b00a001,0x104005001290c810,0x2318006782]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_8 : LevelN true n26_T 6 n26_d6_8 := n26_g6 (decHints n26_P 265 [0x2dfed7ce8f9582df,0xdff8f7c1e77c7c68,0x5fac7c651df7ce41,0xc7c6c4e7c117c7ca,0x1df7c6c17cf41df7,0x4f872dfaca51df05,0x1f2cf051df251dfe,0x7f351dff41df1e11,0x772df81cd6bf09f6,0x7f7ce72df119f53d,0x51df6c1251df7c17,0xdf6c351df082df14,0xc7c682dfed7c1551,0x4b7c2cf87f7c1e57,0xd0df751df115b15e,0xd0df7c777c7c17c0,0x1df7c6c17c851df1,0xc7c682dfed7c1195,0xb7ca51df29f7c117,0x681df21f571df02,0xcb6b4b6017b7c5f,0xe14df697f0ac0b4b,0xbbe14df1059fbb,0x1df57dc982dfabac,0x61df161dfb51df36,0xacfdc3dfb41df550,0x7bf5010c3f79fb4f,0x3df6dae3dfa892df,0xdf0792df7234df3f,0xe3df271df90f0c71,0x3df6d0e3df371df8,0xdf461df6cc04dffe,0x11fa6d1e3dfa0892,0xfa9bf9e3dfa8d0df,0x69faee3df58f2e3d,0x8f1b14df0f3df6cf,0xdf192df6d3e3dfa1,0xe3dfa5e3dfa6d4e3,0x1df7961df7e3dfa6,0x2b77eaf779977786,0xf718fc7f461df997,0xf7334dfce3df992d,0xf2f3df7134df1f3d,0xb1911fa66761df61,0x6fc]) (by decide +kernel)
def n26_d6_9 := decStates xRoots6 wBank 10 48 [0x3000cf00463000ce,0x28008660021a0086,0xed01033000ed0,0x233866001d664866,0x10e19c140cc004a,0x728006782e009ca0,0xcf4f4e5000ed120,0x7096001d60089600,0x39c1012c003b53,0x22300067812230,0x10ac0039dc0000af,0x74802158006781,0x41d21000af0102b0,0x20020e0200204800,0x409001070f80102,0x580204800838200,0x40031c470240039c,0x5808048009084604,0x39c1e024003940,0x54048006381c048,0x4000cf0a009000e3,0x738ee0015e0087,0x33c59000a71fc590,0xd000768020d000,0x10e1e01a000eb01,0x900067808008240,0x40b010120012908c,0x100076a7e0900076,0x670a812000cf0781,0x24001d60e824001,0x33c28048003ad40,0x1380080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_9 : LevelN true n26_T 6 n26_d6_9 := n26_g6 (decHints n26_P 288 [0x65b14b4b10e4b14b,0x4f11fa09114b1e16,0xa66faaa7ffd3dfac,0xfc9f76f5eda5afa,0x3dfa6ddd3dfa5cf2,0x2df7434dfde3dfed,0xedf5f11fa001ac89,0xe3df1992df5eda77,0x40df60f961df61fc,0x61df00f8c5f7fac3,0xe61dfb61dfe5fa9a,0xeaf7799777c61df7,0x1df7774cf9972b77,0x4ba977b61dfd9fa6,0xf08f25ffafe61df6,0x4dfbbfcfa9f104d,0xd440df9b08fa6f2,0xa0f4e10f550771df,0xd2b4ebd11001e10f,0xa61df60fa71df1eb,0xbdbd8c60fbd08f8c,0xf3df1e8d9b4e8d11,0x8d60f60f8d0bfbc5,0x1fa71df8dfaf6c8d,0x2b4e0b10b0971dfb,0xf9b4e00f11001e0b,0x71df60fc04df1e00,0x103cf00bc60f00f3,0xecb116b7a106b050,0xd71df60fcb90f6b3,0x1df60fe71dfad3df,0x1fa00d3df60fcbc7,0x5ed00f9ba8d36f01,0xa0f590fa2df9b00f,0x71a91df0b2df10f0,0xb1a71b2df9bd2b19,0x8d9b1a71b2dfa8d9,0x81df007b0b02b1a,0x15fa00f9b11234df,0x5bbc2dfa00f9b11]) (by decide +kernel)
def n26_d6_10 := decStates xRoots6 wBank 10 48 [0x1000cf12401000cf,0x16438020019e2380,0x10b04404004004,0x8008485802002,0x44d90040042c0b01,0x19a200020019e0,0x41e0040033475004,0x800679600080067,0x4f15c01000cf0380,0x20019e3c802001,0x33c5f0040033c8a,0x3a00800679160080,0xcf16001000cf0,0x6138020019e18002,0x40035c1d0040031,0x6383a008007383a0,0x1000c715401000,0x1963f8020018e2c,0x280040032c860040,0x19e0202e00800870,0x305c0033c0412000,0x94b820b8006784,0x5c003b40b010170,0x67b840b8007683c,0xc17000cf0a81700,0x1d60e82e001cee,0x5c405c003ac2805c,0x792e0011e4b00047,0x2f1a4002aca90008,0x11e4c00047a82001,0x20c00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_10 : LevelN true n26_T 6 n26_d6_10 := n26_g6 (decHints n26_P 309 [0xf21f78f090af1901,0x115b16e95946f092,0x9b61dfac981df1e9,0x9931df99ac83f08f,0xea900111facfa2df,0xff9fa6f3df991e15,0x1e15ea3c3dfa9aab,0xca86f0bfa7f3dfaa,0xfafaf199a4c3dfaa,0xbcc2df88f09981d,0x1a11f656f614fac,0x1e15b5b11fb5b1cf,0x1dfb81df35f2b2df,0xdf781dfac914df08,0x2df63d18001e1414,0xb1e05b5e04b1bbdc,0xfac94b4b115b15e4,0x5e04b9a133dfc71d,0xc71dfac94b4b005b,0x115b15e4b9a133df,0xa8cf271dfac94b4b,0xacb14dfaa1e15ea9,0x10f099aa28f371df,0xa0f56010f0a0f500,0x192b1971e91df9bd,0x1a7a8d1a9b1a7a8d,0xb02b0b000b01a9b,0xf07bb81df02b0b60,0x9b1115fa00f1c81d,0xa9b11434dfa00f1a,0xba2f10f665b6e4b1,0xb665b12e0b4b0b0,0x571df665b2e4b96f,0x20f55720f720f9cf,0xf577181df7cf04f7,0x665b11e4b6b7b920,0x665b6e4b9af771df,0xcf0df10f]) (by decide +kernel)
def n26_d6_11 := decStates xRoots6 wBank 10 48 [0x3000cd04483000cb,0x16038460019e0c84,0x8c003341108c003,0x738480200067828,0x4c04000e91540400,0x1d22e008001d24,0xaf114002bc0b100,0x4828a100076a8400,0x1e000e90c919000e,0x15e3683c001d2190,0x5050a5000ed29400,0x76530005694a0015,0x3344f000ab13c002,0x40c8006699c0c800,0xe53d019000cd0a,0x579320014e440320,0x40e2080039d43000,0x79ac0015e6a80057,0x390008f03839000c,0x1c001d658000578,0x3ac2c038003ac11,0x4e9280057822e280,0x33cce0008f34c002,0x215000658f215000,0x10002bc570008f04,0x14e0ea8a001cea,0x40029cd1000a7350,0x51]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_11 : LevelN true n26_T 6 n26_d6_11 := n26_g6 (decHints n26_P 455 [0xbf10f00fb4ba4e4b,0xdf10f0070e4b94b2,0xb55a0f004d2dfef0,0xdf10f00fb5554b4,0x10f005b0e4b94bff,0xe97d2df7999001df,0x9b8fbd977c91df72,0x5b19919997997997,0xbdb31df91d91df19,0x9091dfbd92e19b5f,0x1e9110b2df919199,0x1dfe91df2e17d2df,0xdf95bfbd9c61df54,0x99bd99441df99b40,0xf8da772ea02b6b51,0xa774ea7a7a7a901d,0xaaa7a7a7aa01df8d,0xb01df8db9fa11aa1,0x1aaa291df8da111a,0xaa1a15faa15faa01,0xc01df8da8f3df8da,0xaaa8da15fa050dfa,0xf3df2e1aa111b2df,0xa050dfad01df8da9,0xf3dabaa8dafc3df,0x5ed15fed391df577,0xdfe01dfcaf15fed5,0xbaa9b9ba5d72f281,0xb00110e0b4b90e0,0x110e0b4b90bf01df,0xe4b94b011df0b00,0x10f72b111dfbc007,0x3e0b7381df00777,0xb891df8d0b481df0,0x991df10491dfb1f6,0xa6b05a91df16b7b5,0xbbaf491df96b91df,0x1df971df665b13e4,0xb9b0961fa4b59121,0x961fab1f61fa504,0x6b7b5e91df104b9b,0x60fbbbb11bbbb64b,0xb2bbbbb581df002b,0xb4b1e0bbbbb60f2,0xb6311df0b665b10e,0xba0b0b4b0b0b2b0,0x11e0b411df0b00fb,0xf0b1af0b6614fac1,0x224df0b0bac14f14,0x779b72b64b6b00cf,0x95b2e4b7681df007,0xa90f4b90fcb641df,0xf7a794b4b5b2e4b9,0x91dfa974b6bf71d,0x74b99]) (by decide +kernel)
def n26_d6_12 := decStates xRoots6 wBank 10 48 [0x1000e307411000e3,0x55a34001564402,0x3a4ac0880038d1b0,0x60a000748500a000,0xe902c0e000f919,0x11086001f20581c0,0x5c633c2210c003a4,0x783a00a8c6791400,0x135cc71600135cc,0x19e18002a399e2c0,0x10085a31c014205a,0x1e0a802010b48380,0x145a33c010185a3,0x467808008b467802,0x4020b4c74240116,0x1694e120041698e0,0x42d2ac2f0b4ab0e0,0x585a5781a1695a6f,0x40b4e908c2d23c2,0x5a5683c1695a058,0x20b48f0a82d23d48,0x3a1694e7305a47a1,0x274e72bc280b4ab0,0x6009ce678ee7395e,0x8294682a71c8f09,0x538061496e008380,0x43f070293ac030a4,0x2c0e05275]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_12 : LevelN true n26_T 6 n26_d6_12 := n26_g6 (decHints n26_P 336 [0xbb781df001e7bbbb,0x881df002e510f10f,0xf7034df72ea10f,0x134df74ea7a711df,0x5fb53ea7abbf00f7,0xa7630dfa9bf04df5,0x5f11aa113ea291df,0xdfa16f00f741df1,0x15f00faaaedaaa15,0xa150dfa99f00fc9f,0x1df1774c403df81e,0x1c91df61f991dfe9,0xfa71df761f74cf1e,0x91dfd2f981dfb11d,0xdf891df761feaf76,0xdf61ff3fb91df631,0xc770f61fd91dfa31,0xf91df15f57e03df4,0xb71df1e52a1df61f,0x1f753fa81dfc11df,0x4b6ac62e61f7eaf6,0x4b4b115b15e4b65b,0x19a4a1df5a1dfac9,0x1df4e023f093f5b6,0x34df834df6a1df7a,0xa1df09a1df0b0007,0xf4b97a1df934dfa6,0x8ab884e08f1df093,0xb90b9000b5b2e06b,0xe81189885b989885,0x5b19988005b58a91,0x1992b99889889888,0x11aaaba8a8a88a81,0x5b580b005b0b8a88,0x110080b5b0b0088,0x1aa8a1e811aa880,0xb616b050106b4b0,0xb0a8fab174df005b,0xb2b7b4df6bf44df6,0xdf9b4d4df6b9b6b6,0x1df9b24faa1dfea1,0x5df2b2bb3fccfba,0x5505df770df4]) (by decide +kernel)
def n26_d6_13 := decStates xRoots6 wBank 10 48 [0x10042936c5e0a4b7,0x7a6f07e0085267a0,0x35c011f49f004441,0x60e2925db90008fa,0x7c021eca70087b2d,0x419ee48fe009bc4,0x40f004f933c1b055,0x79d0e515e079f247,0x2b2edcc1bc4e72ca,0x1ba0b0022d99e1d2,0x73a1cd2bc260045b,0x65695e01804569c,0x87229c021c8b70,0x8a2838062894e,0x8e703c5123c0702,0x18760118e01b9c0,0x40235c030ec0233c,0x38061d804738061d,0x600c0239cbb008a,0x47386801804738,0x704803008e701403,0x60119e008060118,0x39c0100c0235c010,0x6018047380201804,0x8e701003008e705,0xc806011ce570060,0x40239c1900c02394,0xa401]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_13 : LevelN true n26_T 6 n26_d6_13 := n26_g6 (decHints n26_P 265 [0x81ffb2dfb45df8b0,0x6f601b54fdb54b53,0x34dfb6f54b5389fb,0xbdb4b1df9b000335,0xb1df1b1df9b6b6bd,0xc18b02602b2b34f2,0x5b051fb111619c69,0x5b1df5b5b15b5b01,0xd82df887b7b5b010,0x55dfa45dfa7b1df5,0xb103b755dfab2df0,0xdf964df9b6b00179,0xf1006b9c4df9bab1,0xb1df9b6c2b6b0048,0xc2b6b6b2b6bcbcbc,0x1e02b9b32fbb1df6,0xf068f06b6b9b6b2b,0x2af02c1df6002a,0x5bfb5bfb2e5b0,0xf07b0005b002c1df,0xa02df2e068f04c1d,0xaa1dfb94dfb34df,0x2df68f6e04c1df0,0xc1df05c1df6b3e0b,0x4df0c34dfc12df0a,0xf6b093f00cc1df86,0xec1dfe54df9b122d,0xf1e02af00fc1df00,0xcfcb4dfd34dfb22d,0xcf0009f1df4c1dfc,0xdfcc1dfec1df000d,0x8b6e06d54dff54,0xfdcf2e0c22df2af0,0x2b9b6b332df06d1d,0x4df0f34dfc32df2b,0x6b044df6bc32dfc5,0xf044df932df1e02b,0x4df2b00da1dfa32d,0xdf00d1df06c1df54,0xb32df6be32]) (by decide +kernel)
def n26_d6_14 := decStates xRoots6 wBank 10 48 [0x3008e773c03008e7,0x4718060114e3700,0x704c0091a044030,0x400838060048d002,0x4c02468011100237,0x1a884011e6008a60,0x40236c011080236c,0x5002178046d80235,0x245801070360091,0xc0121c008ca030,0x606806008fc0043d,0x4870100080c0121,0x18024383f004060,0x60080c0121c0b002,0x5815004060091606,0x123810802030048,0x4060091c02c01018,0x11f8668044f83000,0x5e204022f47e2100,0x1a011f8008e6011,0x2370010340237434,0x2068047e0020680,0x8ed0200d008ed0,0x20b01a011da1f81a,0x140237421034023d,0xb002360046f0024,0x22dc0101465009,0x11bc0086e011bce8,0x50f402438ba0dc0,0x2a0087a0120e008,0x235c070043d00907,0x2e88046b8022f00,0x3a008bb0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_14 : LevelN true n26_T 6 n26_d6_14 := n26_g6 (decHints n26_P 160 [0x9b6b2b1e06b005f0,0x9b2e093f005f006b,0xe01e9baaf9bf32df,0xf9b9b08c1df9b9b1,0xd64df9e1df502d1d,0xf054b534e6fab47f,0xdc52df26fcf1df07,0x44fad9f4fd52df90,0x1dff2f45f5d6fad9,0xddd1dfb62df17fad,0x1bff2f1bf6d6d4d6,0xfd84df40f6d6a1df,0x85f174f1921e2fd3,0xf0e1df372df472df,0xfa5f40f95fb6f0d8,0x1df881167f81b72d,0xe1df7e1df4e1df5e,0x3e1df2e1df6e1df1,0x116bf19f09f8e1df,0x1df082df77f01f7c,0xf16c4e1df01f6c3e,0x4b6c8e1df16c5e1d,0x4df03f2c5f0d0df1,0xe1df259f97fdb027,0x1df623f060374dfa,0x5e82df008b8b008f,0xb4f]) (by decide +kernel)
def n26_d6_15 := decStates xRoots6 wBank 10 48 [0x243808004050090e,0xa0121c1f8020280,0x4050090e058010,0x40a802028048b036,0x91c084010140245,0x28048e04c0080a0,0x4b6014023e43e004,0x18046f0a8028047c,0x23784b008b70046,0x2158046f002230,0x2008c70102b008f9,0x3c00878011bc008d,0x480239c01068023,0x60aa94008048b02e,0x40233c1f0040231,0x7383e008046b83e0,0x10091907c01008,0x68c4008046e81602,0x1008dd1d401008d,0x20e3a002011ba0f0,0x1009070540800402,0x1c008046780e0400,0x8d703c01008cf1,0x21f8020120e45002,0x5c070fc010090705,0x8046b8b0008046,0x41552c01009070c0,0x8046b8cc008046b,0x1605401009070540,0x20e0d82a00804838,0x1009070580700402,0x4e008046b8360380,0x8db1f001008db0,0x43002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_15 : LevelN true n26_T 6 n26_d6_15 := n26_g6 (decHints n26_P 221 [0xee1df474df192df0,0x4df06d9d574df06d,0xffe1df774df26d67,0x1dffe1df874df203,0xdf0e1df6d974df7a,0xde1dfa74df73fce1,0x2b9b7292df23b69f,0x392df23b8bfce1df,0x4b124c7f2b502df7,0xf21f1df0106fb6f1,0x3be5f2f1df2f7f40,0xdf7c92df3bd92df2,0x1dfd9f2f1df2b502,0x1df6e023f006609f,0x64dfb74dfad1dfae,0x36fb6f1b3cf01bb,0xdf1df0007af00,0xe1df08af2e09f1df,0xc64dfc74dfbd1dfb,0xb2df0008b3e06000,0xf2f1df40f1923b15,0xe0dfd74df1a33b83,0x3babfe74df1a33bd,0x6e7f19b2df86f1a3,0x2df60ac1df302df,0xdf06066006093f04,0xf060d64df1b00302,0xb1b1293f0060ac1d,0xdf6040f11b040f14,0x8b642e01b8b00302,0x755df011008b61e0,0xf14b12e9f40f1a1,0x8cf4]) (by decide +kernel)
def n26_d6_16 := decStates xRoots6 wBank 10 48 [0x1008d60a001008db,0x3c24802011bc0b80,0x40237847004023,0x46b8ae008046f10e,0x7c1f008a7054d800,0x4f92e0113e4b0044,0x9f1a4022eca9008,0x7810118046793001,0x23008cf0fc23008c,0x1f210846011ae0b0,0x1100022dc5c01002,0x3c011f2368c4011f,0x8e513c022ec6d0,0x44f8720113e0a032,0x89703c0223c5700,0x7c8360a804638cc0,0x43008f902c0e008,0x10de5e81a3797a11,0x30eccf00c3b23dd,0x176678025d91e038,0x32bc0600caf05401,0x6478240194e0280,0x2bc070040333c010,0x65395c0195e02006,0xca7098032dc1400,0x194e120064784c0,0x1b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_16 : LevelN true n26_T 6 n26_d6_16 := n26_g6 (decHints n26_P 336 [0xb00028f40f1a170f,0x192f0af08b8b0008,0xfff1df4e056fb6f0,0x2f10f4b0ef1df023,0xbcd9cf74b96f10ba,0xb7cfcf1df52d2df3,0xf4ba0f4d2df9af14,0x19d2dfa0f5a0f5a0,0x2df01b5f21192b2,0xdf1a9b357f1a2b30,0x1df5cd2df70f7b01,0xaf1df3e2b00e0,0x1af10b21211df14b,0xdf5fbfb515b5b100,0x1dfee1df06600402,0x2df0e64dff74dfdd,0x8b1e0302df1e040,0xe1df08b004433220,0xe0f64df084df1bff,0x3df4c741f0302df1,0x41fb11df502df170,0xc11df502df5f03df,0x5f0068f2e03b13b1,0xdf0c02df005f0000,0xe0663e005f1e0d94,0x4df006b060ac1df2,0xa4df9b812df4af0c,0x2df1e0e12df06be,0xdf009b9b2b2b0008,0x93f67e0922df0822,0xf4afe12df2af0006,0x93f0006a4dffa4d,0x600eb4df0d22df,0x6b2b9b2b06b93f0,0x9b1df632df5a4df0,0xdf6b48f532df2b2b,0x2df2b2b022df0902,0xa22df0e2b222df71,0x2b3af2b1c4df000,0xdf0212df009b2b1e,0xf22fa02df002bab1,0xc2fb22df002b122d,0xe2bb32df9b2b6b6b,0x2bd32df312df9b1,0x6b06b0006b2e06b0,0xdf000b02df006b00,0x6b9b9b2b2b0c22]) (by decide +kernel)
def n26_d6_17 := decStates xRoots6 wBank 10 48 [0x70440328c1800ca7,0x1e0099e4f8024a13,0x42033c1f004203,0x6c944008406c81e,0x78010810d1500108,0x402000840868101,0x4013a08f03c2023c,0x48722693e0089a4f,0x1f74c7f02c0e134f,0x10009b667802551,0x10e0cf020010e0cf,0x32a68021c19ea600,0x38642e404004643,0x5ba5e3f80855972,0x38de3d8f52e45e75,0x5a7071176008e0a,0x4c468080041c131,0x781e2611e038020e,0x41e80c4a4661309,0x100083806216040,0x4030bb0581c030eb,0x187c802380186f1b,0x10010310b0101a0,0x20c008008188c810,0x100c3ad4f0040c37,0x6176748185d82c0,0xc2ec45030bb100,0x401c061d64d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_17 : LevelN true n26_T 6 n26_d6_17 := n26_g6 (decHints n26_P 315 [0xdf16b148f632df2b,0x6b6af812df2b0c02,0x6b002b9b0d22df0e,0xf042df8b1df3e09b,0x9b054df432df144d,0x1e0d02df06c4df9b,0xff94df242dff12df,0x9b5b4df4b4df612d,0x2df0ba4dfaa4df9b,0xdf9b9b132df1e0e2,0xf46f6078f66e01a4,0xd2df5b4b5b4bbc2d,0xb221542df5b95b10,0x723b3b2233735df3,0x3b22231df73b3b22,0x722723b3b223b3b8,0xdf197542df9331df,0x835df11d2df17642,0xf2df5b05b51fb100,0x711642df875df13,0x5b5b442df1005b,0x5bacac0e5b0066,0xf4c7baf14b88f601,0xb631df742df1803d,0x2df9842df91cf601,0x3b22969a42df0994,0x23b3b223b3b4a2df,0xdf70e3bc42df1e27,0xc303df75a2df7931,0x2df3b3b4c4c774c4,0x2a31df77d42df7c4,0x7222b2b777e42df2,0xf727272227f42df2,0x7152df1b2772b31d,0xc31df252df8874c7,0xaf4df5a82dff82df,0xfb82df352df160df,0xe5b555be40dfdf4d,0xb55b05b8e2df0fb2,0xf5b8b05b5b352dff,0x60dfc82dfd5f060d,0xf22abe82df452df1,0xdf5b8b2df82fbcd1,0xab99cd2df270f652,0x5bd5fab58c32b259,0xfb]) (by decide +kernel)
def n26_d6_18 := decStates xRoots6 wBank 10 48 [0x380c3e40f0308f,0x25b91e0f0885c83,0x540132ec12224af0,0x2099e60b0a6099d6,0x6c010f01336c5002,0x28002099b6680265,0x48f0201000413434,0x19da3b0265e81e09,0x2b0fc422ac160401,0x136092765d82c211,0x3004351acdb15d1d,0x23599600812359b,0x36c070046b36c080,0x60905e5d8020485e,0x582f2ac080042f32,0x333aa4f81e6591e0,0x41c0d91a200df2ac,0x30f62286c5d80e00,0x3c1fc0e0e5d733dd,0x5c6f0021e85c67a,0x7020010b8cf00409,0x301715e0d8021719,0x2382e2bc160b8af7,0x60d85c57bb21715e,0x447f0055127dda1f,0x108215ea]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_18 : LevelN true n26_T 6 n26_d6_18 := n26_g6 (decHints n26_P 227 [0xdf0fbfb15b5b15fb,0xffbfb566fb0fb9e2,0x4c2fb652dffb452d,0x1e37339bab7733bc,0x4b661e4b00b9f737,0x52df752dfa4b4bdb,0x2dfadb7b999d1df8,0xfbf22cdababcd92d,0xdf15b52df1945df7,0x5b5b11b25df13d2,0xdf10f2df101ae2df,0xb5b1fb71b52df375,0x65df5cdfb77fbfb5,0xdd52df0d2b770dfd,0xa70df90e0d90d5b0,0x33c70df2e3b9995b,0xcfad3bc70df3b3b,0xb75ba9f3b23cd98f,0xd995b5bf52dfad5,0x75b99a6f823ab9ad,0x9995b5b162dfad5b,0xb666fbfb95ba70df,0xdf0fbfb15b5b155f,0x262dffb5fb05b8e2,0xfb5d4dffbfb362df,0xb5595b0d8644df0e,0x110264c36b6b8832,0x9b01023762df25f5,0x2b]) (by decide +kernel)
def n26_d6_19 := decStates xRoots6 wBank 10 48 [0x30055233c015489f,0xc87034ed80c7c83,0x1a80633c070043d0,0x4768020d00c6e802,0x601a018f90201a01,0x31bc03834031f83,0x41f0040633c01048,0x80c678c20080c67,0xd05801018cf03c0,0xc6e83004002032,0x7020010190e4b001,0x380d80e0080c8700,0x18af06007004064,0x4578480400c6783e,0x18cf03c0623c4e01,0xb016031da0d82a0,0x649506020063b4,0x79a20317a0c00e04,0x1048e33780f2308,0x2e2b15e008ac4f8,0x11f88437411158ab,0x87e0103f1087680,0x27cd0478bd01c7e2,0x26e8747b972008e6,0x43d034cd0046503,0x697a00812069ba0,0x4dd02001034cd048,0x5802069ba0a80206,0xd334210040d3741,0x36008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_19 : LevelN true n26_T 6 n26_d6_19 := n26_g6 (decHints n26_P 223 [0xdf03a2df0b23dcd4,0x1f50df03dc0f2ad1,0xdf02b2dfcc2df70f,0xf119ca62df10bbd1,0x2dfe62df0b0b4e4d,0xf001cd1dfc0facd6,0x2df24afd62dff62d,0xb00dc2dfd62df2a6,0xbb62df565df000b4,0xbe2df051fb1115b5,0xb5e4df5b1619c601,0xf1711dd1dff62df5,0x7f2df3f4df11e62d,0x65df51f121bf00b0,0xdf1812dfd62df2c3,0x15b15b5b615b6641,0xb5b1615b6015b05b,0xfbb7b0205b115b15,0xd07ed051dedbb1da,0x2dffd1dfbb6e4dfe,0xb3d21ebbededbb17,0x50941df3b7c277c5,0xb1dfab3b7ab7fcf3,0x118b41df7783b3b7,0x72df13b11e1dfe4f,0x1cd2e1df572df116,0xdf01ff41df53d40f,0x182df1a72df11772,0xac13e1dfc72df1e1,0x1df1187e1df282df,0x82df11ac8e1df18a,0xf6e1dfd72df113b2,0xe4f972d]) (by decide +kernel)
def n26_d6_20 := decStates xRoots6 wBank 10 48 [0x1034fc01c01034dc,0x1a769820693a0380,0x27455034bd01c080,0x24e82a0697a1201a,0x34ad0580d2b4c203,0x429ba0d81a5691c0,0x4080048533401024,0x382c3615e091a45e,0x1194d707401194d,0x15e13802329ae180,0x709c08274e70209d,0x7e00aa64f9784e95,0x33c080043733d531,0x406e738105d06e,0x143d438017709f0b,0x8781e99e038020,0x43d33c490043d33c,0x783a0087a6781c00,0x10f4cf0c0010f4c,0x3bc6b802ee91e138,0x62dc011789705401,0x3c5bbbe2f16e130b,0x7808f0905e25c0b1,0x2489361d3c25d802,0x43a26c090e8bb00,0x108745d8101d1560,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_20 : LevelN true n26_T 6 n26_d6_20 := n26_g6 (decHints n26_P 184 [0xf572dfd72df7c7c,0x1f88351dfc72df84,0x7c7c3b3b7c7c1110,0x1f72dfd12dfc72df,0xf72df1101f1651df,0x101f83b01f1551df,0x1fb72df13b01f11,0x13b01f01f1113b11,0xdf531213b3b17c7c,0x5b382df15b15b751,0x4b0482df01f4b15b,0x1ec2df15b611135f,0xdf0b407b06fc2df6,0x605df06882df6782,0x61063a2df24c3110,0x8b040066004b614b,0xdfabc52dfab8b000,0xb8b668b8b1e08e52,0xb3b3333b911914b8,0xf9e1dfb82df33533,0xcf7dc35d51dfa82d,0x79fc82df3353ab8a,0x51d55c82df3e4df7,0x1d5]) (by decide +kernel)
def n26_d6_21 := decStates xRoots6 wBank 10 48 [0x7005e327c017889f,0x3c798fe0d802f219,0x390b22f401048b23,0x480a7c81e4691e,0x14de0046a014cf15,0xf8020299e008240,0x40533c610040533c,0x482c0080a6781e00,0x1014d928801014d,0x101f00202a1a2a0,0x543808040010150d,0x202a1c038100080,0xf8010151c06c070,0x299e0f80a5780e,0x148f138052bc2402,0x768360a80a6781e0,0x26014ed0fc26014,0xa768ec0297a0b,0xf01c0118cde0581,0x13e09096578027d1,0x32f53e12cbb0044b,0x3caa002381bc0809,0x44633c22004703,0x2159f20b08c57810,0x78040042b3640402,0xb0565780e008566,0x401024c70382b2e4,0x68160200204a320f,0x1d401024d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_21 : LevelN true n26_T 6 n26_d6_21 := n26_g6 (decHints n26_P 303 [0x8b0515dfa5312340,0x1f5b3be95df025df,0x5b5bff2dffb1e5be,0xfee2df5b0415dffb,0xbe1f5b005b5b8f2d,0x5df2a2df3b25b115,0x5dfa461df3bec23,0xa8b805dfa2ae1df7,0x5dffbbe1df905df,0x65b092df10db2dfa,0x2c2dfb05dffb5b6,0x1e2c05dfa1492df1,0x723b745df3b3333b,0xcf7de1dfab3b3b22,0xb3b7c2df3b3b1e26,0x18f722723b845df3,0x92df555dffbb15df,0x55dfb55dfd15df74,0xdf0d05df7592df16,0x2dfe05dfe12df692,0xbf05dfaabc15df09,0x115df9b06b015dff,0xdffb1e15b5b192df,0x2df10215df511003,0x1f66100119f2dffe,0x692df15b5b592dfe,0xf315df37111ee1df,0x372df1fe1df0af2d,0x92df9b472df76b9b,0x5df3bf95dfa15df2,0xb1ab392df0a5dff1,0x4b11614b63e4b004,0xa0f1df792dfac94b,0x5320892dfcb17b9,0xa15df7a57a11f1df,0x2df1240f240f174c,0x2df2a2df3b251fa9,0xdfb92df3be92df0a,0xb7c2df3b3b1e2a61,0x81e2723b4b2df3b3,0xb61df72f1df80e3b,0xec874c4cc92dfa98,0xdf3b3b4c4c7a03df,0xf0004cf778788b92,0xdf3b218c2df7e023,0xf3b31c45df08ff92,0xf9]) (by decide +kernel)
def n26_d6_22 := decStates xRoots6 wBank 10 48 [0x1024d707801024dd,0x2e2c002049ae4500,0x40935c30004093,0x26d90c008126d84e,0x3801024de0a00102,0x348125d9520493e0,0x44f024bb2600927c,0x19360496e1c8124f,0xe024f914022024f,0x19e11086049f2058,0x50046a31c040046a,0x8539720094e4f82,0x55527c014089f0,0x21e19e040021e19e,0x64cc0043c36c1b00,0x578023b93e0f0785,0x4270207739c081dc,0x79863b9765e0ee57,0x5935c011649f7947,0x17a910b25d8b0008,0x701001068dd04059,0x20d1b6040020d19,0x3b4070041a378780,0x20347c81002034,0x68f90b004068f91e,0x180100d1ce3c03c0,0x41a36c070201a39c,0xf098]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_22 : LevelN true n26_T 6 n26_d6_22 := n26_g6 (decHints n26_P 204 [0x20320bf3b31d45df,0xf3b3120510103b31,0x371df3b3170f271d,0x3b2faff92df540f1,0xf3bcd3b3571df3b3,0xf3d5771df3b31204,0xf971df5312caf770,0x80f1a2df80f00a2d,0x2dff92dfb92df74c,0x2df80f74ca71df2a,0x1e05b4e09b71df2a,0x78c3b3b4a2df0066,0xf2b2b75a2df1e277,0xdf000328c1e74a2d,0x773b3b6a2df007a2,0x312bc77ab9bab1e3,0xb60f51c11c150105,0x1df453257c058b18,0xd00f5a1df3b312c7,0xdf24c30fd71df353,0xdf3d45dfe71df8a2,0x2dfca2df15fb0aa2,0xd9a2dfab53d70f9a,0x3dbc38d23dbc1fb8,0x60f79b1cbba2df3b,0xf6af9a2df90f9b0,0xba2df170df3b3d7]) (by decide +kernel)
def n26_d6_23 := decStates xRoots6 wBank 10 48 [0x6068bd02078068eb,0x1e4f8fe070345ebc,0x41233c1f004123,0x46703e008246702e,0x1001048de05c0104,0x913e0b8900919e0,0xaf02c04048f908c,0x117a9f8245e88009,0x122ec2a0489f0781,0x26785009176a00,0x50101f004cf05c1f,0x3e0091e0c83e0099,0x4cf0541f004cf0,0x60883e009960383e,0x1cfb004cf3ec0123,0x99e041380099e0,0x41b1240133c08124,0x408e0099e348024d,0x133c610100133c0,0x2c020026781e020,0x14242c020040050b,0x800a32040160200,0x27ce90049f0b0180,0x26688a0093e20002,0x201e004cd0207500,0x278024daac0093e0,0x40133c161740133c,0x280c8026681e57]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_23 : LevelN true n26_T 6 n26_d6_23 := n26_g6 (decHints n26_P 265 [0xbc00f9b5f50df00f,0x322aa2dfdc4ccddc,0x3f60f71dfea2df44,0xe07af0063f1df002,0xf3e07af9e03f1df8,0x3df04b1e098b007a,0xdf1c15119923b150,0x33baa33b0b2dffa2,0x70faa1e95df00baa,0xe0923f08af000aa1,0x4b95f1df2e04b91,0x23f6060006623f8e,0x4b7f1df2e0a4b1e0,0x1df60668f1df6e0a,0x11d2df1690d2df8f,0x3bcf1df83b81e353,0x15b3d2df1181df75,0xb4e2df5b5b0eb2df,0xb03c2df5b5bfb115,0xf5b3b2df05d2df95,0xb6d2df12e5b15b11,0x15b15b719c2df5b5,0x923b2df9175b15b1,0xdf23b6f40f019032,0xd2df1fb5b5b115b2,0x17fb1e15b1fb711a,0x711bd2df10efb11a,0x353232a17fb3e1fb,0xf8b2df870f33881e,0x1dd2df65b65b281d,0xe0af1df01e90005b,3]) (by decide +kernel)
def n26_d6_24 := decStates xRoots6 wBank 10 48 [0x70980133c990049f,0x500093ef38024f87,0x2680127d300049f7,0x40099e041600099e,0x6c1b0380133c0803,0x698024f858070026,0x410004db40c0127c,0x99e450100099e61,0xb0200133c5f0200,0x26783a04002679,0x70c008004cf16008,0x100098e138100099,0x41c300200131c580,0x98e0c00e04002,0x30180200141c2702,0x98e0a8c20098e1,0x48a7a40133c07184,0x7bd60091ef500247,0x1d004cf07557004c,0x2679a80093e0d8,0x70c159004cf16158,0x361800267bd80091,0x26c0127d5a0049f0,0x2ad80267ab60091e,0x380133c4e0048f05,0x6782a078026780e2,0x5ed004cf01c0f004,0x99e139780099e03,0x1b09c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_24 : LevelN true n26_T 6 n26_d6_24 := n26_g6 (decHints n26_P 238 [0x6d52df500b481df,0xc2df2064c62df006,0x2df15b5b14e2df38,0x524c315b9c2df15e,0xdf2cb2df4c3b35df,0xf3cb2dfbb24c2581,0xe2dfa9e2df4b8e2d,0xee2dfacacbe2dfaa,0x1f2dfacfe2df4b4b,0xb8f2df10e5b15bac,0x55df114b15b110e5,0xf119f2df12c2df15,0xbf2dfac1711655d,0x1d22df9a2dfd62df,0x111cf2df13c2df11,0x6e013b2dfdf2dfac,0xfa62df092df4e04b,0x2df2e0bf4df125d,0xb55b08e2df602df7,0xdffb65b6cc6fb0e5,0xfbfb1e05b5baf4,0xe2df00fb3b3bfb66,0xb35f40b7f2df0acc,0x5bee2df06681df08,0xb6161e5b15b0104b,0x2df105b05b115b65,0x41000c2dfdb2dfaf,0x62e0674b2df04061,0x2df6600600666060,0xf4df225dfb62df19,0xdf0005b600661e0c,0x2dfef2df014e02c1,0x1c2dfeb]) (by decide +kernel)
def n26_d6_25 := decStates xRoots6 wBank 10 48 [0x77b80127d5c0048f,0x2a0e8026baba0093,0x4c70841d004d70,0x60a860009ae2c2b0,0x180132c270540135,0x6d81014002658104,0x22004db140cc004,0x9b20581c009b228,0x1707c013382210c0,0x906780e2b8026f0,0x72bc1f1208f05c1f,0x2c478ec0b95e0203,0x4009f2209627c082,0x24e13e0412e4784e,0x3c082608f5047f05,0x38101199e0b08e5,0x8010cf0582323c,0x78084789c0215e12,0x43e41b0540433c0,0x2c058087480e2e0,0x42e42c0600801121,0x525c946021724d80,0x188ad02c402e40b3,0x62295e0408a5782c,0x2c452e416114af0f,0x1dc9193af78fe0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_25 : LevelN true n26_T 6 n26_d6_25 := n26_g6 (decHints n26_P 412 [0x3661e09119191900,0x7f2df06351b0b062,0xe5b15bac69a1df1b,0x15b110e5b8f2df10,0x14ef2df14af2df4b,0xe5bff2df10e5b15b,0x1fb1fb114b15b110,0xfb11b55df11003df,0x2df54c2df6b2dfa1,0x111e4c2e15c2df7b,0x8118f92df3b4c3b8,0x2df4c3b4c7c2df3b,0xc2e5981df9c2dfc4,0x3b7c2df4c3b554c4,0xf9e0a81dfac2df4c,0xef1df0002ab08a,0xb7b90b93e0ef1df0,0xb5b4f2df10f5b660,0xf4b10fd81df4b4b5,0x15b664bfc2dfec2d,0x301b0b15b5b6f2df,0xf0004b94b15b1660,0x2b5b06b55b00f22d,0x4df11762df5e2df1,0x105b5b11652df57e,0xf10011cf2df1f2df,0xdffb5b862df12f2d,0x4df11665df5b16d2,0xdf362df555d2df4f,0x152df22b13220ef2,0x92df51f703df1291,0x92b9951fb40df99c,0x3b2df7903df15b1e,0x72b72b72b72d7007,0x222b0a2df7a03df7,0xb7773b3b7774b2df,0x3df27222b2b1e72,0xe722bea2dfbd2b7c,0x722091df9bd97222,0x9971127272222b72,0xfbd9788911179991,0x799197991991002d,0xaa325df11192e191,0xeaa60dfa2baa60df,0x9a2b0512b05b1111,0x5b2df2bd92df112b,0xb3b2b73b8d2dfd4f,0x1b230e2b9d2df2b2,0x370df7e3b1183b4c,0x191df73b]) (by decide +kernel)
def n26_d6_26 := decStates xRoots6 wBank 10 48 [0x11401e2e416078ad,0x4c3e94a3e9580f17,0x844f2ec0813cab2,0x579e23e82c3a15a,0x24cf03caf23c4e7c,0x5d8724113e0d82a8,0x4d51fcdd1ec0e374,0x781007072679ac3f,0xe0e4db5780e0e4c,0x1c578101c91e160,0x6038af3bc0e2bc16,0x3c0715e0d81c5791,0xa89f0b008038eb5,0x22b93e0b05447abe,0x6c5723d5d15c9f05,0x3307c4f81e1f11e0,0x40f02c8f03c1023c,0x10de920fe330164f,0x241388f3988023d3,0xe0791e0a81e478,0x74cc0f23c1803c8f,0x3e2fbe42fbe23313,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_26 : LevelN true n26_T 6 n26_d6_26 := n26_g6 (decHints n26_P 472 [0x51fa050dfaa425df,0x1a2df111eaa60dfa,0x3b3b7777b2df339b,0xabab339b1e79b777,0xda7332e739b935df,0x3a60df733291dfa8,0xda70fa050dfaadc3,0x1202df8da7a8daa8,0x111a2e17aa17a1aa,0x5fb758b2df060df7,0xf1d551d5fbfb79b5,0x7fab2df1101f9b2d,0xf6e1f616b6b2b2bd,0x2df1051fb1e1ed2d,0x5b5b0015b8f2dfee,0x10e2df5b1fd2df71,0x70f491df3212245b,0x8cecb1f3e2df8cec,0xfb1f4c8cb1fcb2df,0x3df1b1fb1f4c4cb1,0x3df12503df30540,0xc3204c35b6e2df66,0x5f2df15b663e2df4,0x4b9703dfa4b15b5b,0x424c304b9803dfa0,0xffb0424c36424c36,0xb001db1f0d5f903d,0x3d3b210b102120b5,0xb23b220b6623b0b1,0xb660b0b3b3b20b0,0x5b165b65b492df0b,0xdd2df542df5bfb0e,0xfb5b5bb65df55b5b,0x842df5b05bf52df,0x592df098fab615b6,0x5bb52df1e5b10e5b,0xf55b5bed2df642df,0xb162dffb5b5bc65d,0xb615b60942df5b05,0xffb5b75b5b77fb75,0x75b05b11e5b6d2d,0xdf9b591df85b75b7,0x7b2b2bdbfb2df770,0x302df4e00b5b667b,0xfb5b15b105b0606,0x5b05b000fb5fb5,0xf725dff62df692df,0xdf2e0402df00005d,0xc85df5b15b10bf2,0x2df02c1df0fb5fb5,0xf2dfe62df5b00040,0x782df5b5bca2df0b,0xd2df05b005b665df,0x5b5b50df2df005bf,0xb5bde2df5b005bfb,0x2df5b165b66b1df5,0x5b275df5b51e5b0e,0xf05b0462df5bfb5b,0x1b562dfab5b1842d,0xb0b1b1b0b0b1b]) (by decide +kernel)
def n26_d6_27 := decStates xRoots6 wBank 10 16 [0x30587c2ac557cca7,0x20040447182c1415,0x384a2e4a83c8b91,0x20581c411f2250f2,0x2c0e0e4d902c9a2e,0x581c748b8071720,0xf90840b038f9020,0x4044219d21603007,0x21088433e40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_27 : LevelN true n26_T 6 n26_d6_27 := n26_g6 (decHints n26_P 207 [0xdfa51f2b5b1e05b,0xfa51f0a5df11aab7,0x55c2df5511aa150d,0xdf1e51d559b9b1e7,0xb2b3b79b3b63f6c2,0x4c780e3b4c3b76b6,0x3df4c4c7b03df4c,0xdf3b81e78742df81,0x3b691df73b1e7203,0x502df82a2df3b4c7,0x3b7777c2df3b1e78,0x1e3b73b73b73b73b,0x73b3b773b7eaf1e7,0x891df103df74c3b7,0xbd8c2df8ce92df11,0xc3ebd3b662dfbd3b,0xe4c113b4c3b81114,0xf4c3b4c203df3b81,0x11b91df603dfd42d,0x52df4c14cf42df4c,0xf114c4cc03df14c0,0xf7d5f772e14cd91d,0x3df7d5f77719c2d,0x711eb1117d5f1116,0x554c903dfb1f8deb,0x5d5fd5f1e75ac2df,0x1d7551d5]) (by decide +kernel)
def n26_d6 : List (List Nat) := ((((n26_d6_0 ++ (n26_d6_1 ++ n26_d6_2)) ++ ((n26_d6_3 ++ n26_d6_4) ++ (n26_d6_5 ++ n26_d6_6))) ++ ((n26_d6_7 ++ (n26_d6_8 ++ n26_d6_9)) ++ ((n26_d6_10 ++ n26_d6_11) ++ (n26_d6_12 ++ n26_d6_13)))) ++ (((n26_d6_14 ++ (n26_d6_15 ++ n26_d6_16)) ++ ((n26_d6_17 ++ n26_d6_18) ++ (n26_d6_19 ++ n26_d6_20))) ++ ((n26_d6_21 ++ (n26_d6_22 ++ n26_d6_23)) ++ ((n26_d6_24 ++ n26_d6_25) ++ (n26_d6_26 ++ n26_d6_27)))))
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n26_l6_0 (LevelN_append n26_l6_1 n26_l6_2)) (LevelN_append (LevelN_append n26_l6_3 n26_l6_4) (LevelN_append n26_l6_5 n26_l6_6))) (LevelN_append (LevelN_append n26_l6_7 (LevelN_append n26_l6_8 n26_l6_9)) (LevelN_append (LevelN_append n26_l6_10 n26_l6_11) (LevelN_append n26_l6_12 n26_l6_13)))) (LevelN_append (LevelN_append (LevelN_append n26_l6_14 (LevelN_append n26_l6_15 n26_l6_16)) (LevelN_append (LevelN_append n26_l6_17 n26_l6_18) (LevelN_append n26_l6_19 n26_l6_20))) (LevelN_append (LevelN_append n26_l6_21 (LevelN_append n26_l6_22 n26_l6_23)) (LevelN_append (LevelN_append n26_l6_24 n26_l6_25) (LevelN_append n26_l6_26 n26_l6_27)))))
def n26_x6 := toC16 n26_d6
set_option maxHeartbeats 0 in
theorem n26_len6 : 1312 = n26_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1312) (nx := n26_x6) hs n26_cfg n26_l6 n26_len6 rfl
def n26_d7_0 := decStates xRoots6 wBank 10 48 [0x28cf00800028c7,0x1e098000519e0600,0xa33c060000a3,0x467808000146780a,0x2c00028cf0400002,0x51be01052051be0,0x40c0080a37c0216c,0x10146f826010146f,0x5f01402028df0180,0x4051be02004051,0x237c260080a37c5d,0x16010146f8200101,0x28dd01c02028d70,0x46f8700513e08040,0x700c028db1e80c02,0x51be02018051b60,0x41004c0a37418030,0x685c0513e178144d,0xd0289d06006028d,0xa051ba1b8144f8,0x40289f1180a27c10,0x120513e0d0144f87,0x100a36c470289f1,0x44e816020146c858,0x28df0380a27c1e02,0x3816051be160200,0x48b0289f17c0a27c,0x600513e0e8144f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_0 : LevelN true n26_T 7 n26_d7_0 := n26_g7 (decHints n26_P 1356 [0x1fe035fbe013f7e0,0xf33f0a5dfa3f42f0,0xa5df22f8a5df1a5d,0xfc1f2a5dff1f52f7,0xa5df12f9a5df5a5d,0x63a5df62f43fb2f4,0xb0db01eccaacc6cc,0x1f121f14f11e52ed,0x3f21f50dbdb021f2,0x61621f72f12fdb5c,0xdf10240df01e1a11,0xf182f111721f1240,0xd2f012d071113b5d,0x1f511162f2d21f71,0x1e1ac1ee1df1172,0x10b1117bb1bb10bb,0x11e3fbb1051711,0xb17c1fbb1ca5df11,0xcb01e1ac116161b,0x1e1e1f1117cb1cb1,0x1cb01b5df511f3f7,0xc17152fcb11132f0,0xd1fd10fd02e1616a,0x5df11b3f63f1115f,0x5111b2f1c72f5da,0x1c11c11d4f51011c,0x9b2df14f0e0b90b5,0x2f110e0b00b01e0b,0xe1ff1f0b11114f13,0x14f0b0bd2f14f14f,0xf21f14f21f6b5df5,0x4f0b14f0b000b553,0xf714f76761e7990a,0xf714f117021f0721,0x43f7d721f21f7721,0x721f0115551d4f51,0x1ff2f38b0ab71f50,0xf7a0df90f222fdb8,0x9d1e4f8b026f4c5d,0xab581f53350342f1,0x3570df570df312f0,0xf62f1240df351c0f,0x14dc0f10b40f733d,0x1c0f020140fc1fbb,0xb026f0c5dff4f19d,0xc0f1103f17f152fc,0x2f47f094f1fd31f5,0x4f33f14dab5df12b,0xa8f2c5df50f0b12e,0xf10bbb21793dfa3f,0x275312f1f54f3c5d,0x8043f47f1970df72,0xb01b1e0993df82e0,0xc3c122111e08b008,0x771e122178181113,0xb1b0b18b8b00787,0x2001103e0b220b1b,0xf0000b622533502,0x2a4f1e0b220b8665,0xb552e35585312231,0x3331fab7755dbf5a,0xf555e40dfe40df75,0xb0df5ab3e53325c3,0x75831fabc0f23236,0x2231272f5749f338,0x81f53549fab39fab,0xf8181113c3c12211,0x87111570df226d5d,0x3d2f17470df58557,0x2ad27222ad37adad,0x73831e7ad7ad7ad7,0x773ad30d3ab37223,0xadad70d54f80d722,0x3f0ead7272727277,0x233e13c141b11b75,0x6006003f80533212,0x221e12e2b3f15511,0xf44f8b8bcb10071,0xc5e1c0f1bb11177c,0xc89f87c1e50cfe13,0xe2134f5e11e51e17,0x53351221221ebb2,0x1ebbab8226006011,0xf8122113c3c12221,0x5df11bd5df71fc5d,0x1b32f1787771119d,0x11221221e52241b5,0x60370dfab0115338,0xab340df558522600,0xb541b51bc2f57555,0x533ab012213e5a,0x55ab577600603db0,0x1bcb1bdb575dbdb5,0xf202cb1221ecb224,0xc5df331f3f6f5144,0x22c0f6006011055e,0x45fcbcb39f64f44f,0x13c3c13c1cbcbc0f,0x533502200b0b775e,0x12e30b1600600b20,0x8440df383711331e,0x805ad38257122111,0xf1731f11600604bf,0xc5df75b7f3e53382,0x1f5003331f2d5dfc,0x523c0f3271c8b8b3,0x124e122231f51c55,0xf2277111e2f9e12,0x5e173e1847f8bd7c,0xf1e12121277c0f27,0x7be13134e13331d4,0xe1807f88d731f337,0x137731f377e13132,0x1113c11d7f1e1313,0x1585511181e13c3c,0x5df11e2f51823211,0x37f80238355517d,0xdf3d63f15b7f6006,0x55f3512470df84d5,0x27278385df0b1232,0xdb1b1edb33970df1,0x505abdbababdb1b,0x3303033212131fab,0x133600ab0660edb3,0xdf1570df11b11b1e,0x2111718570df80b0,0x6612d13330203321,0xb3e13c1600570df0,0x111bb020bb811b21,0xf1bb1e1353577212,0xe13c16004d0661e3,0xfcb19d5df11b11b3,0x521211171020cb26,0x9d06611cb2e1353,0x60]) (by decide +kernel)
def n26_d7_1 := decStates xRoots6 wBank 10 48 [0x70a00a26c270289f,0x2e0712a4f892fa13,0x310bd27c07008bd3,0x6173ea5f98a5e93e,0x700c0c4fb0047123,0x189fa02018189f60,0x4bf0bc312ec1004c,0x6802030626f85c18,0x10143137c0d0c4b,0x625f820028627e8,0x12fc040043137c46,0x627c8461893e2386,0x2fc1e0c4bd02c040,0x25d8541893e07062,0xf7039342fc280c,0x1052001ce010520,0x40039c0216c003dc,0x780428800738042d,0x2000e700451000c,0x1ee10004001ce018,0x40080039c0c00800,0x73826010007b81,0xd802000e704c020,0x4001ee03004001de,0x1c060080039c0600,0x100077868010007,0xe701402000f7014,0x280400]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_1 : LevelN true n26_T 7 n26_d7_1 := n26_g7 (decHints n26_P 1057 [0x4f1c11b11b3e13c1,0x32111803f81b0df9,0x66111c2e13235552,0x3134e1333600e0f0,0xf7337111bd5df9e1,0xe171333e18f4f800,0x1f3f1e1313137375,0x100b0b3e143c13c1,0x600600b0b0577501,0x81e143c1113c10b1,0x3bf5183e15855111,0x805581e51ed5df11,0xc8f1527f6006075f,0x8b008b01b1e08080,0xbdb33db1bdb1b1e0,0xdb08812bab15005d,0x221edb1e860060db,0x5890f8bbd85df80b,0xb80b1c0df8ab5858,0x17b6000b06680b0,0x94b06fe04e4df001,0x9d8f3e0a4ba4b94b,0x3e5dfaa4e5df85f9,0x5e09a995f084f1e0,0xf5ad3df5f8ff50df,0x7939a359e5df19a5,0x2990d9a70df99229,0xb09adad99ad99299,0xe53e10b9c7b07b07,0xf2e187c01f01f7c1,0x1f11e8f118101f01,0x1607e5dfa1262600,0xb27b07be5df8e5df,0x5f4df057b0153d7,0x45545564b9119601,0x760df4b53359224b,0x5554b56654b10f4b,0x91e1655df191114b,0xf211219bd92b9922,0x9119119119197167,0xdfaa33a3e191117,0x1a1a731131a8daa6,0x67f11a1117a2e1a1,0x4b412211164b7b05,0xb1663e0ba330b41,0x1d1f1a1110b0b19c,0xfab70dfaa33a1e,0x11a11be5df31131a,0xb10509f17ba1a11a,0xb71fbe2df6f2df04,0xf2df6b59fdb8b008,0xf2bce2df6b1d0df7,0x6df0e6b0d0df9b87,0xb2b6b2b6be46dfd4,0xdbdb996df006b9b6,0xf19f9bdbdb9b0e6b,0xf603df2b2b22f77,0xb008bb76dfa71df9,0xd0df703df6b58f18,0xe6b7bf9b6c2b6b8,0x6b2b6bc46dfb46df,0xf9b6b6bb71df9b6b,0xbcb796df006bc76d,0xb4f6c2b6b6b2b6bc,0x13df6b02b9b42f,0x6b2b6b8e0803df6b,0xb3e06b9b6b9b6b2b,0x4b01a3df4b0073f6,0xba4ba4b94b94bde0,0x3df073f0004b1e04,0x48df2b00413df091,0xb00d13dfc13df002,0x8dfc38df00223df9,0xf781df8d0df4e0d3,0xdf8f5df681df1f5d,0x5e06a6df1d0df7a6,0xf9b9ba0f6c2b2b6c,0xc7f2e08bf069fa0,0xc2c6b6b1e06b06b0,0xe6b996b006b96b2,0x46dfb46df6b6bc9f,0x2b1e09b6b9b6b00c,0x8b50ab2b9b006f6c,0x3cf09bf71df8b00,0x6b5cf9b76ff5f9b,0x9ba0f0e9bdbdb06b,0x86df000e9b6c2b2b,0x12f66f9ba7f9b9bc,0x81df8b008b19b5af,0xb6c86f9b028f09b0,0x2d9b6b9b6bde0df9,0x41df9b2b2b9b9b2d,0x2b2b6c9b946df9b9,0x6f6ce7fb86df009b,0xb2b2b9b62f83f9b3,0x9b6b5e09b09babf9,0xbe41df0e9b009b6b,0x6c2b2b9b346df9,0xb7cf09cf96f9b09b,0x2c10b3a3df0009b9,0xbbbbb66df006b6b0,0xb10b6c701df001df,0xf4d4dc66df08b008,0x1df0113df181dfb8,0x6c501dfbbbb6c0d0,0xf6ce01df5bf401df,0xb2bde5df6cbbbb8a,0x6c6ca0f9b9b0e6c2,0xca66dfd66df6c000,0xfef0df2b106df2b6,0x57f2bfc1fff0dfb5,0x213df0816df6c6c,0xb9ba0f6c2b2b6cee,0xbf1af13f038fa0f9,0x38fd16df536df2,0xf9b12c09014a3df0,0xdfcbcb06b6b0f26d,0xfc71df10a53dfb11,0xdf9d9d8b008b036d,0xdf0313df281dfc11,0xc021dfcbcb6c0821,0xb06b06be11dfecf6,0x6c2b2b6c121dfcbc,0xa0f6c9bd71df9b1e,0xdf736df006c136df,0x11df16f6c2b2b221,0x6df6c1af52f99fd,0xb]) (by decide +kernel)
def n26_d7_2 := decStates xRoots6 wBank 10 48 [0x2000c704802000e7,0x2e008040019e0080,0x80039c01008003,0x7782e0100073802,0x1002000f70100200,0x1ee02004001ce0,0x45d0080039c5d008,0x1000728320100073,0x6714802000e70640,0x4001ee0a004001,0x3dc260080039c26,0x2001000738200100,0xe702c02000f70,0x637004001ce05804,0x80039c070080039,0x1c601000538300,0xed00c0029c11008,0x8400019e5984000,0x2bc10080003b40,0x538700016e1c0,0x2000ef190002bc38,0x5e008980019e091c,0x30003ec7a030003,0x738380600075838,0x480c000ef0240c00,0x1de008180019e0,0x404030003ec17030,0x6000768080600075,0x6f0500c000ef0640,0x8018001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_2 : LevelN true n26_T 7 n26_d7_2 := n26_g7 (decHints n26_P 1435 [0x63df05a3df413df0,0xc2e07b5e0163df01,0xf9b9ba0f6c2b2b6,0xc7f0046f078f1e0a,0x331df0513df381df,0xf0f21df84f0363df,0xf046f78f0541df88,0xf731df0466dfa31d,0xdf0441dfa56df01c,0x231df73f856df756,0xee5dfb31dfb4f2e0,0xfb56df6f5df631df,0x1dfbbf000656df77,0x36df801df006dfc3,0x6f826dfc4fc56df8,0xf0df206dfb9f99f1,0xa36df936dfff0dfe,0x6dfe16df66fd56df,0xc06df83ffbfbaff1,0x463df6a3df613df0,0x1fac99ac000667e0,0xfa9f1e0a6f11faa1,0x6df001dfb11df073,0xa6f000026dfb3,0x5df366df0006f25f,0x563df713df00ff,0x8b0068b7e0083df8,0xfc11df8b008b0066,0xb08b126dfc36dfb8,0x8b8b008b08b008,0xf663df00813df08b,0xcf0073f02fe0683d,0x9ba0f6c2b2b6c000,0x5fd11df038fa0f9b,0x8f2e0226dfd36dfb,0x6df916df00931df3,0x913df09cf0095,0x7b8e0163df0163df,0xb6c00541df088f00,0xfa0f9b9ba0f6c2b2,0x3df2e0741df0641d,0xd52c116b992df18a,0xb9b9b2b06b6b01c5,0x8b008b10193df2b2,0xa13df481df051df,0xf6cf66df6c0351df,0x1df6b1c1ca0ff41d,0x6c2b2b9b9b6c6b65,0xf306df6c6c9af4cf,0xb9b9bb2fbaf5afa0,0x9b2bcf0df006c2b2,0xfa16df6c2b9b2cf,0x681df8b008b17cfa,0x51df6c2b6c02b02b,0x6b2b2bbbbb951dfa,0x2b6c6c02b02b6b2b,0x2b6c6b6b33f631df,0x6c9b2b2b006c2b9b,0xf2b002b0c13df02b,0x6b761df6b3e0593d,0x6c6c0f5dfacf6c6c,0x61df6c6c906df08f,0x731df6c506df0,0xdf6c1e0a0f9b9b6c,0x3df3e0d06df6c461,0xf6cae0593df3e0d1,0x7f5df6c0f5dfd51d,0x1e0976df87f161df,0x36df6c806df79f6c,0xf0326df76f261dfe,0xdf6c361df6c1e01c,0x6b7e0e13df6e0216,0x6c6b9a2df6c961df,0xdf6c6c6cf6c3f5df,0xf6c18f6c706df371,0xa0f9b9b6c000931d,0x2b000e06df6c02b,0x93df2b1e0aa3df2b,0xb2b6b1e2b1e02b05,0x1df2b2b021df2b6,0xb2b621df2b421df5,0x1dfb01df2b901df2,0xb86f2bf66df000a3,0x1e02b9b2ba0f1e02,0xaf476df50fba3df,0x3df2b781df8b008b,0x761df02b0acf2bca,0x6b0b0b186dfa61df,0x21df0b0b0e2b6b2b,0x3fb31df6c02b02b1,0x2b2b6cf9b2b6b6ba,0x2f9b2b2b576dfa0f,0xf1bb2b00861df2b9,0xbf8b008b56f776d,0x61df2b2b981df0,0x286dffafe61df02b,0x1df5b2df1e2b0b0b,0xf1fb9f2b6c0e2b22,0xf2b2b18fe7f0e2b,0xba2f9b2b2b876dfa,0x2b0f9f271df2b2,0xdf8b008b051df12b,0xdf9b461df2b2ba81,0x7d7d571df02b0486,0x7f2b2b6b2b6b1e2b,0xb2ba21df626df9b5,0x9b2b43ffbf211df2,0x4f2b9b1e2b2cf,0xbe0ea3df023df02b,0xb6c2b6c00cf4e06b,0xb006b9ba0f9ba0f2,0xa6f007b1e06b2e06,0xb6b6b9b2b6b6b2b0,0xa3df6b3e0caf06b9,0x6b16b6b1006b2e0f,0x1df2b00ebeb0e6b1,0x6be21df6bd21df70,0x5f411df6b311df6b,0x9b6b6b9b002b9b02,0xb2b6b05fe0bcf3e0,0x6c1e09b6b9b6b2b6,0xa0f9b9ba0f6c2b2b,0x2b9b2b6c1e013f0,0xf9e00b3df223df7e,0x9ba61df9b4e05b8d,0xfecf1e01e9ba51df,0x46df401df606dffa,0xfa26df9b9b746df5,0x1df1e0441df0c26d,0xcf7e0116df9b9b25,0xa3df0005a3df2e0b,0xdfac8df4e00d8dfa,0x9bf7b0007b8e00b3,0xf581df4f5df881df,0xa6df97f8a6df9f5d,0xf281df1e0e71df05,0xdf181dff96df981d,0x6dff71df9a6df2a6,0x481df1e0381df01a,0xa6df081dfa81df,0x1179b78cb0f78c5e,0x117ed1e9aa8c777,0xc07e81df2b8c79b0,0x4b6e03b3dfab3dfa,0xf52dfac4bace52df,0x11faaac00e67dfac,0x91dfacf81df0009,0x90e81dfac06f0ac,0xeb111e0bb0feb0b0,0xe0b9eb8c2c90f8c,0x72c0b091df2b0b11,0xc02c000b72c191df,0xb03e0bb0f6b0b0b2,0xb0b95aa5090b0010,0x1df0b6b6b0b0b660,0xb6b0b0b2c90b0ba9,0x2220b0b8b0f3e0b6,0xf0b0b7b50f002e0b,0x50f0b0b50f7b7b50,0xb0b50f90b0b90b9,0xff91df8c1e0b50f,0xb891df0bb91df0bb,0x9b0bc91df90b2c90,0xbd91df20f0be91df,0x92c00b6b8c06b1e0,0xb0b99b6b9b6b0b9,0xf9b9b20f2c992c9,0xc9a4f0b0b991df92,0xb0b990b0b992c92,0xc1e77d77db0f77d9,0x4b9901a005908c78,0xdf6b7d75d72c4b66,0xa99771a1df7770a1,0x3a1dfa71f53e3dfa,0xe3df4b4b0adb9bdb,0xf0e4b5b7e4b04b02,0xb94b94bf47dfe47d,0xbcc4b04bd62df0a4,0xf5a1df4a1dfaa0e4,0xf1daeb951eb999c4,0x7dc53d3df3ab6a1d,0x1df5d8b1df5712df,0x559a1dfaa1df1dba,0x5d20f55812df1d5d,0xaab07df5d5dc07df,0xa7f7a1df1e1ded1d,0xccdb0db0c3f8a1df,0x71fbc0dbdb03edb5,0xdbbcbc60f8c8c60f,0xbcbc1edb9bdbdb00,0xa1dfdbccfbc7a1df,0x1da500a03e3dfbcd,0x4bfb7ea0a0adb9b5,0xaaac99a11fa4b66,0x1df1eacca0ae62df,0xfaea1df66fccfa8a,0xbcca9bcc1daadb71,0x3a2df7dc5bd3df3a,0x1d1b1df5d9b1df59,0xdf1d5d1e5edfa1df,0xf995d2b2c9a9a4a2,0x1df6a1dfed1d2b1d,0xbaa72fea1df5afda,0x7aaaedaa0a0aa9b9,0x4b0adb0aa19917a,0x76fdba9a1dfaa4b0,0x99aeb99aedaeddba,0xeba1dafa1dfa92df,0xcca9bdba1d61f79]) (by decide +kernel)
def n26_d7_3 := decStates xRoots6 wBank 10 48 [0x4000ed0c80c000eb,0x778880015e0a01,0xc8e0000eb05d390,0x644800579c00015e,0x4c0039c5304c003a,0x6782409800778120,0x413000ef00413000,0x1d619026001d60b,0x1404c003b46d04c0,0x76820098007e8,0x3050a4000ed04013,0x780015e1926a001d,0xbc002ac2f000bb3,0x40019e0e06c001d6,0x7c040d8003ac010d,0x5785c0015e170005,0x417414003bcbe000,0x3000738680300077,0x4f04806000ef0240,0xc001be0080c001,0x3bc01018003bc01,0x64030007582e0300,0xeb01c06000ef0,0x20a00c001da0880c,0x18003b40b018003b,0x5780246000678300,0x414094003b425000,0x3000578247180077,0x34002f45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_3 : LevelN true n26_T 7 n26_d7_3 := n26_g7 (decHints n26_P 1594 [0xaa799a1e52ea0a0,0xfdb1da4b004b0adb,0xaedaa0a0a1ddba5c,0xb92df99a71fadbaa,0xfaa4b004b0adb0aa,0x1dfdbaf5fdbaaa1d,0x911e52edb0db0a0b,0xdb66ccaa6b1df619,0x21f0c5fdb29fdb00,0xd6b1df54b66cc64b,0xdf4b4b1dff7fdb51,0xcc3b1df1d4bcc5b1,0xbdb7b1dfaadb521f,0x99a1e54ea0a0dba9,0xa54b004b0adb0aa7,0xa0a1ddbae5fdb51d,0x1ea019911e54ea0,0x1da54b664b0adb00,0xdf1ea1ddbad9fdb5,0xaaadbaaa5d1ea3e3,0xb7b001ea01991500,0x8b1dfa4b664b7bad,0xfa9b1dfdba3cfdb,0x7755720f7db1df72,0xc97aa55720fb82df,0xb1df720f9972b792,0x2d02d07cb1df36fb,0xf60f02d2d03e2d11,0xc60fc57df60f742d,0x9b2d2d002d7d60f1,0xb1df60ffb1df1e2d,0xdbc0e60f2d48fbcb,0xa712c20f120f12d2,0x4b116ea0a0a2d9b1,0xcad57dfa98fa4baa,0x9aa110af62df099a,0xf48facb1dfac68f9,0x20f1ea6dfaa99a83,0xa9b1a712ca2d20f1,0xfa20fa552ea0a01,0x4b004b0a2d099552,0x57ade0df2da7720f,0x5b1991919997a599,0xb1df9196691e120f,0x2af2d91119abf2d3,0xfa11aa11a0a01999,0xa2d099fda20fa20,0x20fab1df2c4b004b,0x5995240dfa86f2da,0x4cce3df21cd992da,0xf2ceb20f153c7df7,0xfeb1120f61f2c1d,0xeb2b994c7df2ceb2,0xffb1df61f20f1199,0x52c1d52cd2f68fe7,0xcaa0a0992b2b1e2c,0xda20fa20fa2daaa2,0x2c4b004b0a2d099f,0xfae9f2da20f3c1df,0xa0992daa99a240d,0x95520fa20fa552ea,0x720f4b004b0a2d09,0x97a59957a8cf2da7,0x1aa5daaeb1aa1119,0x1a000a120fa20fa1,0x4b7b12d7b00aa990,0xf2da20feb20f4b66,0x92daa99a240dfa28,0x3df9893399dca939,0x29979ec99222997f,0x99ad56f0da99a299,0xad9ad9ad1e9ad9ad,0xdf95da9ec1dfa3e9,0xf992c998c1df9ac1,0xda5da1e90eadbc1d,0x9aa90da5da2c99a5,0xf2b2b05f0d2c992c,0x3fadad9c1df90da2,0x59adad3e92c90d95,0x55d1e5710f510f5d,0x6655511a5555d575,0xe05fc1df96f10f56,0xb1d4b54b664e04b1,0xf54b162df54b4b54,0x694b94bf47dfe47d,0x1dfa54b4b5661e06,0xb1191995999cf0fc,0xf15952c151115595,0x11197cf1c9110d1d,0xdc104df080111966,0xd1df017b007b5ec1,0xd1dfeb5f6df93f07,0xb05aa5190b2e11d5,0xcf55114b664b06b6,0xb010b3f4d1df9afd,0x14b14b5b154b14b4,0xc1104b1016651661,0x4df151114bcf0df1,0x7df00582df0b0be2,0x17d6df1ad1dfbbf9,0x2df0b6611bd1df6c,0xbbae1df12c4b6061,0xebb11bb0bb02bfac,0xb60f5b2dfbb60f3,0xdf60fbc60fcb60f,0xdfbb60f000bbbbb3,0xf60f1ebb6cbb867,0xbbdd1df60f7c6df6,0x52df0bbbbb60f1bf,0xbb6c12c1677df00b,0xdfac08f1df00e1df,0xe1df6e1df85f914,0xe1df2e1dfac3e1df,0x99b2dfb62dfac111,0x2dfac011faa0eac9,0xc1100acac472df07,0xf98c6df9ac4c6dfa,0xdfef0df7e1dfdd1d,0xfac4e1dfff0df001,0xf810d24df0ac5e1d,0x72df0b3b3d12814d,0xb224df1b8f600605,0x14b664b0672df0bb,0x4dffe6dfac1b5f2c,0xf00582df010b00e2,0xc12c16e1dfbbe97d,0xb7bb70bb018e1df6,0xb705aa5770b9777b,0x74b00778c7dfb,0x99c6df970b7df4b7,0x7bb7771e1df5bfbb,0x10b006b424df77,0xf6c2c17e1df1b7df,0xf24dfedbb019e1d,0xbed0b91e70ebb0bb,0xb2dfbbed0edaaedc,0xed000bb4b00bbbbf,0x9ac6df9ed3b7df4b,0xedbb2e1df401dfbb,0xbb11bb0bb01ebbed,0xfaaebcbeb0b911bb,0xbbbb0e7dfbbeb020,0x7df4beb000bb4b00,0x501dfbb2ccd1df2b,0xbb1bbed2cbb3e1df,0x1172c7ed79f1dfbb,0x7ba7df7751eb5199,0xdf57f1bf2c77ed1e,0x11ebb7772c1174e1,0xbbeb020feb0b92e,0x701dfbbebbbcbeb0,0x2cbb5e1df2cfd1df,0x16e9090bbbb1e1ed,0x9ac4b4b6ac96995b,0xc94b94b110ac909a,0xc9a9801dfde1df9a,0xbb10b95ebb10bb0a,0xdf05aa51fe1df000,0xbb4b00bb1ebbb5f1,0xfea7df4b3f1df666,0x1dfbbbb92c9fe1d,0xcbb1f1dfb01dfbb9,0xbb0bb01ebbab1df2,0xf1df0b91ebb2c1e,0xbb23f020faa20fcb,0xbb4b00bbbb0e7df,0xf1dffa7df4b7af00,0xbba01dfbbbb92c90,0xdf2cbb2f1dfc01df,0x10b52df0b1ebb3c1,0x17f1dfbb6c13c6df,0xeb1bbbb1bbe24df1,0x11bbbbf24dfedbb,0xa51eb000bb10bb0b,0x7b7b11ebbbeb7b5a,0xfbbbc6dfeb4b664b,0x9f1dfbb8f1dfd01d,0xc1e1dc17c11ebbeb,0x5ec57c5934df7c87,0x11df7c6e17c111e,0x511502df101f01f1,0x3e17c1e15]) (by decide +kernel)
def n26_d7_4 := decStates xRoots6 wBank 10 48 [0x71b0002bc0d000ad,0xa1a0007786e0015,0xef00434000cf0,0x62a868001ce02068,0x48b2000ef2fc002b,0x1ce0091a0019e0,0x412014003bc09014,0x28006f8020280067,0x6f00405000ef0040,0xa001d60b80a001,0x3ac07014003bc32,0x2802800768220280,0xed04005000fd0,0x578c60015e0800a,0x3c140cc003b43300,0x258005782e728007,0x446000af118002fc,0x8120018e1580057,0x39c040240039c0,0x160480073820048,0x7068002bc3c000af,0x240019e009fa0019,0x3bc0104800338010,0x90007780809000,0xef04012000ef39,0xf8020019e058240,0x40033c170040033c,0x7808008006f80800,0x1001000e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_4 : LevelN true n26_T 7 n26_d7_4 := n26_g7 (decHints n26_P 1517 [0xf7ceb17cd02dfeb1,0xdf1d5302df7c702d,0xc117c1111d57c902,0xc1eb15171eb1eb17,0x2df7c51d1d51e17,0x111dff01df802df2,0x4f11402df602df7c,0x51157c51d5102df3,0x2c70012df07c117c,0x51a51591997775d7,0x74b0077cb2df6b70,0xfaa99a82df4b7666,0xbb073af211dfe02d,0xaa510010b95ebb10,0x4b00bb1ebbb4af05,0xa7df4b412df666bb,0xdfbb311dfbbbb998,0x2dfe1fbb312df411,0x1af127dfaaccb92,0x4b667b1e64e04b1e,0xdf04b0a4ba4b94b9,0x2df138f0661e0772,0x592df55d12c14baa,0xb94b005b8e09ac1c,0xdf04b000a4ba4b94,0x1e4b051e04b00772,0x6514b515664b5b55,0xdf71f5a5504b5056,0x9f84df559554b711,0xb12dfc27dfc52df9,0x4b4b0a12dfcb6c11,0x5b16e4b04b0e84df,0x4b5d6df4d6df0e4b,0xa4b4ba72dfa4b4b9,0x2df172df4b0a27df,0xb4b94b11004b4b87,0xb09abbfc12dfac94,0xcbcb03ecb11cb0c,0xf60fbb60f90f60f,0xdf60f60fd42dfbc6,0xcbcb00cb227dfb30,0xe60fe12df1ecb6c,0xfbd6df60fcbd12df,0xdfd52df90010f84d,0xf12dfcb6c112c327,0x8f974dfac0932df0,0x222dff12df522dfd,0x4b11022df122dfac,0xb72dfa1eac994b66,0xcdaf0427df11faca,0x422dfac322df110a,0xf16f6afd12dfac99,0xf0cd6dfac99fb11d,0x3d12874df810094d,0x11df6006527dfa3b,0xfa4b661cb484df1c,0x1df12c4b664b627d,0xcb727df682df91d1,0x722df6c112c522df,0x99777cb7cb70cb01,0x1d57a2c2dfa7577,0x9c22df4b004b07cb,0x77022dfe11dfcb79,0x90f827df9b684df7,0xb0cb01822df6c6af,0xededbbed991e70ec,0xcb0b27dfededa5da,0x99d22df4b004b0cb,0xedcb122dfecfcbed,0x11cbcb11cb0cb0ed,0x4c2dfaebebbbeb99,0xcbcb0927df20feba,0xcbfe1df2c4b004b0,0xdf77cb222df021df,0x7df7ecb84df21294,0xebb32df178e7df73,0x22dfd22dfb22df2c,0xeb837df2ceb9911c,0xeb2bebeb9e7df61f,0xdf221dfe12df1199,0x2ca22df72c32f422,0x7cb1cb10cb01e2c7,0x5da1e1666114b111,0x66161101cb01d511,0xe22dfcbfcb1112c1,0xcb0117111f22df1,0x1df000cb1995ecb1,0x7dfa5da432df51cd,0x4b664b01cb01d5e1,0x1dfcbcbcd1df992c,0xcb032df621dfcb42,0xc1ecb0cb02c232df,0xfbb0f1df991ecb2,0x7dfa5c2dfa532df2,0xcbcb0027df20ff1,0xb0f1df992c4b004b,0xf721dfcb521dfcbc,0xdf92c332dfcb132d,0xf632dfcbd17df782,0xcb111aaf6c11832d,0xbcbeb1cbcb1f84df,0xb000cb1900cb2e1c,0x17dfa5daa32df51e,0xb664b7b1cb7b1d5c,0xf821dfcbebb32df4,0xab0dd6dfebcb932d,0x57b007b153d723d0,0xdeded2ced0e32df0,0x51daaed119911e51,0x994b664b06b6b0eb,0x921dfc32df51ded5,0x2df02c2cc2fd32df,0x71997775d72c7024,0xb0571eba751752c9,0x5d7992c4b664b076,0x2dfa21dff32df7aa,0x60077142df77704,0x3f09fe0c94df0060,0xdf442dfc12dfce01,0x7dfc37dfde1df5c6,0x12dfd07df5a1df46,0xdd1dfcc6df542dfd,0x6dfccf567dfd37df,0xf48f642df342dfdf,0x1c01c01c1c11ed6d,0xf60f2e1c01c06c3e,0x6df60f60fdcfb42d,0x42dfda1dfb30dfdc,0x1c8c60f2d60f1c3,0x60f942dfbc60f1c0,0xb01e0b10b1e1c60f,0xaf8c0e0b2b1e0b00,0xf8c60fe12df0b0b8,0xf0b542df60fbb60,0x8c0b0bfb1df8c8c9,0xbc8c8ca67dfb30df,0xb0c42df0b8c8c05f,0xd07d03e7d170b000,0xc7d07d01e7d2b7d7,0xf32dfef6dfbc1bf8,0x7d642dfe02df8c8c,0xe8c60f942dfbc60f,0xdb07d007d60f2d0,0xaabc019911e54edb,0x4b0abcdb00db00db,0xdfdbdb51dbc54b66,0xddbe42dfebfdbb21,0x5ecb10cb0db1dbc1,0xf51fd1df000cb199,0x1d5a17dfa5da452d,0xb664b0160fcb00cb,0xdfcbcbfd1df992c4,0xb252dfe21dfcbd21,0xcbcb2ccb2c352dfc,0x4bde04b04e4df4b0,0xe06006a4ba4b94b9,0xd4df4d4df0f21df2,0xe06d4df4d4df0003,0xa11fac99ac000666,0x613f078f066011fa,0xdf0e1df99f12df00,0x78f1e0007dfaaf37,0xdf006d4df00046f0,0x12df060602fe05d4,0xfaaa37df7f1df99a,0x4b94b046f1e0717d,0x9552df1e0a4ba4b9,0xa2df10bd4df5e09a,0x1c6c15d52c1193fd,0x9b12df752df552df,0x1df877df90b2b0b1,0x2b1bb9eb891df05c,0xdf08c1df977df90b,0x9977a790a52df891,0xb2e0752df97d2b17,0xf00d35df1e4df004,0xf9004b05d4df3d4d,0xfa003e4df90070ad,0x65e030adfa007e4d,0x94b331df00606000,0x4df6006a4ba4b94b,0x6d4df4d4df2e01e,0xf99522dfae04d4df,0x607dfaa547df6e1d,0x9ac0541df088f1e0,0xf066011faa11fac9,0xf95f2e4df613f088,0x662df0552dfc72d,0x1f262dfac287dfac,0xaac4b962df4b1e11,0xc4d1dfa62dfac99a,0xea1df11fec6dfaca,0x2df099aabaf342df,0xdf9a462dfa90ac37,0xdf811f362dfac387,0x65312106f4df07d4,0x2df1fd145df19600,0x4b664b195a114b0b,0x99aa9]) (by decide +kernel)
def n26_d7_5 := decStates xRoots6 wBank 10 48 [0x1000cd06401000cf,0x1e290020019e0c80,0x40033c14004003,0x67820008006787c,0x3c010008f02c0100,0x8006782a008006,0xcb06001000cf01c,0x38020019c0880200,0x23c171200033c1,0x1de0202e001de240,0x505c003bc1005c00,0x578160b80077a7,0xaf11c002fc490,0x60013e118004788e,0x1c002bc23000af08,0x1d603808001de4,0x42c010003ac11010,0x200074816020007c,0x2f044d9000eb02c0,0x15a0f0005e880001,0x538419000ed07800,0x32001da08032001d,0x3b536064003b4220,0x29000768160c800,0xaf08814000ef04,0x17e58800579800,0x2bc0e000af038,0x1c20015e3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_5 : LevelN true n26_T 7 n26_d7_5 := n26_g7 (decHints n26_P 1898 [0x5e0ef4df90091e09,0x99ac94b94b94b94b,0x731df0ac99acac,0xe09a9ac60069a9ac,0xe0ef4df8e03e4df3,0x1e0a4ba4b94b94b9,0x7dfaa047dfac99ac,0xe09a9ac01cf1e010,0xb2c0e4b1e68e04b5,0xf4bc62df0e4b91e4,0xac94b5d6df4b4d6d,0xb0a4ba4b66931df0,0x4e099a1e0972df04,0x4b94b3e090ef4df9,0xdf99222df94b94b9,0x1f1df99032df3e1,0x9a9287df00a31df,0x3e960069a911f1e,0x4b94b0b0b5b1e909,0xdfac6969322df999,0xf9a94b4bc31df442,0xa99787df11f9f81d,0x3e90eaf9096c1df,0xdf1e90b0b5b1e909,0xdf9ac999422dfee1,0x1df968f999b9f542,0xdfa99887df11f909,0xdfa91df9900999c1,0x795b990905e90991,0xa4e1df994b94b1e9,0xf3af99042df407df,0xe9462dfa9fbf642d,0x4df0000a1df909a1,0x94b94b3e603fe04e,0xfac99ac1e0a4ba4b,0xac013f1e011faa11,0xdf9e05e4df6e09a9,0x1e04b1e0625df725,0xa9ac9ac090606a9f,0xe4df4b0a11fa11f0,0xe0825df925df7e06,0xdf647df7e1df6af2,0xac9ac000a6f00707,0x13fa6f0a11fa11f9,0x99900f25df97e09,0x25f05e1df994b94b,0x87df312df99252df,0x90a9911f00090093,0xe1adfee07e4df00,0xe0a4ba4b94b94b3e,0x7df2e1df99122df1,0x41df1e0217dfaa15,0x5df7e09a9562df04,0xb00fe06d4df2e0d3,0xdf1e0a4ba4b94b94,0xa657dfad1df99632,0xf0541df1e0af6dfa,0xf8d4df8e09a9c72d,0xdfde08d4df00f35d,0xd1df99aaf6000641,0x1e0bf6dfaa757dfb,0xdf4e0741df0641df,0x2df0600601fe0045,0xaa747df8e1df9972,0x4b0741df1e0807df,0x2df1e0a4ba4b94b9,0x1c72df1c5e09a9d7,0xd52c116d1df4b2df,0x82df1d72df6c15,0x100b09eb90b245df,0xc1df1a7df0b92b0b,0x5df0382dfb91df0a,0xb19832df90bbb24,0xcc1df2a7df0b92b,0x7997d0482dfb91df,0x82df792b779977a,0xb3e12e0b00b00b0b,0xbf52df0bc9f0b0,0x8c0b000b5aa5090b,0xb6982df0b8c02c0b,0x1cd845df0800b660,0xb7b007bb81df0973,0x20fc82df020f0164,0x5da20f3e120f5deb,0x2f98f941df742dfa,0x2ca5d9520f190b18,0x1df6b20f6b0020f5,0xf6d82df4b20f0c8,0xf20f5debeb4b662,0x52df4be72df4b5d2,0xb392df94b4b554b6,0x4b292dfa5092df94,0x974b65564b5551d5,0xdf842df10f5aa579,0x4b10ffcfb41df192,0x5a9554b54b2e54b5,0x4df4b84ba5a59797,0x94b2224b4b45549d,0xf6654b2e53334b57,0xb3e54b4b5c41df10,0xe4b050554b5e54b4,0x4b6564b554b5b551,0x514b554bd41df10f,0x4b5504b50566514b,0x504b554b1e54b55,0x554b5555d710f10f,0x55162dfe41df10f5,0x6b55005566519515,0xf566561d550d81df,0x12b8d1df16b1e45d,0xfd01492df6c5d52c,0xf1b2df1d1e50efd0,0x7dffc6dfed1d5d1d,0x262dff41df1c5d25,0x4b01c1c099aafd,0x1caa1c1c9a2ca94b,0xd2b2df2e51e1c995,0x5d377df2b1c2bed1,0xc5d1d00aa1c362df,0x991e5aa9a2ca91c1,0x755df191ad4df989,0x21911799222991e1,0x1dfbd9716c2df211,0x1791e19119199105,0x9082df93e193e199,0xb19892dfeb1752df,0x9111692df992c99e,0xeb1eb7c2dfeb1911,0x2dfbd72c99142df7,0x62df9bd2cf2b2b94,0x1eb12ceb79d4f114,0x91a1df72c971e1bd,0x91192c911792df9,0xb2dfed1e70efd0fd,0xf0d6dfeded2f6df3,0x2df251df1c5d357d,0x4b01c1c099aafd56,0xaa1c1c9a5da94b00,0xd111bd4dffd9971c,0xe11d5fdfd5eb1fdf,0xdf93f4b2df912df2,0xb1df1d1d6dfeb9d1,0x1fd662df351df1c1,0xb59000fd51a000fd,0xdfa94b664b7b11c7,0x91c1caa1c1c9a892,0x65df1a1dd4dfa8a9,0x1a117aa333aa1e13,0xaa1751df8da73113,0xe1a3e1aa17a4e1a1,0xeb1952dfa182dfa3,0xfaa5daaeb1a2a2df,0xebeb1a11a111d92d,0xdf8d75daaa47df71,0xfa8d851df9b9ba42,0x71eba1ad7f11862d,0x75da71e18d1eb1eb,0xda11e92dfaa1b6df,0xb00b090e0ba11a5,0x79f0b11191eb110e,0xdf791e0beb9990b9,0xb94c1dfa99cb7,0xdf0b90c91df0b90b,0xb090b0b000b05a2,0xdf0b119eb110e0b0,0x91e0beb9990b9061,0xb9bc1dfa99db7df7,0xb90c91df0b90b000,0xeda0b000b06a2df0,0xaaac47df7aa0a0aa,0xa450dfa261dfbca7,0xade6dfa919eba1ed,0x6dfbcaa00aaabcaa,0xb00a07a2df4ba0db,0x977a791190901e94,0x1eba179361df7d79,0x94b004b079011999,0x79977a791190901e,0x951eb5179461df7d,0xe0b4b004b0790119,0x8f0b116d6df95b13,0x7df0b9961f990b91,0xeb7df590b90b0b3e,0x5faed660b6990b59,0xa9f92df1da9a9eb1,0xb4b0504b4b092b09,0xdf5a4b554b5b154,0x14b65654bb61df84,0x1e504b5056614b51,0x95b10e4b04b04b4b,0xdf90f6e1f61be1df,0x99a0b696e1f4bc61,0x2df90f4b054ba54b,0x1d1f4b4b004b4bdb,0xc2df15ece65df080,0x4b7b007b391df056,0x4b2df0eb1d7df16,0xeb111d1b2dfca2df,0xb1df51d1112d6df1,0xfa62df4cfb42df52,0x2d6df910bebeb163,0x7dfebeb7c2df1deb,0x2c51d0f6dfebeb2d,0xb00ba2df5a2b1dfa,0xdf0491df6b291df6,0x66c8f6fa2df4bea2,0xd1df1d1d2b2df4b,0xe0b2c90b0b245df,0x100b09b22df1e0b9,0xb00b00b9e61df0b,0xd591e0b2c1df9990,0x90b7b7b0b55da991,0xb02e0b660b7b2c0b,0xb11191eb110e0b00,0x9900b00b00b908f0,0x5da991d591e0beb9,0xb902c0b90b000b5,0xb660b66b2df]) (by decide +kernel)
def n26_d7_6 := decStates xRoots6 wBank 10 48 [0x70a80027c2a0008f,0x5e3c800578540015,0x40003ac22040003,0x15e4980057822,0x2c002bc5f000af17,0x180005783a0015e4,0x424000cf0900023c,0x68005b84e0015e03,0x55000a70740029c1,0x50001763f800538,0x717df62bc28000ab,0x1e1828e5783aa315,0x5401168cf0045a2,0x60105a739d41695e,0x302d2bc020b4a701,0x6205a578261695e0,0x4050b4af0182d2bc,0x38021699e0085a47,0x6b0b4af0102d2bc0,0x161695e0805a579,0x70902d33c240b48f,0x4e7395e6285a5780,0x4ec23c0c3b0af0,0x10527d8447615e,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_6 : LevelN true n26_T 7 n26_d7_6 := n26_g7 (decHints n26_P 1747 [0xba52df0b382df0b,0xb4b0b6a2df90b2c9,0xdfa0b8b2dfa0b4b0,0xbac99ac9c9c0b7c7,0xa20f4b60b7b2df64,0xf2b2bc42df0b20fa,0x9a9ac4b0b94b0bf9,0xb0ba4ba4b0bac90b,0xb80b0b2ba0b0b4b2,0xc10b2220b1ed4df0,0xb3330b0b40b4b43,0xbf0b660b0b11dca,0x4b90b0b99c0b0b9c,0xc10ba0b0ba4b0b0b,0xb00b00b0b10b0b9,0xb160b61e0b5b10e,0xb64b0b0b4b271df,0x54ba54b0b0b4b4b6,0xb0b4b0b4b00b0b0,0xe10e0b00b03e0b4b,0xe0bc62df371df0b3,0xb000b5aa5960b60,0x2df0691df0b591df,0x61f0b660b62c0b7b,0xa9bbc519eba1d9eb,0xb00e0b92b0b450df,0x2df0b0b20f0b0b00,0xb9faf0b9bb999d2,0xc7df91e0b61f999,0xb000b95da991c7df,0x2df0b90e91df0b90,0x9992c990b000b08b,0xd79977a7972e95da,0x9692dfa979571df7,0xb910909095090909,0x4b02e4b664b7b797,0x4b7a794b4b5b14b0,0x4f7d4b2a1dfab2df,0x69651792df5174b0,0x7d4b04ba16a64b95,0x70e4b004b4beb2df,0xc07df5d91f6b4edb,0xdbe62df050db6bdb,0xaaa0a0aa91915d2b,0xb2b2e11e2d4b664b,0x2dfbc6b6bbc6b2de,0xaa0101115deb2df6,0xebb4b664b1e1a090,0xb0bb6b6bbb2e11,0x1bb1eb1bb072dfbb,0xb11a5a5bb76b7010,0x11ecb4b664bbb11b,0xf090cb6bcbeb2b3e,0xa50101112bebcbda,0x5fe04b664b1e1a5,0x47df9e1df99822df,0xcaf1e0907dfaa8,0x1e09a9492df06006,0x4baa4b1e04b994b,0x2e06b00785df6b8e,0xf6b0a6ba9b96b92b,0x6b1c3e11e1c600ca,0xdf112df6b6bf42df,0x505550101111c372,0xbb1bb84b664b1e10,0x1bb1177ec7bb111,0x73e1572df14d4d10,0xe17b14d4d7b7b117,0x1b52dfbb582dfbb1,0xf9b7eb1bb0e7dfeb,0xb1118c7df7bbfb2d,0x9b9b71ebeb1bb11b,0x72df4af06b6b0bb7,0x612dfe3f11472df6,0x6b71e1bb1eb17171,0x6b11bb2df71179b7,0x2df1e0f85df00fe0,0xaa947dfae1df9992,0x1e0772df4e0a07df,0xe096b92b9a9592df,0x1e0108fe0a6ba9b1,0xf7aa7eb193e7df91,0x5df6b6b152df052d,0x1e0972df0212df3f,0xa75e01e6df919eb1,0x1a10e4dfa8a5e0a7,0x117aa333aa1e1d1f,0xf00f18e7df31131a,0xa2e1a11a1aa1c71d,0xfa682dfa3e1a1e1a,0xeb1a4c2dfeb1d52d,0x1a1111c2dfaa5daa,0x7eb1eb9e7dfeb1a1,0xf9b9bd42df00f7aa,0xf11b72dfa00fd71d,0xf1eb15d71aeb1af3,0x11aa11aa7a71e100,0x2eab7b1edbab81fa,0x9ab92b5d0eab0ab0,0x4d4b004baaa0a0aa,0x4d6b7b1e1ebbb0e,0x1114dbc2df4d00b,0x4b11a7a74d6b01,0xb7b2e19dcb1e9d4b,0xc2df0909d6b9deb2,0x7a70101112beb9de,0xe4df004b004b1e1a,0x4b0006000600fe04,0x2df1e0a4ba4b94b9,0xaa3f7df2d2df993d,0xdf00d2df1e02f7df,0xe05e4df6e09a94d2,0xd2df1e04b1e068b5,0xc2df95d2df091e01,0xafe7dfa5f7df0a9f,0xb811ff2df84d4b0,0xb4e2df4d8abaa888,0x1e8208df4b800084,0xab1e8084e08b006b,0xcf4e07d2df08ab88,0x9bab86b2b804fe0b,0x8ab8ab1e81e0ab6b,0xab82b81e06d2df0,0xaabafbaaa8b08b6e,0x4b004b0aab0aa899,0xa0a8abaababa8aa,0x6b0998a8a8a11aaa,0x8a88a8884b004b0a,0xa8b08b0992baa99a,0xaa899aab00afbaa,0xabab8a4b004b0aab,0x911804d0abaa8aba,0x2df4d80abaa8880b,0xf4b800084b00884e,0x4d8ab1e89898df7d,0x91189d8b08b04d88,0xdfab8a5e2dfa1e89,0x984b004b089d0bf7,0xfe08e4df00ab3e89,0x94b94b0006000600,0xaab89981e0a4ba4b,0x9a9806d2df1e08a,0x2e068b3e09e4df5e,0xb98980008008ab88,0x80fd06d2df80a8aa,0xb08e0f099aa9e811,0xf9aed2dfa94b004,0xb08b099abe0faa8e,0xbaa6e809081189d8,0xdab84b004b089d0a,0x99985b0b0b00b089,0x1e0b89990b980b98,0x9d2dfa99ff7dfab9,0x8d2df0b90b000b9,0x90b000b01e2df0b9,0xdf8aab95b990901e,0xdf92b670df899cd2,0x9a1e9ed2dfa9970,0x804fe04b004b06b9,0x7d2df1e08aaab899,0x4b994b1e09a984e0,0x8b8b4e04baa4b1e0,0xa8aab98982e0800,0x90b5b0b0007d2df8,0xdf9ab990b99880b1,0xf90bad2df9a99008,0xb03e2df0b98d2d,0x2e1e0f1c1ee0f0b0,0x6b6b7e2df6be0f7b,0x111e0f8e2df6e2df,0x4b1e1050555010,0x12217afb1ea0a04b,0xdcaa20020a81f0aa,0xe21e03e2aed81faa,0xdde2022600063e02,0xea1e05e21e0cdaac,0xaa7aaadcfbaa0a01,0x212eba170fa450df,0x2a06ba0aa9baaa2a,0x48df958df5200a02,0xfde2dfee2dfbcabe,0x19fae2d]) (by decide +kernel)
def n26_d7_7 := decStates xRoots6 wBank 10 48 [0x20a4df0d4020a4f7,0x5257a02149760080,0x1f4bf058292bc3f0,0x45fa923f8fa3f888,0xea2f4de1fc2e37,0xa106f8487513eb,0x4af0040216cdf054,0x397e130b65e82c2d,0x1f00402144df1bdf,0x10008a2678de289,0x31448f01c01144df,0x60116e018045783,0x800237c03008a70,0x47d802260046f802,0x40c008df0700c00,0x117e02018011f60,0xdf14c13008fb110,0x6826011f60082601,0x22ec1004c023f46,0x47d85e01176210,0x300436008df07036,0x5c0117e0206c011f,0x18023f8be008bf0,0x46f002030046f868,0x406008fe0040600,0x11de0400c011de0,0x3f018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_7 : LevelN true n26_T 7 n26_d7_7 := n26_g7 (decHints n26_P 856 [0xfe2df8b071f643df,0xdf38b0ab088df5db,0x7fae2df1f2dfa0f2,0xdf9b6bcdcd41f6b7,0x33b3b6b6babab78a,0xe6b3d3df2f0f2df3,0x6b9b6b16b2b171f0,0xb66db585dfdb6bdb,0xf2dfdb6bde2df9bd,0xedbadbfb2b2bdb1,0x1faaa2b99ad70dfa,0xee2dfa4b004b5aa8,0x5341f0afba2b81fa,0xdfdbdbabdb9b581f,0xb122171f6b29f2f2,0xbdbab1b1bdb336b1,0x1b47b7bdb00081f7,0xf2dfdbab80f9b41b,0x44c5f1edb2b2bdb3,0xdb0e1bdb3331b1e2,0xdb1b447b007b1bdb,0xdb4445f2df341b1b,0x41f040edb4324224,0x22341f6b881604df,0x6b0006b7b8823323,0xf8f2df41b1b47b7b,0x888f19df886b6b03,0xb83b6b6b3e86b8ab,0xf3b3b6b3b3b330e3,0xb8b3b0003b8bd85d,0xb022745df6b6b118,0xf2fc2df121af2df8,0xdfb88dfd73dff78d,0x3df1203df8b0473,0xbe60df6bb4f40f11,0x6ba095dfa6b6b4d6,0xf9d6b9d6b68adf9b,0xf51f2b4b004b5aad,0x8c6b112b9b9d103d,0xadf9b6b765df2b6b,0xf203df11223e6b3b,0x26b6b3b2b73b2be4,0xdf01b2112eb8df32,0x73f008b0408b0773,0xbae01e4040041b04,0x25df05bfb5bfb2e5,0xa03df05b0005b6,0x1b1e0903df005b0,0x404408b903df008b,0x25e01e31e204407e,0xb6b0007b5e05e39e,0x6b9b6b9b6b2b6b2,0x6b1e0d03df006b5e,0xb006b6b00613df00,0xb08dfba3df6e06b6,0xb2e08bbe2dfbc8df,0xe03df8b2e08b1e08,0x8b0713df8b008b0,0x2b6b7e08b008b8b0,0x6b2bc08df6bca3df,0x9bce2df6bcc8df9b,0xdf023df00803df6b,0xf00913dfb03dfea3,0x8dfb13df2b2b403d,0xf03dfb38df9b9b42,0xff13df24f00c03df,0x8df113df2b2b313d,0x813df138df9b9b33,0xf213df35f00513df,0xe13df2b9b2ba13d,0x12219b00e38df2b0,0xf78df183df8b012,0xb3b3450406f40f8b,0xb00073df978dfcc4,0x3dfbc53c4f323df8,0xf423dfabe43df52d,0xbb6fccaab33503a7,0xd3df5366f423df0a,0x493df59d3df9b75c,0x1f53044db5afab2b,0xdf7f523df00ab058,0xdf55e3df3bcd353c,0x336f623df2b2ba83,0x83df1a33b123cdcd,0x3f623df40fb78df2,0xd1abf192b2123cd8,0x8df1de3df4c7d0fc,0xd3cdcd3e7f80f4b,0x2b0d2b2b3d223d0d,0xee3df0d2b9fe3df9,0xd723df2b0d20d0d2,0xaf0e2ba8f823df0,0x72270d0d37ab392f,0xd72b99f3df92b788,0xa23df0d880d2772a,0xc53a2f56f0e2b54f,0x96fb23df05760dfb,0x383df80f60534554,0xf529cfb23df978df,0x6b7cf2b19211ef3d,0x149af081704df010,0xbf40f0cf0df14b41,0xdf1c14df21434df2,0xf0df8448df40f793,0xf240f1140fa33dfe,0x33df133df882a08d,0x6f0e40f483df40f0,0xf348df40f8b8b00b,0xdf233dfc23df333d,0x633df40f533dfd23,0x1df433dff23df40f,0xdbb011ff0dfb8f00,0xf10bb5fb48df40f4,0x3dfca8df0424dfb0,0x4dd08df150f6cf2,0x6c033dfda8df]) (by decide +kernel)
def n26_d7_8 := decStates xRoots6 wBank 10 48 [0x6008f705806008ef,0x7a0580c011fa1080,0x2300237c18018023,0x20117a398045f802,0x540235c6c008bf03,0x7b84c1a8047b8021,0x465008d702c35008,0x38045f06e0117e00,0x23f8010f40233c3,0x21a0046f80a1a0,0x72fc022fc5e008b7,0xa011be0091a011b,0x3f80101402378010,0x28047780202804,0x8ef0fc05008ef02,0x1080a011ee0b00a0,0x4023f426014023f4,0x117e318045f82002,0x22fc2b008bf1180,0x45f8780117c1e0,0x1008df068022f81a,0x3e02002011be6c00,0x40237c5d004023,0x46f84c008046f8a4,0x4001008df0f80100,0x119e05802011be0,0x43f0040233c08004,0x8046f8dc008046f,0x540]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_8 : LevelN true n26_T 7 n26_d7_8 := n26_g7 (decHints n26_P 749 [0xa8df01e08df51f0b,0xa8df010b6c133dfe,0x3b3b3d8c6c433dff,0xfaa8df80f1724df2,0xbb14d210b57f533d,0xb701df633dfe23df,0xf40f40f019211221,0x50f0b88c30f2801d,0x1dfa33df9b80f00,0x3d3d57c7c1cdcd1e,0x44df01f143df1885,0xb113b11043df01f7,0x3df01f01f7c887c3,0xf89fd33dfe33dfc3,0xdf243dff33dfb33d,0xf8c111df011dff01,0x443df983df07d44d,0x364df0c43df211df,0x993df673df08b000,0xb50f464df8b2e080,0x43df8664df723dfa,0x8b033220040400d,0x84f3e080773df,0x68dfc23df543df8b,0xbb4d0b00c48df5,0x1dfbb743df87a8df,0xbb4dbb8228c0b31,0x11df1ebb843dfbb0,0x4664668b8b00064,0x8bb43df533512210,0xe53df08b8b08b000,0xdf943df8ba43df00,0xdf0d48df968dfd23,0xfb58df40f208bb43,0x4df81e038f06001a,0xf489dfab8f08df46,0xe08b08b2e0abfe2d,0x54b5345040c43df7,0xb124318df04711df,0x68dfe73df548df14,0xbbf40f8b00373df3,0x73df1c74df120221,0x840f0473dfc58dff,0x2553df110222016f,0x53df153df8840f2,0xd58dfb6f2e40f00,0x653df8b8b040f40f,0x3df543df353df40f,0xf648df40f943df25,0xdfb11df453dff43d,0xe58df011299fc11,0xf05b01d11df9dcb,0x6bf58df9b684df1b,0xdf090f016cf43df0,0x6b068df9b9d1984,0x84df0909d6c053df,0xf06b168df9b151fa,0xb0268df9b16c153d,0x84df126b6c453df8,0xf6b9b933df984dfa,0x21121df753df553d,0xdfe68df1c84dfd0f,0x1221df853df2bcb8,0x6b80f9b019d12044,0x223dcbf953dfcb00,0xab80f5694df53d0,0x20223b921dfb53df,0xb9b2b7a94df3b33b,0x21dfd53dfc53df06,0xb0ab0581f5bc053a,0xfdbf53dfdbab80f9,0x56b6b5057b50b21d,0xab0db9bdb81fdbab,0x21ebf1edb2b2b0db,0xb80f9b0cb9dd0f20,0x3dfcb6be23df2b06,0xb027b20d21dfcb06,0xfcbcb9dcb6b6b226,0xcb6b0858df9be23d,0xb0e21df1ecb2b9b0,0xb0080583df060041,0xf2df7f4df1231df8,0xe40f11f4df352118,0xf763df0c73dfb6f0,0x1cf4df018df12ba,0xf4df4631df40f40f,0x8df2b60124318dff,0x2203df931df40f54,0x40f0553df005df91,0xbb31df823df888df,0x653df9c93b1b2023,0xdf923df988df40f0,0xdf9c9905df23cc31,0xa23dfa88df40f733,0x93b223b3b33b2b9f,0xc53df558df533df7,0x660fbf763df443df,0xf5fbfb515b5b1000,0xd63df825df0e63d,0xf00893df0f63df00,0xff23dff43df0c63d,0x63df000f48dff68d,0xf1000668b13f1e0d,0x2adf51118df005d,0x2e08b273df51f2df,0xdf8b8b0008b173df,0x8df078df033df053,0xb08b008b273df005,0x6b8b01b0413f8b08,0xe08b01b04400cf00,0x8ba9fc63df4]) (by decide +kernel)
def n26_d7_9 := decStates xRoots6 wBank 10 48 [0x1008df01c01008df,0x4678020113e0c00,0x6c01008cf058010,0x2011ee0a802011ae,0x5c070040235c1500,0x8046b80e008047,0x4022fc17008b7084,0x18044f88e0117e24,0x7008bf08c022fc2,0x47781002004779,0x705804008ef0fc04,0x8011f210808011e,0x8bf188022f40b0,0x117a0f0045e88a,0x8fd09852008fd1d,0x5f9fc0117e080a40,0xbf300022fc99008,0x113e070045f96201,0x22fc2a008bf0a80,0x4738b80117e3c8,0x22bd37008bf01c08,0x45f8480113e2700,0x8e717c022dcff0,0x6038dc011ee0387e,0x1c80008e70c0022d,0x11ee03848011ae0,0x7090]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_9 : LevelN true n26_T 7 n26_d7_9 := n26_g7 (decHints n26_P 911 [0xba6fd63df1e08b00,0x3df8b03c2213c208,0xb25f743df063df63,0x3512210041b1b408,0xdf00668b1e060853,0xb6f40f40f8b00773,0xdf3e013f5e080b6f,0xa128dfcf4df99103,0x608b0a73dfc1adfa,0x153df8b00873df00,0x158df178df133df,0x644013f5e0a73df,0xb333b3b223b00466,0xb08b666000b73df3,0xa93df0973df008,0x8df233df253df08b,0x5e0b73df0258df27,0x3220040583df484f,0x73df873df1b40843,0xa93df0973df1e01,0xf333df353dfa43df,0x8263df358df378d,0x1d2df0573df8b8b0,0x8b00441b440d2df0,0x273dfa73df1b3e0,0xab88b43dfb73df2e,0x6d2df08088b8b008,0x668b061e08b001b,0x53df8b08b000668b,0x458df478df433df4,0x7b1e013f0008b1e0,0x83df080008b008b0,0xbbb00081e08b000,0x883df00b183df81,0x3df1a45df37bcc9f,0xf941df0b83df2b28,0x53b223b455410f10,0x5df4be83df588533,0x10f0055d83df4bc4,0xff83dfc83df10f88,0x1b54fcfc41dfb41d,0xfbcd41df455454b4,0xf080f383df85760d,0x9b116b955df1e41d,0x16c2b06be45df2b5,0xfd2b59b116ba55df,0x6bb55df6b6c2b06b,0xb06b12b2b9b9b51f,0x1bdbd6c2b8b016c2,0x112b2bc55df80f2b,0xb1883b222b273b2b,0x2112112b9255df92,0xd2bd53df80fb93df,0x80f47f763dfbd88b,0x93df2b2b80f2b2b,0x8d8d2cf051df1e2b,0x32b373b2b19b30f1,0xba855dfa9b1883b3,0x8d9b778df3113119,0x2b9be6f863df8d88,0x9b293df2b2b30f9b,0xb9b1551df451df1e,0xba55dfb55df2b2b9,0x8d8d651df2b082b9,0x39b373b9b19b30f1,0xbaf55dfa9b1883b3,0x8d9b878df3113119,0xf9b07fa63df8d88,0xb393df9b9b30f9b3,0xc7c851df751df1e9,0x18853d3d51cdcd17,0x16b01f665df01f6b,0x3df7c887c3b113b1,0xdfb51df0e6b65fb6,0xb8df50f0b16b2c51,0xb8df10bbb2b26cf2,0x50f0b41b0b418f03,0xf50f0b84861df40b,0x1df14b534554961d,0x1df14b490f0412b6,0x75dfec541fd1f1c6,0x3df082bb93df9b14,0xc412210b0b4cf069,0xb2b1883b333b419,0xf40f9c12b0bb75df,0xbf0e2b0b880b0040,0x411410b41b14f9f0,0x1df02b10bbb271df,0xb46b485df4531237,0x2b0004f093df4114,0x1e07b0006b6b9b6b,0x6b00bcf6b00d63df,0x1df5454b451b4530,0xb6b2b6b2b6b00077,0xb2e07b0006b9b6b9,0xb2e06b00e63df006,0x4083b333b3b223,0x6b1e0808b08b2e04,0x490f1b43b2caf2e0,0xdb971df90f490f4b,0x6b7b3003ab336bdb,0x2b0eabdb000eab6b,0x6b9b6b2b1e0ab0ab,0x273df008b8b7b1e0,0xb8b8bbcf6b8b008b,0x6b6b1cbcb08b48b6,0xb1e16b6b17b10011,0xf473dfcb006b30f2,0x6b1e06b06b2b9b26,0x8b80008b8007b000,0x8082e086b6b41e0,0x47d2df]) (by decide +kernel)
def n26_d7_10 := decStates xRoots6 wBank 10 48 [0x701c022dc15008b7,0x4e0116e0b00e011c,0xa0022ec7c008bb0,0x6030de5f8920117c,0x78011bc9f0146f2f,0x5f8083797e008de4,0x46f01c032bdf81bc,0x1ba678fe4a0fe01,0x10f42033c012cc2,0x406f81000840678,0x506c01080cf05401,0x2101ba1f002101b,0x80b90902027c100,0x3781008040768a8,0x7c4d1fc0e134bf3a,0x6d93e550fe3c9545,0x43827c350e0b7004,0x6070578101c15e00,0x70e0b7534382bd4,0x23213e108705b8,0x50b88f2fc04190b9,0x7e0711e5f81a4797,0x538bf3d1f927cab1,0xe0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_10 : LevelN true n26_T 7 n26_d7_10 := n26_g7 (decHints n26_P 1363 [0x48b07b4004332200,0x8b0773df1e046b0,0x8008b07b4e06b1e,0xdf0008b3e081e08b,0x1c1c06b1e06b0a73,0x16b6b1116b815511,0x94fc73df6b886b1e,0x6b100f00f006b06b,0x33b116b6b3badf2b,0xba095dfa6b1883b3,0x800f30f2b3113116,0x9b7a0dfd73df00f8,0xb71dfa71df0e6b2b,0xfd1f70f9b100f00f,0xb1883b333b119b70,0x3113119ba195dfa9,0xf8800f30fcb8df,0x71df2e9bf4ff73df,0xb0b8118cbbd71dfc,0x12120e0b8c0050f0,0xdb8df31124242240,0xe31e24441b1b0442,0x4040460061b001b1,0x41b447e01e31e21e,0x2fe45e01e31e241b,0xd55df13e05e39e20,0x212221352119f2df,0x3df7b0006b004021,0x7a3df1e06b0000a,0x9b06b2b6b6b2b06b,0x6b00bcf6b09b6b6b,0x2b503df6e0da3df0,0x9b9b528df9a3df2b,0xb0bcf007b009c8df,0xb4a3df1e0f93df07,0xb9b4c8df3a3df2b2,0xf000bcf2e03c8df9,0x9b2b8a3df1e06a3d,0xc8df6e0fa3df002b,0x853351221033be0f,0xb47b7b6b0006b7b8,0xcd4bf1b3df8841b1,0xc81dfb81df0e6bcd,0x7b55533512210440,0x41b1b47b7b50006b,0x1df56b5552b3df88,0x33709df3b2223bd8,0xb2021228223b3b22,0x6e81df73b81e2128,0x24668b8b864df8b1,0x20b79df1c54df142,0x2020028b20225331,0xae4df5b222021122,0x6d9df1be4df15b1,0x5bf25df0151fb10,0xdf04b3df17b3df00,0x7118b3df009b3,0x422424745df1e05b,0xf3b422408b2108b0,0x33b207d9df3bce4d,0xc3adf03b2e0223b3,0x2023b3b202202202,0xb8d9df3b44002022,0x12e2123b3b223323,0xf28b20225b3df3b2,0x3c83c22f81df7b3d,0x122123c3c224c4c2,0x20226b3df3b22122,0x83b091df8b3df28b,0x224223b333b2083b,0x3b023b28b08b2e04,0x73b773b002022202,0x23b73b73b3b9d9df,0x3b3b22773b773b22,0x782b8b1f3b773b22,0xb73b27776b3df21e,0xe723b3b273b73b73,0x1277227727191df1,0x11e5b2c11172b18c,0x1e072b77718b3df1,0xdf303df110b112b,0x73e0040dfdf2df04,0x1e07b0007b079b9b,0x9b9b7eb15bb0f5b1,0xbeb11e0ab3df2e07,0xd1f104fe0b0f5b15,0xb3df9b1575dfec50,0x1df75fcb3df882bd,0x8853351221011029,0x1b47b7b6b0006b7b,0xe6b37fbb3df8841b,0x810b0491df391df0,0x440591df0b2b0b,0xb7b0b85335022,0xb841b1b47b7b50f0,0x4691df2e0bfb3df0,0x53352442013c0422,0x20b2663b0003b622,0xb8ceaf0c3df3e,0xb81e0b2280b50f0b,0x3351e2013c042240,0xc3df0003c3df6225,0x3df22883e20b2662,0x10991df9a91df91c,0x2c5fbfb505b5b001,0xb6b5b660e5b2c0b,0xc0b0b5b5b0b1c3df,0xb5b8b8b118b0b0b2,0xb0b5b5b56b9b58b5,0x3df50f6b5b665b00,0xb50f0b5b5b50f2c,0x4d0b050f50f2c50f,0xf0b99baa6b090b00,0xb6b0b000b7b0b50,0x802c6e0b90b3c3df,0xb0b6b6b7b022000b,0x2df0b80b88228880,0xb7b50f0b7b00888d,0xb220b980b7b7b227,0xdf3b83b42242c0b0,0x3b6221e31e22b4,0x23b33b4e272663b0,0xa1df7331e24c3df3,0xb3b3b4df73b773b0,0x3b773b2223b73b73,0x3df73b223b3b2277,0xe7bd2b2bbd73b75c,0xb773b27774c3df21,0x723b3b273b73b773,0x2772277271a1df1e,0x7c3b2e1804df0404,0x4df13b1111e57c3b,0x3b7c113b13b1e184,0x5df70f504044c3e1,0x221b441b424c3167,0xb01b1b73330e1b72,0xb71b447b007b06b6,0xf3247444737241b1,0x2a1df74342226c3d,0x31e2e70df8854774,0x20454b4b54449b1e,0xc371f5bcbc449b42,0xac3dfd]) (by decide +kernel)
def n26_d7_11 := decStates xRoots6 wBank 10 48 [0x3048e22fc1a7e8bf,0x6a261be00838261b,0x33c010244c37c010,0x6008986f81000898,0x30f90047a030df01,0x40f4061de020f40,0xc3ec015840c37c,0x58020e0186d8120e,0x1c030fb0201c030e,0x186f8e00617e108,0x701009030fb00409,0x36090185f8340617,0x40c33c040040c3,0x75830008186f810,0x404030fb0200403,0x61760c008061f21,0xaf02010030ef038,0x617a0a0185e82c06,0x4427c13110bb53c0,0x885d8022213c008,0x30056227c891fc22,0x26099b6048a6099f,0x3f4010241337c011,0x61e0265d82004826,0x200104ccf048132f,0x99f608002099ba0,0x4bb058132bc071b4,0xa009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_11 : LevelN true n26_T 7 n26_d7_11 := n26_g7 (decHints n26_P 1002 [0xc33dbcd1fd0f2cd5,0xaabc3df38b071f5d,0x33b55333a64df3b3,0x3331f33b333e39df,0x3dfdc3df33533b3b,0x64df4a1dfcc3df32,0x4df4fc3df8b071ff,0x8b000a4df71f045b,0x50e5b5a1df3b33b2,0x15dfcc5b6fb2e5b5,0x5bc05df0665b5bb,0x3dfcc5bfb0e5b55b,0xb5bcc3dffb5b5bec,0x32adfda9df4b4b5,0x3c24bccdc3dfdb8b,0xb77232238833c223,0xf8877222babd1f8a,0x3df887887339b8a1,0x15b5b115b6a1df0d,0xfab23ab20d3df5fb,0xab35b64dfab34d3d,0x37a1dfe40df7dc9b,0x83ab385333c64df8,0x3df83353883331f3,0x591f8a1df1d3df42,0x849df557755d64df,0xdf1e575fbfb5591f,0x1de64df551d551d3,0x3ab34d3df535223,0xccfab33d8d3df0ab,0xdd3dfab8caa4df35,0xf25223da1df7dc5,0x3035d3df39f53dbd,0xdf835322aa538b05,0x3e3533ab22323bf4,0xdf6d3df8c6f331e8,0xb5b15fb5b665bea1,0x5df06fbcc6fbfb15,0xdfcc0efb5fb0fbd0,0xdffb1d3df1efbfd3,0xfab2233c2aafb6d3,0xdf591f55acc3abc6,0x55b0f5bfb5bfb465,0xf75ed3df5b5b2b2b,0xe5fbfb56d3df0d3d,0x5df551d5fbfb79b1,0x2bd1fec9b771d956,0xfec0e3df1e23232b,0x9bbc49fc6f9b5d3d,0x84c84c55331e9b77,0x8ab70fecab255a1f,0xe3df833838855787,0x1dfed3df884c4c80,0xa5fbfb5d5f75b12b,0x1f0aa51f99a770df,0xfaa4b004ba00a0a8,0xba9d3df81faa2d3d,0xadb0aadc22a7aaf,0xaadcaa20028b008b,0x71fcdadbadbadcdb,0xdbdb0bcbcdc22bc,0xdcbccd20028b008b,0xbdbbcdcdb8d3dfcd,0x2b2b72e233ad3abd,0x222722333ab32722,0x41b1b5443b1df727,0x1b1bcc3331b1e244,0x454600603f2dfab0,0xf0f3ab2e31e21e43,0x4b4b5db523dfabdb,0xb41b444b1dfcc225,0xdfabdbcc2e31e241,0x2fe454b4b5db2f2,0x1df4b4bcc55e3be2,0xab1b3570fab3355b,0x373ab1e353ab339b,0x1dfc60df1e31e3df,0xa33a0122150056b,0x7b00a07ba7b337b0,0xadbabdbaba41b1b4,0x1b4aaadbaaaabdba,0x3533512210041b,0x553b3b8b00060063,0xf8c533cd8a4df3e0,0x3b3bb1df3bcd6e3d,0xb3322533833de4df,0x3533b9e3df3b2223,0xb1df7623df83b81e,0xcd48f3b31203cd3c,0xf41f74c30fac9df1,0x77ab777dcab7fb1d,0xb7ab2233722ab1e5,0x3cd3bc777e3df2b2,0x15b1fb5baa3512cd,0xb5b115b9df1ee4df,0xb1101e05df061165,0x11be3df1fb5b5b1f,0xfb5b5b1fb71ae3df,0xf24c84c22a17fb11,0x2122124ccd22b1ad,0x4c22f0f524c8211e,0x3df22b68fae3dfab,0x9dfaa45dfa12914e,0xa00a0a6b099fda6b,0xdf51fde3df4b004b,0xbaa99a240dfaa5e3,0xb1e7557dc1199aa2,0x9e3df332b6e3df72,0x2b75552b75755227,0x22]) (by decide +kernel)
def n26_d7_12 := decStates xRoots6 wBank 10 48 [0x40133b4ac04cbb,0x564d842080267e81,0xbcbb0d42f2ec011,0x179560085e4d812,0x42f2ec070bcbb02,0x93c6f842179762,0xc42bd60310bf040,0x580e6f976a80fe40,0x1c0d8fb0041c0d8d,0x1f6038021b1be038,0x7038362ec0701036,0x7e173f85f85cfd97,0x2fc010b89f0242e2,0x45f8101715e0085c,0x747f0842e2fc900b,0x5f17eff0fe820fef,0xcf00465018df01c,0x812031be0087a03,0x62f40b024063f40,0xc678240317e0d0,0x705401018df02001,0x2031be0d802031b,0x3741b0040633c210,0x80c6e8160080c,0x18fe01c01018de06,0x38020]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_12 : LevelN true n26_T 7 n26_d7_12 := n26_g7 (decHints n26_P 1104 [0xdf2d2b721e3233dc,0xf92d973e2722b8e3,0x1040df1222b7222a,0x2b115b5b48adfb0f,0xae3dfd5f7115b5b1,0x2b111b0f5d5f5571,0x558adf11eb15b5b7,0x225e31e21e31e2eb,0xf3df3f3df00fe2ad,0xd99ad2f3df923df5,0x1df994f3dfad5e2a,0x22780d0d3ab3ad6c,0x7ad70d279970d0d7,0xe0d80d80d0d220d,0x2b0d730d3dc0dab3,0x70d0dec70d2220d7,0xf3df0e0d82772799,0xe21e31e205f2e0d6,0x3df00fe2ad225e31,0x2ad99ad8a23df86f,0x9c1df998f3dfad5e,0x5b5bfb7fb91ffbad,0xdfb2bfb7fbadfb7,0xd775b5b75bfbfb5b,0xdf5b0d2b2b0d7ada,0x75b75b75bad778f3,0x75b2cadad2e5b75b,0x3835b775bad5b7ad,0x2727880e0d80d8ab,0xdf989ad782b2b82b,0x3932ad78722879d2,0xd2929ad997999ada,0x222e9a70df990d9a,0xd2b0da3932ad999,0x999ad2929ad90d99,0x4b9df829922c9997,0x3f0f7a1adf2233c2,0xab15005883822382,0xb007b0dbdb08812b,0xb88dbab88db66db7,0x1b12214004afb1ed,0x7b007b4dbdb41b33,0xeab41b1bdb1b4ab,0xbdbabdb4e3dfabdb,0x880e0d80d8ab383d,0xdf0d86b6b86b2828,0x2280dad2df989cf3,0x4e35321c0df0d80d,0x3113331f35353555,0xdf5b23dfdf3df335,0x60df5df3df053fc1,0xf05454da9df88537,0x129121522b06df3d,0x70fa1f151155570f,0x11170f111570f2e5,0x1170f70f3313170f,0xb0d1df11b11b70f1,0xf11b085ec1dc80f6,0xdc0806b10411904d,0xb1b4dcf304df5ec1,0xdf80233232231141,0xf504df11600608f2,0x118304df5511204d,0x41b1b44d1df404df,0x5b2e1a04df41b1b4,0x7b117b5fbfb5b15b,0x55115b665b06b6b0,0x2df8411eb11404df,0x31331eb8b008b49f,0x22023323390f228,0xf88841b1b47b007b,0x2310011e90f8c890,0xb007b06b80233232,0xb2b89b1e841b1b47,0x7b7b18d1dfe04dfa,0xb0e0f80233232231,0xf188141b1b47b007,0x141411fd15e0f1e0,0xf0b01954df0144b1,0x3df85f112180e44d,0x121229c2160162c2,0x1122101e54df0533,0x4df22212212314df,0x905df1212d23df21,0xdd1df3b3d1240f0b,0xb23b3d8c9df41f2b,0xfd0fdcd0f2e21bf3,0xf3dec3d614df22d0,0x3df714df2211114d,0xf514df44f414dfe2,0x4d219f9df00bfd1d,0x115b5b9c9c1814df,0x1f05df0611651fb1,0xf1b14dfce8df1110,0x5b1f8df5b111524d,0x1117f23dff14df11,0xdfc75dfac11d14df,0x24df01135df00235,0xd2df121218333df6,0xb211600660060b2,0x33df8b008b0335df,0x23b22e75df23bac4,0x603be15df03b333b,0xb122624df2212600,0xb2233df024df2223,0xb85fa14df23b3b23,0x23b513c5122c0f23,0x23b3b83e212d0adf,0x1df73b221533dfab,0xcd3c22c0f23c4e,0x24df3e2128b8b23c,0x3d1e2414df633df1,0xf8225e1dfd14df21,0x2200880ab888e35d,0xbbbbde8df88b8b20,0x4df8ab214df024df,0xf14df840f8228812,0x19df84d02887e1df,0x1d]) (by decide +kernel)
def n26_d7_13 := decStates xRoots6 wBank 10 48 [0x7020063bcc10189f,0x480313e2a80c5f80,0x3080627c15018bf0,0x64700c5782c0315e,0x34b1018bd06c062b,0x300c5e8300400c7,0x4062f41801c063f5,0x619e00812461beb1,0x632fccd17c080048,0xfc4217a2b0fe091,0x7005ff274015909d,0x1a5e86a0697a398f,0x349d0240d2f4340,0x695a0081a5e802,0x1c0d2f490034bd02,0x1081a5e8820697a0,0x4091b0bf00485274,0x78561a97e008d84f,0x10d4df0f8010d4d,0x6a7c8461a93e058,0x527c1e0d4bd02c04,0x6a5d83a1a96e1506,0x37c010146537c280,0x4003f808008ca]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_13 : LevelN true n26_T 7 n26_d7_13 := n26_g7 (decHints n26_P 1259 [0x3b23b4422023b422,0x8b008b03bbb03b33,0x3b2e2bbbb2223b12,0x15b006bbbbb3b2,0x1924dff14dfb6adf,0x11324df3a3dfb0f,0x4d1ae1df12400b1b,0x3b6b03b333b23b22,0x8b4422c0f23b40,0x223b23b211e23b8b,0xb006b9e1df324df,0x1212224d12124001,0x2166006014d0533,0x212124d822216622,0x9d51f0b9224d1221,0x4d4d0770dfaa51f,0x51f0004d4b8b008b,0x2f8df951fc6adf4b,0x51f724df4dc14df9,0xb053312122113e4d,0x44266614bb00101b,0x2112221121211e21,0x6006014d05331212,0x4d4d222144266614,0x21bbbb2221121212,0xb1212213b1212212,0xbe1df1222a24df23,0x1cb1010100715b5b,0xf514dfbb924df1e,0xeb1bb11e71d14dfb,0x8115e8dc8223e1eb,0xce1df824df223d88,0x24df714df2002288,0x122124d121924df1,0x3b12518df221213b,0x121b2221bb121122,0x65b5bde1df3b3122,0xb65b15b15b5b615b,0x12e5b15b015b0615,0xb15b5b15b5bb24df,0x21b2221b29115b15,0xdf8bb1e71e2101fe,0x12e211e21e1bb733,0x21ee1df5e11e72e2,0x220c24df4dbe8df1,0x17b533511222bb10,0x1b47b004d07b17b1,0x24df14d3f8df141b,0xecbb1172e1bb171d,0xec3b3d3decec2a1f,0x77c3b139df7cec3d,0x113b101f01f17c3b,0x4df139df3d3dec3b,0xfd6f034df833df23,0x13b13b1af1df134d,0x3b8e03b13b13c13c,0xe03b3d83b8b6e01e,0x3be4044de21e406f,0xb0224e05e35e01e,0x338c3558c028c200,0x1b1b47b007b02205,0xb434df0b88c30f4,0xc1818af5e0b30f8c,0xc17c7c57cab587c7,0xf3b7c1117c3b17c7,0xe7c87c87c7c144d,0xc3b344df3b1e53e1,0xbb33df83c13b1e17,0xdc7ccd1102df1e13,0x3d7c580f7c7c17c1,0xc7c17c7c557c7cec,0x4df0e7c83b113b17,0xb13b1202df2e7c83,0x13c1513b13c13c13,0x4df3b53b3b54e13c,0xfc34df1634df3bb3,0xab85734df13be34d,0x33dff34df8834df5,0xf51e8f818d33dfc,0xfa34df11551f0f5f,0xe1402df502dfd34d,0x17c3b544df3b1e58,0xdf13b1e1944df13b,0x1153b2e1e33df044,0xfe13b113b602df15,0xf244df7c3e11e506,0x55e1a34df17cf33d,0x3df83bbe1eb3e11e,0x13b3e11e513b3bd9,0x87c881813b1117c1,0xdf044df801f80e7c,0xdf880fab58588f34,0x1f88118802df244,0x81444df3b81bd2df,0x1181101f81e13b11,0xf7c87c01f11e5181,0x6e1644df18118101,0xf7c01f87c243df7c,0xc1e17c111e51d34d,0x4144de21e41e1eb7,0x343df8a44df1e3be,0xb44df15e314b4b18,0x4df02b1a02df4b4b,0x23be02df3b33b27a,0xbf15df01e33e2c0f,0xdf8331e272600603,0xf88ab272b3af7443,0xdfab3b2203b2085d,0x8883b220385df2f3,0x353b223b44855584,0x880054b4b510f853,0x283b1881880e10f8,0x1821991bd873b822,0xd8c888bd4e822811,0x833383b1881883eb,0x8111831aa18d873b,0xabab8d1e88d2e833,0xdf0b4122180b0e8d,0xb440b0be85dfa75,0x10b0b10b0b3b33,0xab118bb0e0b80b0b,0xbb8001ebbd0fbbbb,0x3b333b1881884dbb,0x338111831aa100f8,0xf00fab88800f2e8,0xd8f11810205df1b0,0x43df0f44df659df3,0x5f1531210105df05,0x1221883220054df9,0x847b007b03300330,0xbcbc886b84480e1b]) (by decide +kernel)
def n26_d7_14 := decStates xRoots6 wBank 10 48 [0x51fc27274bf8047f,0x3e838fe3fa0e5f93,0x2bcba0dc9f004372,0x65f83a1b97e0406e,0x5cbe8083727c2c0d,0x678020287a6780e1,0x4010f4cf010010f4,0x293e038021e99e0a,0x342fc1d0d0bf0056,0xbc5b84e1a17e180,0x21ee031fc5e1dc07,0x7f028fe00c084b87,0x37c122c8bf01cbf2,0x91a678020491a,0x14fd00409014df02,0x678240297e080120,0x401014df02001014,0x29be0d802029be0a,0x1b0040533c210040,0xa6e87c0080a6e8,0x601c01014de04001,0x20293e03802029f,0x14bf01c08014ef3,0x20297e1200a4f8aa,0xc20149f05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_14 : LevelN true n26_T 7 n26_d7_14 := n26_g7 (decHints n26_P 1152 [0x7b04400330122155,0x6b84480e1b547b00,0x45df141f1c1bc558,0x354df254df6b86b5,0x53351221886e2df,0x1b847b007b081118,0x54df886b8884480e,0x6b8840cb40112df1,0x12210b84dbb212df,0xb47b007b04405335,0xebb8bbbb4480e1bb,0x3c053353e2c0f280,0x3df81e2bb2600601,0xbb22312df654df74,0xdfbb3b333b1e21b2,0x2bb4b4bbbbb3b46a,0x54df22843df822bb,0xb510015b5b412df7,0x1107bbbbb7b5fbf,0xdf5b754df666bb5b,0x654df1ebb5b5b36a,0xdf1013ebb854dfbb,0x354dbb4afbb2846a,0xbb854df3041f3387,0x11058ab51221224d,0xb2bbbb2242260060,0xbb7b02200bb804eb,0xbb880ebb8bb82288,0x4664774df1211616,0x759df51333112122,0xdf12e21201f54df0,0x16162121943dfa54,0x2424120b4df11312,0x211204dfd54df12e,0x2201064df0222335,0x8b8b00405312232,0xe4df8b606061b4df,0x8b040444044e4df5,0x3e33e2068b6a43df,0x8b60606008b00044,0x4df2e08e4df9e4df,0x39dfa79df214dfa5,0x2121000b43df08b2,0x22020b43df8b3535,0x260061e053312662,0x2df3c04043e01e20,0xccb490f4cb6b0661,0xb4df46b41c6b0613,0x8ab1e8086e0613cf,0x4df082e08b08bab8,0x8e8df564df86e076,0xab8c3df589dfab8,0xdf2e08ab8ab1e85e,0xab8664df81e0364,0x35244211b1b102fe,0xb1b47b007b422453,0x553390f121121241,0x79e8dfdcab534df7,0xb5ab003dfab964df,0xf7887355356c0dfa,0xf8f858e43df8b64d,0xdc73dbf55c64df35,0x64df535535775dc7,0x812df712dfe64dfd,0x21e01e4355335535,0xe2be40443e01e31e,0x3002e35e21e01e31,0x7b033003301221,0xababdb8841b1b47b,0x4b5541b4dbdb88db,0xb0c69dffd4df9254,0xf4374df9d1474df8,0xdf4a4df90f040c4d,0xb3128b001a4dfa69,0xe1fe1f0e5bc12df3,0xb5b5b735dffb1e5b,0xb225df15b6b69dff,0x5df015df5b0665b5,0x12e5b15b005b5b31,0x4b15b110e5b574df,0xdf859df5a4df2120,0x2df3b3d1240f02a4,0xdffc9dfb89df12d1,0xdf674df7ec30fdc9,0x59df0e4df2021e12,0x65b874df9d128b09,0x1835dffb1e10e5b6,0x5df106116a59df51,0x4df110011415df11,0x11784df1b74df1f7,0x84df1115b5b084df,0x59df3ac171f43df1,0x99df1b010535dfb,0x2df118353df884df,0x1b616006c59df33d,0x8b008bd59dfa1e1f,0x23b224664ac453df,0xe59df3b3b3333b3b,0x9df663b03b325df0,0x22122884df221219,0x23b253df284df3b2,0x3b224142d8fa74df,0xadf3b3333ba89df2,0xf384df14e2123b95,0xdf22d74df3b2653d,0xdf23c1e2322dff74,0x3c4cc5adf4c3cc89,0x2122122123ca5adf,0xf084df22e74df3b2,0xf59dfab2e800422d,0xcb8384df8b8b8800,0x2ab8a54df284dfcb,0x886af184df840f2,0xb42242219d0069df,0x9df3b3b3333b3b23,0x128b008b03bcb016,0xcb23b22cbcb3b222,0xf90f06b269df9bcb,0x31584df4a3df184d,0xdf0190f006b369df,0x33b3b23b229d1922,0x3b6b0469df3b3b33,0x3b2228b008b42240,0x3822df584df23b12,0x190f1b0106b569df,0xdf5133311212229d,0x46646006019d0669,0x229d121129d81222]) (by decide +kernel)
def n26_d7_15 := decStates xRoots6 wBank 10 48 [0x7238052bc16014af,0x5a2a00a5c8360295,0x40053f408040053,0x23193c008c64f842,0x7c4b1fc0718cbf00,0x5f8023813c008e04,0xbf088702fd541c0,0x315e0088c4f81223,0x2b2fc21118bf0204,0x565c8021593e048,0x1024df01c2b2fc04,0x3e1f002049be0200,0x40937c10004093,0x26b82a008126b816,0x7c47024bf01c0102,0x5808049f2118124,0x40e024bf078092f4,0x3816049ee150124f,0x30024b717c092dc0,0x125b80e120126b8,0x11a88f0a0092ec27,0x2a3fa043f94e3f80,0x43c2fc010f09f5,0x110785d8101e15e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_15 : LevelN true n26_T 7 n26_d7_15 := n26_g7 (decHints n26_P 1290 [0xdfa51f51f4d51f99,0x69df770df51fa195,0x4b9d009d09d9d07,0x4df51f99c84df4b0,0x2211509df51f9dc7,0xb0869df513331121,0x12224664cb00101c,0x1333112122112112,0x1f661019d0969df5,0x1129d9d12224664e,0x3b3b2221221cbcb2,0x73b73b73b595df77,0x273b73b773b08adf,0x4df3b773b223b3b2,0x4df21e78853df867,0xb73b73b73b2777e7,0xa22df1e723b3b273,0xf15b5b277227727,0x2e1dbadf71d89dfb,0xf115b5b112badf2b,0x1b0f7b0f7771084d,0x7ebadfe89df11eb1,0x1b224441b1b144eb,0x5df0f0f312e3210e,0x4424441460060142,0xd84dfcb1e31212e2,0x2df1231e1cb953df,0xe312e241b41b44e2,0xe39e23202fe46e12,0xfab9b01f22df1e15,0x2149d1d84df090,0x3194df511222cb12,0xd07b17b117b55733,0x294df41b1b47b009,0x94df9d1a53dfcb1,0x1b1b4111cb2e1711,0x260061e053353e24,0x4d3df494dfcd5e20,0xd2e21b21b227e0cd,0x5e0cdac3df394dfc,0x94df53dcbe00efe2,0xf494dfcd35230f3,0x20ab41f23d200223,0xb4c32df340df53d7,0x3c5ab33813e241b1,0x53e252600603dab0,0x94df22b53dfab588,0x15b5b15b5bd32df5,0x57b115fbfbf50df1,0xe5b665b06b6b07b5,0x5594df1e5f50df50,0x2c8b008b1552c575,0xca4df00f8c23b20,0xf32df794df3b33b2,0xb2e323b4e241b1b4,0x2600603b525df033,0x994df3b3333b6e27,0xf722894df32c53df,0x5df773b3b222042d,0x455df73b73b73b59,0x3b3b2273b73b773b,0x73b777b94df73b22,0x21e78d53df8794df,0xb73b73b2777894df,0xdf1e723b3b273b73,0xc8ab277227727142,0x72cd2df78994df8,0x6a4df531210405df,0xd94df03a4df304df,0xb33b1b203b2342df,0x442df3f3dfeb9df3,0xbabb05df434df3c2,0x542df6f3dffb9dfb,0xd94df3b2203b33b2,0x773df04040642df,0x264df0033300222,0x2e082e08b1e08b5e,0x8b1e08b3e0364df8,0xd440df731cd9b1e0,0xf10f742df09a4df0,0xf22210f3b455480,0x5510f33310f573b1,0xf10f80054b4b588,0x2bbd842df1e10f81,0x1bdbd795df41fbd1,0x18873bbd222bd3b1,0xf41fea4df2112199,0x94df8bdbd88c794d,0xf6ebd41f8c41fbdd,0xdfd0f8d19b8d942d,0x3338d3b118d8dd8a,0xf31131aa18873b8d,0x94df88d8d8bc699d,0xf6e8dd0fd0fbc8df,0xdf5ec80f1d1fa42d,0xf08b1fea4df8d6a4,0xb12b0bb42df0ba4d,0xb419c43c10b2220,0x10b0bdc3b0b3330b,0x42df4e0b80010b0b,0xabdb670df8664dfc,0xeabdbdb3330edb,0xab0dbbcabdbab0,0x80ecb11cbcb16bcb,0x4df00d0fdc9df1e1,0xd0cb609dfd0fcb2a,0xe0764df82e080009,0x11c1c16b1c1e08b3,0xf881e188551c1c51,0xf00e0f01c1c3a4d,0x70fd1f70f00f19b0,0xf33300f3b1100f,0x9df31131aa18873b,0x4df800f00f8d0ffc,0xdf1e00fbcbc00f5a,0x603fe04e4df00d42,0xa4ba4b94b94b3e,0xf99774df0001b4df,0x339dfaa799df314d,0xa90b4df0e53df1e0,0x7228c03b3b5e09,0x7b0220007338c0,0x6b7bc78c41b1b47b,0x73b4df7772b4df6b,0xbc222bc1cdcd8c77,0xb033000bc333bc01,0xd0fdc41b1b47b007,0xbc0b0df4b4df6b6b,0x533bc01221551e,0x41b1b47b007b0440,0x57555b4dfdbdb5bc,0xb012215541b1b4db,0x56006033000ab33a,0x4df7b4dfab8b4df5,0xdfab5abab5cdabb5,0xf6b4df7e3dfabf53,0x1b1b4041b1b4e42d,0x15b5b11e581f5bc4,0x7b557b005fbfbbc0,0x5bc55b665b0fbdb0,0xb57556b4dfdbdb1e,0x51e305570fab1e5d,0xb4dfab7abab9bab5,0xbcbc0eab79]) (by decide +kernel)
def n26_d7_16 := decStates xRoots6 wBank 10 48 [0x709c772fc070f0be,0x323f8fe2c97e3b8f,0x101a2f4010689f1,0x6110345f8f00d17e,0x7c30068bf0201a2b,0x5d8580d17e038345,0x9f01c1a2f878068,0x115e008244f00209,0x122fc04048bf05c1,0x245f8200917e720,0x159c9f0056627c0b,0x26782aa50026f80,0x27e070049f06e060,0x24f83e0091e85802,0x49f07c012bc1f00,0x93e4e0024f82e0,0x40127c49004bf124,0x38024f9da0093e23,0x137c080100133c8,0x36020026f82a020,0x4004cf08404004df,0x3216008009b60d80,0x5a0012740b010013,0xf0024e8ea0093a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_16 : LevelN true n26_T 7 n26_d7_16 := n26_g7 (decHints n26_P 1328 [0x52bab71fab00dbab,0xcdbabab0edbabdb5,0x4df0e6b811c51c11,0x6b6b7e2dfdb4dfcb,0xf511d0f222ed9df1,0x1105541f333eb4d,0x6b6b41b1b47b007b,0xfbb4df1b0dfab4df,0xe6bbb047312f42d,0xb190f6b9dcb052df,0x332c4df51d0f222c,0xb444d0f055359df3,0xdf41b1b47b007b0c,0xc4df0ecb8d0f3c4,0xdf1ecb809dfd0fcb,0x14df4e241b1b4152,0x59df3336c4df524,0xcb26006013c0f0f5,0x3df7c4df414df6e2,0x2df5c4df24c4df06,0x8adfd0f0d4df2225,0xdc3339c4dfd0fbcd,0xdc0ed0f1d4df2211,0x5f4c4df9b9b5d3df,0xc4df22dcac4df224,0x5dc3dc3dbc352df8,0xccb22d0fd1f9c4df,0x22d0fd1f64fcd53b,0x14df000cb15b5bcb,0xffb91ffbfc4df515,0xf07bcbcb7b55159d,0x5b665b0cb111cc4d,0xcbcb514df5b5bb0f,0xcb5c4df0ecbdc4df,0x79b12ecbb0f8c4df,0xcbcc4df2cb6b01cb,0x4df2b90f0ab9b09d,0xdc4dfcb7c4df6b71,0xb3341f530cb29dcb,0xf9dcb2d0fac4dfa,0xfd1f70fd1f3d70f7,0x5dcdcec3d614df70,0xfaa00f00f3d9b00f,0x70fd1f300f00f300,0xc4df9b9b614df70f,0xc4dfd1fbc4dff6f6,0x452dffc4df0e5dfe,0x259df9b714dfcb,0xb6bcb222b9b90f8c,0x41b1b4cb6b9d0ec,0xe066006533512210,0x99874df8b00068b1,0x39dfaa899df814df,0xb01b1e08b08b5e08,0xdfc24df99374df01,0xb8b6e0c49dfaa399,0x8b6e0a4ba4b94b94,0x7b08fe09a97d4df,0xf0163df5e0163df0,0x3df2e06d4df04d4d,0xff65df108d4df016,0x7d4dffd35211104d,0xb12474dfad4df8b0,0xbb210f3dfcf9df90,0x4df7f3dfdf9df90b,0xf993b223b53120ed,0x12210041b1b4ad4d,0xcc00063361e06336,0x22241b1b43e05599,0x260061e05331266,0x1b0263df048e01e2,0x3b223b2e6003e606,0x1e600661e03b333b,0x1b2200222020200,0x261e05335644601b,0xa11009c5e022661e,0x61e0533562261e0a,0xba4b94b94b5e0622,0xf4b004b5e4df00a4,0x74df000d35df1e4d,0xfaa999df914df999,0xf6e4dfc94df0939d,0x94b94b0363df463d,0x4b5e4df60a4ba4b,0x3b3df909a92e4df6,0x2e08b4e03d8dfa00,0xdf001b01b0001b8b,0x33512218b008b563,0xb668b2e068b64465,0x4b6e08b008b8b008,0x4b1e0a4ba4b94b9,0x4b664b2e0663df1e,0x4b004b4b004b4b00,0x8aaab8998008b7e0,0x8b08b0083df081e0,0x80660533512211e0,0x212120061e068b60,0x11b3c1b222745df2,0x3b6422453352442,0x2dfae4df22663b00,0x1c54dfce4df2e1e5,0x50220183df8ab81e,0xbe4df60060220533,0x41b1b4110b1f52df,0xf83338113e311313,0x32232381221283d,0xb33c3600601b3df8,0xe30030398fee4dfa,0xe312215e01e31e81,0x5454000360061e01,0xe2383df8331e431f,0x602b3df5031b1b31,0x5df5b11162df5600,0xf4df5b5bfb115b50,0xf605df111f45df10,0xd3df56f8df11404d,0x5df1061165b5b116,0xffb5b0011615df21,0x1121adf115b13f4d,0xf055dfac152f4df1,0x4df1035df10635d,0x614d2df13532122c,0x35212f04df001600,0xe242412ac98b008b,0x705df3b122055df2,0x22333b23b3b504df,0xdf003b03be25df02,0xb323b3b223222014,0xe35395ffe4df33b3,0xf3df0f805df33223,0xf003334e9df7f8d,0x2323d4f4df8b8b3f,0x33362df2f4df3523,0xb35df3c104fe2122,0xdf1e2894df23c13c,0xc219918763df8d94,0xdf1e21e13c13c123,0xdf993f4df12e24c3,0xc3c100fe30331462,0xe35e01e35e01e313,0x232321333e02e301,0x1332332323232232,0xdf1e3d99df313c3c,0x331aa18963df8e94,0x1e31e13c13c12223,0xaa8f4df12e35d8df,0xc102fe31331762df,0x4df1e3e99df313c3,0x2e31aa18a63df8f9,0xdf1e31e13c13c13c,0xdfaa9f4df12e36d8,0x1862]) (by decide +kernel)
def n26_d7_17 := decStates xRoots6 wBank 10 48 [0x10049d05509004df,0x24f837040026783,0x4bf0380127cb00,0x93f048024f81c,0x640127c570049f43,0x9be0407c0099e3,0x4080400133c070f8,0x580267858080026f,0x4f01c0b004df0200,0x100099e0a810009,0x123c180200133c07,0x24f9140093e3080,0x49f22c0127c5f0,0x20097e0e8024fad2,0x600127c550049f07,0x180025f8600093e2,0x133c1552c0133c,0x9be078024780e40,0x1f1980127c070900,0xe0a8026fa1a009,0x30540133c150049f,0x24f830038026f83,0x27c1b01c0133c070,0x24f84e0097e13802,0x3c2c0600137c7f00,0x2c0091f050024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_17 : LevelN true n26_T 7 n26_d7_17 := n26_g7 (decHints n26_P 1534 [0x5d2df111e24a65df,0xe0a4ba4b14b91000,0x5e03baa3b19918b6,0x6402be08b6e09191,0x3b26963b02202264,0x223b221e09333b20,0x22212e2120020220,0x33b11b3c1b23b223,0x223b2231e2424332,0x603b035df024242,0x1962df505df3b360,0x5df70fab1114c4c1,0x58111813cd54df70,0x3233c31186a4df58,0xf3c4cb35df4c3c82,0xf8023832283c82ad,0xab805df60060bb3d,0xf514c1a62df605df,0x420e4c311775df70,0x2220270fab41b1b,0x24201b01b2200202,0x62442533520224,0xe03b3b00118b5e06,0x6200253350021211,0xf2223c221200600,0xc75df23b23b2122c,0xc122e75df0b220b2,0x35df21b21b2e23b9,0x41b41b3b1b483dfe,0x3b3f0f53b3b23b22,0x600603b135df0533,0x224411414b62df9c,0x3df801e321b21b44,0x5bc62df9c60060fb,0x5b5bf75df9c4e5b1,0xe5b165b65bf74df,0x55b7b3df5b9c5bfb,0x4f3dffb5b5b81adf,0xc3df5b069c5b65b,0xb23b80384df0b990,0x15b99c21205f3dfa,0x5b185df9c5b11e5b,0x1e5b10e5b084df5b,0x8b3df5b9c5bae3df,0xdffb5b5b91adf55b,0xdf5b069c5b65b8f3,0x3f0f4c24c79901c3,0x5b15b99c232a05df,0x7fb70e5b285df76e,0xb3f4dffb5b75b5b7,0x75b0675b65b11e5,0x3b88994df8ab7d99,0xdf0a25df009723b2,0xc63df1e05b1e0885,0xfb5b15b105b0606,0xdf2a3df000fb5fb5,0xdf0b25df005b01a3,0xdf000903df000985,0x9df1a9dff14df184,0x5df000d63df2e0f3,0x5053adf5b15b1051,0x3df7a3df000fb5fb,0xf00e5b00d63df06a,0x4df2e5b05b00a85d,0xb5b5c4df0515dfd1,0x1e05b21adf654df5,0x5b5b50715df0005b,0x5b0ab3df5b000fb,0x600fb5bfb2e5b00,0xf2e0815df0060006,0x9dfa14df5b5ba74d,0xdf3e0a39dffbfba9,0xbfb5bfe4df000915,0x9df37e4db401fe05,0xb4df073df0a4dfe3,0x5df443e35e20505,0xdf066a15dfd62dfc,0xe343433db3600ac2,0x213ab0500eab3ab2,0xbe62dfd05df5e321,0x341e313600ab066a,0xcd84b4df3ccd3334,0x3232333212111338,0x66cdf62dfe05df3,0xb4df535e404600cd,0x41b31b3333e28555,0x5df1161e0668b004,0xdf4135df4e44df23,0x88e54dfe15df954,0x5353d3d212111202,0x2df335dff05df113,0x15df472df572df07,0xbb6b600bc2df066d,0x6672df114dbb40b4,0xb41b4440441b1b40,0xe31e21b01b008441,0x668b772df1e0441,0x1a4df3c29e41461e,0x8df00c4df8373df8,0x15df445e36e23031,0x4b172df4b315df10,0xdf066025df1872df,0xf3c95adf11600cc2,0x5df0404f44df535d,0xdf3ca5adff54df32,0xdf3c0202473df2a4,0xf113535212111909,0xdf1daf415df1115d,0x2b600ec2df066125,0x62e19d0404cb6b1,0xdf05b08b0041b1b4,0xf8b1e0885df8ba25,0x5b18b5b068b6573d,0xb00fb5fb58bfb5b1,0x881e0c25df2e05b8,0x1810008b0808b8ab,0x6600088b00ab5858,0xbf75df5b574df5b6,0xf5bb24df5bee8df5,0x3df5bf9adffb599d,0xa25df00b49dffbec,0x6600a03df5b885df,0xfb14df5b5bb74df6,0xdf0b39dffbfbb99d,0xf4df1e60f63dfb25,0x4b3df5b05bfb5b0,0xb05bbf2df5bdf4df,0xdffbd1adf04d8dff,0x5b00a25df00fbb18,0x5df80008b1b08b00,0xf0aadfab8fe8df08,0x8b08b8e0abfc3d,0x2101b01b000673df,0x60041b41b353521,0x4003322440040460,0x1b01b1e31e2004,0xb1b773df2e060060,0x40404440408b08,0xe201b01b773df044,0x61e0668b00443e33,0x402e43434242404,0x33e20606973df004,0x5df00815df00443e,0xdf124df061e066a2,0x223c515df23c87c4,0x8ab888b4e08b08b1,0x80353521212e0800,0x8b4e061e0668b00,0xf2a9df024df284df,0x3b2e0b73df00049d,0xb73df033b33b23b2,0x66c25df00915df00,0x54df635df1161e0,0x25df454df4035df4,0xc73df3a4df064dfe,0x231188f2df8ab4df,0x1215df1132325523,0xd25df1372df615df,0x41c6b6008e2df066,0x62e1e0f554df46b,0x83c27e40441b1b4,0x22238318df80c4df,0xdf1e0443e321b21b,0x4f4df61e0668b972,0x323c715df3f0f23c,0x446be404408b08b2,0x5e39e25e01e31e26,0x4b94b94b1e060060,0xc74df60063e0a4ba,0xdfaac99dfc14df99,0xe09a91f4df7e0c39,0x6006e]) (by decide +kernel)
def n26_d7_18 := decStates xRoots6 wBank 10 48 [0x72380123d6a0048f,0x1f0600247c160091,0x25c1b0048f834012,0x24d822009362c002,0x49b2180126d6b00,0x937070024d8500,0x401278170049e30c,0x7a16b613f078be76,0x4817c171209f5b05,0xbe0582e5f83e378,0x125cbf1249727c96,0x12579383f92e2f89,0x10c127e101fc081,0x64c0be348f6548be,0x7c2111cbf020472b,0x1191eb68be76ada4,0x4232fc0708c9f020,0x8464f8821193e03,0x42fc07020043bc2,0x85f8480213e2a8,0x6010af3080427c15,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_18 : LevelN true n26_T 7 n26_d7_18 := n26_g7 (decHints n26_P 1330 [0xe0a4ba4b14b91000,0x3baa3b1991164df6,0x600601fe091915e0,0x1e31e200fe46660,0xe40443e65e39e25e,0xe25e01e31e26446b,0x446be40443e05e39,0x5e39e25e01e31e26,0x4462e407e40443e0,0x5e39e25e01e31e26,0x66644407e46663e0,0x39e21e61e01e31e2,0x2e202fe41443e05e,0x418df81c4df1e33c,0x15e39e23214b4b18,0x31dc2df4b4b435df,0x1e33d993d00fe303,0x23e07e35e01e35e0,0x9e25e01e306fe202,0xe202fe41443e05e3,0x73df84a4df1e33c2,0x5e39e23214b4b18e,0x1a72df4b4b735df1,0xc5adf3c102fe3133,0xdf85a4df1e33c13c,0xc13c13e31aa18f73,0xfaa835df15e31e13,0x1e202fe40441b72d,0x33e05e39e25e01e3,0xdfb05df3d02fe303,0xe01e35e01e33d8f8,0xa4b94b94b6e05e35,0xaaab89988b6e0a4b,0x1e08b00083df1e08,0xfe303304fe09a98,0x5e01e35e01e31e80,0xb441b43e02e301e3,0xfe45e01e31e241,0x1b1e0117e05e39e2,0x2e03b333b12219c0,0x1e241b441b400022,0xe39e200fe45e01e3,0x8b01b2e08b08ce05,0x81e03b333b3b223b,0x241b441b45e08b00,0x9e200fe45e01e31e,0x4df99484df7e05e3,0xe0249dfaa4a9df22,0x1e04e4df00683df1,0x7b0a4ba4b94b94b,0x5df1e0045df07b00,0xb5312904fe09a914,0xb441b4812913b223,0x83df810f1e31e241,0x200fe484b4b10f87,0xb4b345df10f5e39e,0xc82e13c10f882df4,0x12218ce60df1b118,0xb0b10b220b3b333b,0xb441110b1b8c8c10,0xf80b1e31e241b441,0xfe410b0b10b883d,0xb0b645df15e39e20,0x21211b11b1982df0,0xb7b42245335244,0x41b11b4427b7b100,0xf0b0b3e1210b11e2,0xfbfb505b5b01be4d,0xb8c00b5b07b117b5,0xb1115b6616645df5,0x220786b83b3b110,0x487b007b02200330,0x3b128c741b1b71b4,0x4e242433b23b3b88,0x8b008b03b1c02223,0x41c1c3b33b223222,0x4df1e31e241b441b,0x474b4b78983df87a,0xdf4b4b775e39e2de,0xb7dc73b3373b7a82,0x758a83df88a4df73,0x3b3b3755de4df357,0x353b7573b73b5557,0x5353b7573b73b355,0x35535b82df777535,0x31e241b441b43553,0xb18b83df89a4df1e,0xdf15e39e2de414b4,0x72e1d82df4b4b945,0x11ee4df11fb91ffb,0xadfb91f5b5715b5b,0xdf06b6b07b117b5,0x15b6616945df5b04,0xb0911eb111791f1e,0x333eb64b8b008b6,0x3b223b1b031e02e3,0xb441b400035e01e3,0xe2de45e01e31e241,0x75b65565b3e05e39,0x10f2e5fbfb575b5b,0xe5b10fc83dfb45df,0xb555b555bfb5bfb2,0x55b55bfb5b555b55,0xb5fb5fb55b75b75b,0xe810f8001d55fb5f,0x523b23b005454041,0x92dfb45df880f353,0x45dd2df4b84b5581,0x4b556645544b5045,0x24b29665456642e5,0xdf4b4b10f4b53535,0xf83df10f664b5760,0x4b29545484b4b10f,0x1d4b1e54b5535352,0x9b2be04df16b106b,0xf8a3df91f52bb0f1,0x4df16b106b1d45d,0x3bfd1592df53122b,0x22231233b23b3b88,0x8b008b422403b6b0,0xf223b3223b223222,0x16b106b492dfd45d,0x2fd13532122d04df,0xf022231235211881,0x32224224600601e0,0x1f22fd1225322122,0x1f51f704df475df5,0x9d3df770df9f8df5,0xfe0f099aafd1f4df,0x94b004bfd00fd0e0,0xfde0fe0f9a255dfa,0x99fdfde0fe0faafd,0x11]) (by decide +kernel)
def n26_d7_19 := decStates xRoots6 wBank 10 48 [0x306c042bc8e010af,0x3e0217616010021d,0x2c043a45c010b91,0x7c80e058087c810,0x40b010f91040b01,0x748fe16030021f21,0x41e2e4451fc401fc,0x383c5e8100f15a36,0x21078bd1041e2f40,0xba5789e3daac3f8,0x53acbd090eb27c16,0x280c95a03a905e98,0x2bca8098bf2647f0,0x5f82c1315e1f84c,0x7d431fe111fc0730,0x71045fc263fc243,0x4bf0383927c9a1fc,0x79603f8722f81c1c,0x3f2400e2fc08038a,0xfe1601c5d842071,0x75b85f4316e27cd3,0x818f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_19 : LevelN true n26_T 7 n26_d7_19 := n26_g7 (decHints n26_P 1744 [0x35211804df675df1,0xfd001011c0222312,0x3222112232224664,0x4df775df11122355,0xf022231235211a0,0x32224664fd00101e,0xd1c2235532221122,0x2b2b75975df1221f,0xb52f4df2b8e9df1c,0x7552b50055000fbf,0xb0ffb5b77355df1c,0x1d1d51c5fbfb5bfb,0xbab553eab5b5b1e5,0xb22ab2b2b1eab33a,0x122abab2b2b1e32a,0xc3df1e2111995df1,0xbd093df155dfbd26,0xe1222122211e21e1,0x17e2555df2e21225,0x122211e21792df1e,0xb77111a95df11222,0x2b2bbd1e17b0f5b5,0x115b1113f4df5bbd,0x1115b15b115b7e17,0xb15b5b77b0f5b75b,0x15b1115beb1110e5,0x2b4e8bd2e85b115b,0x23b2783b2b2b8181,0x2b2b82b2b155df28,0x12281ed2df989118,0x1911191197182118,0x129292799791e191,0x22911912b99bd911,0x2bbd971b95df21e1,0x29791e19119899bd,0x2112eb91e191e129,0xac4df2b1cecc95df,0x1c4f4df2bae9df2b,0x8b8b2b8c2dbc0707,0x7771c355df71c1e7,0xf1c33e0f1c23232,0x5af8df117b17b22e,0x2322315f4dfad3df,0xb007b0e0fe0f0233,0x11655df5141b1b47,0xffd1115e0f111e0f,0xf8df18104df8274d,0xd1193df1cbd3df5b,0x231222fd316f4dff,0x7b17b117b25333fd,0xf5141b1b47b00fd0,0x5151c2e11c11755d,0xf30f1010111fd2e1,0xf4dfcd3df80fcf8d,0xf329b23330f17f7,0x7b06b80232b3228,0x5df9b2b41b1b47b0,0x9df30f9b9b2b9bc5,0xdfef3df80f2b2be1,0xdf1e31e1992df955,0x1ab393dfab8d31e3,0x5e1333133311e31e,0xdf1e17e3165df3e3,0xfbfb771e15e31e92,0x18d9b9b8d1e1791f,0x91ffb70cfe19f4df,0xd8887e1eb5e1fb77,0x783bab9b81815e88,0xb9b89b9bab3833b3,0x3381fd2dfa8a1189,0xe1a111a11a731181,0xda1113a3a37aa7a4,0x133a11a1a60dfaa8,0x1a8aa8d9b8da731e,0xa1e1a1e13a3a7a4e,0xdfbcdc52523113eb,0x29b233bc630dfaf4,0x7b033023bc322bc3,0x70f70f41b1b47b00,0xbc70f70fbcbc9b9b,0x7d1f88ec7558abbc,0x5f858493df8aa4df,0x36b0df55bf4df35a,0xab3dab3d333abfc7,0x1f70f7355353dab5,0x35533577570fec7d,0xa2df565df465df53,0x3553355354a2df3,0xdcf4df2b51f4d00b,0xd4d02baa51f9d6b4,0x2b4b004b8b008b04,0x13b80202113e4d9b,0x423b6b23b330e3b1,0xb6b3b3b8b008b400,0xbf19df3e82b2b0e3,0x2e86b6b86b83b783,0x3b3783b81813e88d,0xa8a1186b6b86b383,0x913118133810e2df,0xe07eded72c992c19,0x4e0ef4df00593df1,0x5fe092c977e09191,0x1b0bff4df0b84040,0x7b40b0b4533521b2,0xdf1e0b41b1b47b00,0x80f380f230f2b9a2,0x2b10102b984df232,0x6b90f50f005df50f,0xb2b552b3e50f9b2b,0x50f50f05ee3df9b2,0xb50f6650f7b007b0,0xa84df0e50f0b50f5,0xb9b9990b94d00b09,0x9987adf770df93e0,0x8b00b0b09fe3dfa,0x4540b5b0b000b8b0,0x23232e8181144b15,0xb47b007b01102332,0x121b11b11c1c41b1,0x3b6b02442224242,0xf12241b1b47b007b,0xcb88cb020288aa2d,0xb21125335ab82121,0x1cbcb41b1b47b007,0x5522332232388313,0xb2b41b1b47b007b2,0xec6b695df8d1d1f2,0xa2df0b65df08b1f5,0x16b141fdf8dfd0fb,0x31c405dfdd3df41f,0x95dfbc8c2bc321c2,0xc3331c21e1c8cbc7,0xb1b47b007b011028,0x1113c1813c3e1c41,0x823233c34c4c5858,0xadf3c4c895df4c3c,0x5df70fab1b113c29,0xdf2383228004df17,0x14b4b18cb3df8b65,0xa2df075dfab275df,0xf70f51b0e4c34c1e,0xe270fab41121875d,0xa4df1e341b441b41,0xe414b4b18693df8b,0x375df15e3be49e21,0xb11b211fa2df4b4b,0x31e2424332123511,0x3b6b024244e2122,0x341b11b4427b007b,0x8df110b2df123225,0x5df5ed3df55111ef,0x1ef8df5b15b1e160,0x1199adf1e1a95df5,0xb5bfbed3dffb5551,0x75df06b6b07b117,0xf115b6616375df5b,0xf4c311eb1115975d,0xc1b44eb3df8421d1,0x8b6b05b95df15e,0x7009df7eceb64b8b,0x805df0eec1f9df55,0x5df009df33ec3b7f,0xf4ca1f4c70fecc9,0xdfecc65df004c4c7,0x275df8b8b8cecd65,0xc2b2df975df5527f,0x202bd0f70f70fece,0xbb21bb905dfbb820,0x351ebbd0f2b22b12,0xb1b47b007b211253,0x3e0115b2df1ebb41,0x23b333b1b1e02121,0x1b441b41e23e0200,0x9e49e21e45e01e34,0xec13132bec3e05e3,0x322b2355fa05dfdc,0x2ba1f4c2b4c2b24c,0x23b1f3222b4c4c2b,0x41b1b47b007b2552,0x2b2b1eb1f]) (by decide +kernel)
def n26_d7_20 := decStates xRoots6 wBank 10 48 [0x223c790a89f1d87f,0x545f80e1513e0405,0xa89f5bc2a27c070,0x21513f0a0544f882,0x2022040ef15c5f08,0x88205d82c0815e0,0x407170bf30c102ec,0x415ea20fe0b01657,0x82bc8b020af17c0,0x10478600415e0e8,0x2bc070900833c24,0x10738600414e1381,0x39c27020a7060070,0x62fc2a578580c010,0x75572be171fe161f,0x3fc303f83aa297e0,0x2192fc30564af350,0x58fead0ff0d0fe18,0x4f0908023c9b1fe1,0x18a4015e03848401,0x713c4e1bc07138af,0x868484f81]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_20 : LevelN true n26_T 7 n26_d7_20 := n26_g7 (decHints n26_P 1556 [0x950f0b10109b84df,0xce3df9920200b00b,0x33935590b0b90e0b,0xb90000b7b7b227b5,0x144220b0b41b1b47,0x80b1e31b141e2444,0xb2df9c10b0b10b2b,0x5b619c65b15b5b17,0x2b0b19c9c17fbfb7,0xb15b15b11e5b0b2b,0x5bfb5b5b15b15b15,0xb5b19c5b9c9c5bfb,0x7fb0b19cfb10b5b2,0x80b800882c9c0bfb,0xb4840421210e0b,0x182b2b82b33b33b0,0xb411e2df0b80b9c,0x189c0b441140b104,0x340b0b40b4441e28,0xb2b0b9c10e2b443e,0xe10b19c6619e2df0,0x6140b6644b0b2121,0x9c0b045e0b30b3a6,0x411e40b3e2110b9c,0x2b0b66443e0b3e31,0x40b4212180b0b50f,0xb1110b10b30b3a4b,0xb21c0f223c12c0b0,0x80b3bab83b11b121,0x9c110b0b10b793df,0x123c1c0f21c0f212,0xdf3b212123c1c0f2,0xb3b1f3df3b3be7a,0xb10b0b10b3bd75df,0x9c110b0b10b3b3d0,0x5b1d5f19b2df0b0b,0xf15b5fb5b15b1fb5,0x9990b994d999c84d,0xf770df93e0bde3df,0xb099f3dfa99f7ad,0x75df0b98b008b00b,0x99ec0b5b0b000b0b,0x91e0b4c9990b9979,0xb0b09339328adfec,0xb03398b008b00,0x3d8c3dec0e0b50f3,0x8c90f0bb05df3dbb,0x65dfec8c1e0b4c4c,0x8b00b0b08c338c3d,0xb3000b0338c8b00,0x3df48406b155df0b,0xdfa724df9144b17c,0x9d44df99a94df749,0xa1e9255dfa9970df,0x4b004b900906b909,0x1b21b21b471e495b,0x47b007b06b8031b3,0xab2df741b1b71b44,0xf05056bdb849df9b,0xb1db6b2b2bdbd05d,0xdbfb0fb0fbfb5b15,0x5b1efbdbdb5d5d0e,0xb6bbc2d6b12b5b66,0x10111711e05dfbc6,0xb12d1fb05b0fbfb0,0xbb6b5b665b1e1ebe,0x101e1f05dfbb05b0,0xb1ebbb1fb5fb5770,0xb12b5b665b1e1ebe,0x5df05b0cbcb6b6bc,0xb51e70102e171111,0xb5e1ebeb1cb1fb5f,0xdf5b5b584df5b665,0x49dffbfb5a9df324,0x5bd45df060066e03,0x5b5e01e5b5e05bfb,0x6b2e06bce05bfbfb,0xfb9b06b5b6b5b2b0,0xb0da3df6b2e0fb6b,0xf1c6b6b1c6006b06,0x5df154df6b6bbb4d,0x105b02e50103e121,0x5b665b5e1ebeb11c,0x1e11e71112badf11,0x15df1cb6b6bcc4df,0xeb3e11e7de176e14,0xc4df00924df2b7e1,0x2b9b0515df0e6bd,0xb6b9b6b006b16b10,0x6b006b0fa3df6b09,0x1e51e10006b16b11,0x54df6b6bcb4df1e1,0x11e506fe1615df12,0xf6b79b72b7e1eb3e,0x715df879df6b854d,0x1711e077355df770,0xb06b0006b575006b,0xabdbabab51151006,0xb12babdbab8b58b5,0xfb8bfb8bfbfb2b1a,0x6fb0abdbfbfbdbdb,0xb0404abdbababfb6,0xb303021212babdba,0xab07b7b0edbabd,0x8841b1bdb1b4ab7b,0x6b35352121880101,0x7b00807b7b86b6b8,0xb50f8bbb6b41b1b4,0x8b18b1e1d15dfbb8,0x111eb1bb11757577,0x1bbb2df16611104d,0x24242122424414b1,0x21bb111b11b35352,0x88420e1b147b007b,0x3521217f15df2020,0xcb2df76b773b3b35,0xb1b47b006b07b7b7,0x90f8bcb6bcb12b41,0x18b111711125df8b,0x9d3e1cb11175758b,0x12414b11b2e16610,0x3535424221124242,0xb007b22cb111b11b,0x46bcb12b41b1b47,0x352121711425df04,0xd07b7b1e1cb2e135,0x41b1b11b46b7b009,0x212b0eab02021eab,0xab6b6bab3d353521,0x1b1b47b00ab07b7b,0x26bca4df79b72b4,0x7455df777525df02,0x7773b3b353521217,0x7b006b07b7b1e76b,0xb1e841b1b71b446b,0x8b8b08b8b08ab8a,0xab82b80608b68b0,0x2b82b81e8b08b8b,0xbab9bab1e8b08b8b,0xe8b08b08b008b009,0x1e80008b0808b000,0xb62e088b00ab88ab,0x8ab58585890f888b,0x50f850f0b5bcf3df,0x6685df50f8ff2df8,0x925df1e06b008668,0xb6b6b9b2b6b6b2b0,0x6b7b006b06b0009,0xb2b684df2e0785df,0xf9b9b6a9df424df2,0xf1e0825df8e0449d,0x5df1e02b9b2be45d,0xdf5e02bef2df2b86,0xb2e09be18df9b88a,0x5df784df6e07b007,0xa9df524dfff8df18,0x549dffd3df1aadf7,0xf1e60893df985df0,0xdfbe3df285dff45d,0xf09b3dfa85df0b09,0xdfcf2dfb85df965d,0xf09d8dfaaadf0a19,0xdfc18dfbaadf98ad,0xa03df0885df0af3,0x3e01e31e24440440,0x1e01b04]) (by decide +kernel)
def n26_d7_21 := decStates xRoots6 wBank 10 33 [0x701c2427c150909f,0x4c2f80e3313e120b,0x4280727c1b0548f1,0x67300e4fa140397e,0x7c272f0af398072f,0x2e0df0e8fe13c385,0x61f1fe1e1fcd11fd,0x39463fc403fade3f,0x370841d2dc07074b,0x1563f80e5b80e2a9,0x2ec070a0bb02028,0x445d842141762085,0x38b92b0222ec500,0x62497c110865c816,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_21 : LevelN true n26_T 7 n26_d7_21 := n26_g7 (decHints n26_P 1064 [0x443e33e22e046b0,0xe08b08b400400444,0x3b33b23b23b2e084,0x2e08b08b1b1e0803,0x1b441b41e01e31e2,0x1e31e21e45e21e04,0x1e43e01e41e31e4,0x80ab88ab1e84e080,0x8b08b1b1e0993df,0xdf1e08ab8ab1e82e,0xf82e01b001b00993,0xc85df81e0ab8385d,0xcaadfab5e0b19df8,0x84df00fe0bf3dfab,0xf338a9df624df228,0x600a93df1e0649d,0x220232055df2e060,0x2af2df2a65df220,0xf3a8adf330330202,0xf6e044430303a18d,0x1e86b861e066885d,0xb86b353523b23b00,0xb55841b5054406b6,0x541b5452e2df4b84,0xe0b80b845544b,0xb86b33b33b23b23b,0xf841b0b084406b6,0x3e2df0b80b685df5,0xb0b40b50f41b0b48,0xf6b6bdb4df6b1c40,0xb18b1e1d25df354d,0xe11c1118b58b5558,0x4b11b2e16610e0f3,0x42123b9f2df83b41,0x11b11b2242422242,0x1b1b47b007b221c1,0xe11e01e71112c114,0xe072e11e0f25df01,0x7b007b2e01e102f,0x1bcb90f8a24df26e,0x1b21b2390f41b90f,0x4b90f4b90f441e32,0xb07b7b90f44db2df,0x833e841b1b47b006,0xb86b832328282323,0x487b00807b7b86b6,0x1b40b2e41b1b81b4,0xe0b1b0b1b1e321b2,0x1b0b1b4447b007b0,0x1b0b4bb1b0b1b41b,0xb440b0b443e321b2,0x7b000b07b7b50f40,0x8bb40b41b0b1b444,0x80b353521b21b0b8,0x7b000b07b7b80b0b,0x737241b1b0b1b448,0x27486b82d4df7d6b,0x1b21b21b22555df3,0x2df4b7d4b74431b3,0x6b07b7b74744eb,0xbb04741b71b4447b,0x1ab8818188bbbb80,0xdf4d8886b6b017b0,0x1335dfbb800884e2,0x7b7b17b4d7b17711,0xb04083e0ebbb17b1,0x840481e08b08b047,0x3112b808886b8008,0xb40481e08b484483,0xbfb7111dbadf1108,0x100f9b9b00f1e17f,0x7fb7de176e1835df,0xf8887e1eb3e1fb,0xb33b33b8181ab4e8,0xe2dfa8a1189b9b89,0x1a11183118133815,0xfa13a3a1e1a11a11,0x33a11a1b70dfaa00,0xf9b00f1ebadf31e1,0x3a3a1e1a11a8aa00,0xf553113eba1e1a11,0xd3fa35df339bda4d,0xf70f9b7065df9b7,0xb295df59b553e9b7,0xabab35339b9b5559,0xf37630df39b3e9df,0x9b5e31e70f33165d,0x39b9b333c2dfa9ba,0xf4c4c7b94df71113,0x8b93df8ea4df77a1,0xf11b35df4c167f81,0x595df7495df74ce2,0xf8695df77a1f4c4c,0x5df4c109f818db3d,0x7a1f4c74c3bf1189,0xdf4c174c14c5c3df,0xa95df1a1f4c11995,0x17c2df6c2dfb95df,0x5574c871e14c114c,0xf858c93df8fa4df5,0xc74f55c35df4c56b,0x74c4c595dfa1f774,0x7570f770f7a1f70f,0xa1f4ca1f4c554c57,0x55a1f4c5a1f4c54c,0xe95dfd95df54ca1f,0xc554c59c2df8c2df,0x8017b010800b1e54,0xb80b0b80b81810b,0xb8]) (by decide +kernel)
def n26_d7 : List (List Nat) := ((((n26_d7_0 ++ n26_d7_1) ++ (n26_d7_2 ++ (n26_d7_3 ++ n26_d7_4))) ++ ((n26_d7_5 ++ (n26_d7_6 ++ n26_d7_7)) ++ (n26_d7_8 ++ (n26_d7_9 ++ n26_d7_10)))) ++ (((n26_d7_11 ++ n26_d7_12) ++ (n26_d7_13 ++ (n26_d7_14 ++ n26_d7_15))) ++ ((n26_d7_16 ++ (n26_d7_17 ++ n26_d7_18)) ++ (n26_d7_19 ++ (n26_d7_20 ++ n26_d7_21)))))
theorem n26_l7 : LevelN true n26_T 7 n26_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n26_l7_0 n26_l7_1) (LevelN_append n26_l7_2 (LevelN_append n26_l7_3 n26_l7_4))) (LevelN_append (LevelN_append n26_l7_5 (LevelN_append n26_l7_6 n26_l7_7)) (LevelN_append n26_l7_8 (LevelN_append n26_l7_9 n26_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n26_l7_11 n26_l7_12) (LevelN_append n26_l7_13 (LevelN_append n26_l7_14 n26_l7_15))) (LevelN_append (LevelN_append n26_l7_16 (LevelN_append n26_l7_17 n26_l7_18)) (LevelN_append n26_l7_19 (LevelN_append n26_l7_20 n26_l7_21)))))
def n26_x7 := toC16 n26_d7
set_option maxHeartbeats 0 in
theorem n26_len7 : 1041 = n26_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1041) (nx := n26_x7) hs n26_cfg n26_l7 n26_len7 rfl
def n26_d8_0 := decStates xRoots6 wBank 10 48 [0x70080a27c000288f,0x3e060144f8400513,0x27c060289f04c0a2,0x44f8080513e02814,0x289f02c0a27c1002,0x5e93e0c0144f80e0,0x312fc018849f01c,0x30625f8261897e06,0x10c49f014312fc0,0x201897e020625f8,0x70057027c0b0c4bf,0x4e010005b8040015,0x2fc20000af008002,0x5f8180015e06000,0xaf04c002bc1300,0x15e030005f86c0,0x4002fc34000af018,0x48005380a0015e02,0x10008f048002bc0,0x20015e008004f8,0x7010002fc17000af,0x5a0c800578080015,0x52000af064002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_0 : LevelN true n26_T 8 n26_d8_0 := n26_g8 (decHints n26_P 3606 [0xf666de0de604f3e6,0x4df12f194df52f62,0x394df22f694df49,0xf42fb2fc1f024f1e,0xe01b0001b6e0294d,0xf1a3f07fe0132df1,0xd2fc0f894dfc0f53,0xf31f0a4df5994df1,0x32f05f94df31f33,0xfb3fc3f668b4e060,0xa4dfd94dfa4fa94d,0x32f000c94dff1f1,0xb94df43f34f72f4e,0xb0001b0024f05fe0,0x7f11102fe03c1e01,0x71110002b4df1110,0x668b4e0600105111,0xe15e01e7111c2f11,0xcc1b305fe0100072,0x5cc75333cc31b5cc,0xc5cc5cc53cc35cc7,0x7c0f3c0fab134e5c,0x339fab0331f31f31,0x765030cc630db31f,0xd7f531f3557d4fab,0x5cccc5dbf1fabdb5,0xb7e3f7531f3363f5,0xcc5353535355775d,0x131b1111b3522f0e,0xf1137e13134e1333,0x7131111b4df11365,0x30163011349f103,0x1f3375111f3f1161,0x11133e1843f82d53,0x313137531f355e15,0x11ff2df1e142f1e1,0x11173e19c04fe13c,0x10161011144f1015,0xb1e717a4df2e1610,0x4f2e173e1bba4f8b,0xb1112f5e11e74e1e,0x4fe13c1e11b1111,0x51e10b0df74e1e1f,0x10111d6f101ea4df,0xe72e154f16101016,0x5e176e1cbc3f8cb1,0xb13c11162f5e11e7,0xf1f4f07fe11b1111,0x3f1e518a4df3e103,0x10156e1872f81c56,0x1610101610111dbf,0x4e16b4df3e194f51,0x21c1f5e155526f55,0xfc0f0e9c129c2122,0xb19c9c19c9c1844d,0x1c0f2154f2e10b10,0x10bb3f80b7ab872e,0xf21c0fe1f210b0b,0x2c2f1c0f212f3f1c,0xf28b4df5c0f72121,0xb52f2f31fc0fabc0,0x610282fc0fc0f200,0x10b74bf0b6200b02,0x152f0b0b9c110b0b,0x1753731712721222,0x2e17171771b2721b,0x775331f35712c0f2,0x37f7d77c0f2c0f27,0x394f51117717d34f,0x1321212121552521,0x7c0f207353135351,0xf777162070261027,0x4df00fe0c6f001b2,0x8ab1e81e0374df27,0x37f86e032f1e08ab,0xf818c0f8181e0ab8,0xab5831f85ab5e0c0,0x668b4e032f3e031f,0x1bae0202022264e0,0xf12c0f213e01b202,0xf1e07e3fab4df7e4,0xc0fc0f2c0f2e6fc0,0xf2126b4df11e0a8f,0x2021e020211e0c0,0x31fc0f52c0f2572e,0x22e02668b4e013e0,0xf074dfbe0c6f2e06,0x8ab8ab1e81e0174d,0xab82b86e0f6f1e0,0x5c4df81817f8181e,0xab586c4df85ab5e0,0x668b4e0f6f3e064f,0x44244424445e64e0,0x4604440444344434,0x44407e46664e3df6,0x1e01e31e26664666,0x5e61e31e65e21e6,0xb37b0507ba7b3306,0xd5a333a57adca557,0x553553aadba81fad,0xa7b0a81f0aa1991,0xfa54b664b7b7ba00,0xcad3fcca5cca5555,0x1331010dc1a330ac,0xba533511125c2a11,0xf185f121121a2da9,0x1670df091112d4d,0xa71e2f16617b007b,0xca1117a51e1a11a1,0x3b773b1221119c19,0xb1211218bb4d4dbb,0x7b014d051a1110,0x115d4df11666117b,0x5f11814d4d19c4df,0x7b0104d1e14d1717,0x9d1117b17b2207b1,0xdcb3b773b11125c2,0x1e191211218cb9d9,0x19d0fc4df511a5fa,0x16617b7b100017b0,0x11819d9d1110c0df,0xb61b6669d17113bf,0x3c02020002e61,0xb1e6065e0f0f0303,0x661e0a4ba4b94b94,0xd4df75f993bf6660,0x606661e0ec4dfaa0,0xe01e61e09a984f66,0xdf1fd01011605e61,0x53351221e1010914,0x12112181cfde0ffd,0x3f5ac4df11c8fe8f,0xe0f051e184f1181d,0x6617b7b100017b01,0xf111e0f1195f511,0xb1e122111fd1115e,0xdf21123e0b70bec0,0xb919c0b1e1910c0,0xd4df591e0be2f999,0x7b00b0b0574fa997,0xb660b6f8f0b97b00,0x39571922291110e0,0x9922022909075933,0xa792112997d92b97,0x95f5179179179977,0x7b007b0790115551,0x993df042974b664b,0xf000a93df0004200,0xf03030006666a7d,0x2a2a2e21e6265e0f,0xa3b1221666066020,0x2021211e61e03ba,0x605e61e066626662,0x8fe0d62df5e1df00,0xb2b2c6b2c2beb6b0,0xd9b5d6b5d9b1d6be,0x69f006061e092f01,0x9bde4df8d0df2b2b,0x1e092f2e09e4df9b,0x2b9b2b5cf1e0a7f,0x5df6e029f056f00,0x6e1dfde03e4df07,0xbf19f07fe0932df0,0xdfed4dfe5fcd4dfa,0x7b8b09f4df6bfff4,0xf8bf1e07b7b8b2e0,0xfee4df9bf4e4dfe7,0x8b0ae4dfc5f105d,0xcff5f1e066f08b2e,0xb2e08b06e4df59f8,0xdf9e08b2e08b2e08,0x76f07e1df9cf1d0,0xf0905dfde0df006f,0xf096fef4df036f3c,0xf77f4e0cf4dfbf4d,0xffd4dfd9fdd4df86,0x87faf4df09f005d,0xf5e4dfe9fc7f0af0,0xf97f205dffe4df58,0xf24f00c4f5afbe4d,0x7e4dfb4f28ff7f73,0xdf4df8e4df0083f,0xfe0a72dfeb007bf0,0xbeb1281dfebeb105,0x15d7eb1000275dfe,0x6061e0eb01d7eb,0x9b7eb1ebcf0dfeb1,0xe09af0029f1e079b,0xeb0007cf717eb11,0xa02b2dfaa3302fe,0xdcaa2a2dfaaba33a,0xa333a5ec7aaca2df,0x991553553aa55dd5,0xa7b7ba0adb0aa1,0xa54b664b7b7ba00a,0xcaaccc5fdb5401df,0xccaaccaa01dfccac,0x2ea5ccacc5cc1ea,0xa901dfa5da0a1afa,0x11dfd01dfa701df,0xdfaa5daac01dfeda,0xba0e1d1ea0eccf01,0xd5daeb5d2ca2c5de,0xdb5da7a1df5d0a5,0xfedba5dfa6a6a5da,0x5da1d1ded5bfe01d,0x9b57fdb1d501df1d,0xccc801dfadb97f9b,0x5daab01df1da22fc,0xaccccadb9b9bdb1d,0x330acccc3ea1dadb,0x2dfa8a331010dc1a,0x333a511125c2a19b,0x81df121121a1175a,0x12d09111b65df13,0x7b7b10010017b7b1,0x9f2da71e11df1661,0x17a1e151e1a1aa15,0x221dfa04e1a3e1aa,0xeb1bbfa99faeb10a,0xfaa5daaeb1ad11df,0xebeb1a11a111b11d,0x1c65dfebeb1481df,0x1dfeb012cebaebeb,0x16161eb102deb18a,0xeb1ebecfeb1aa5df,0x711df2d75daa38f7,0xf1116fa2db4f9b9b,0xb11deb7ebaeb1a42,0x5df75da71e12d1e,0x11a5da11c11dfaab,0xdf55d4b4e606fe0a,0xb4b665df55d4b881,0xe0666eb52c4b2c5e,0xf5a5da5799761d65,0x21df607bf1e0521d,0x55da9721df51e66,0x106e61d61e01e61e,0xb111010103df1bb0,0x25c2bb15e2dfbb8b,0x173b77ec7bb3b111,0x1a1110b121121bb1,0xb10011ea1dfbb105,0x117b7b10010017b7,0x15df11795df11666,0x78f14d4d19bfbb15,0x1bb1e1775e1bb171,0xbbeb10bbb9feb04e,0xfeb1e21dfbb231df,0xbbafed7eb1bb631d,0xbb11bb111331df7b,0xd7eb1ebeb12cebeb,0x1dfebeb011d7eb15,0xebbbeb1fa1df9a,0x5dfeb16166eb1eb1,0x15df1eeb1695df89,0xd21dfbb7eded7eb6,0x46fbb58f8d0df88f,0xf71ebf12f11f21df,0xb11cfeb17eb1731d,0xd7635df111eb1bbe,0xe0bb11bb7117bb7e,0xc4b2c9eb4b7e608f,0xa5d4b5da1d4beb92,0xb1df0541df0001d,0x99a6f04f625f63e0,0xd35dfaa355dfebf,0x1df2e625f6073f1e,0xe61e01e61e09a944,0x1010853df1cb0105,0x2cb1f33dfcb8cb11,0xb77ec7cb3b11125c,0x1e19121121cb1173,0xb0f45df5112b1dfa,0xb10010017b7b101c,0xb111351df16617b7,0x1c41df19d9d18bfc,0x4e1cb1e1772e171,0xfcbeb10cb951dfeb,0x51dfeb1fcfcbe41d,0xf7cb2cfed7eb1cb2,0xbebcb11cb111f41d,0x5deb7eb1ebeb12ce,0x5df1deb7eb13b1df,0xcbeb1aa1dfeb0105,0xeb755df16161eb10,0xded7eb10eeb451df,0x9f051df941dfcb7e,0xb41dfd41dfcbc7f6,0xdf717eb1a6f62f11,0x7ed71e1cb1eb1725,0x7b00cb11cb7117cb,0xfde0a2f06fe07b00,0x21df715df79f941d,0xdf57f075dfa55dfd,0xfacf1e0d51df0e35,0xe0825df711df061d,0xe0093df000093df7,0xc761dfeb741df07f,0xfebc31df2c215df2,0xb8f5d875df1d855d,0x7b7b001dd45df5d,0x60007b0a2f006f00,0x15df861dffcf0060,0x975dfb55dfe21df8,0x6f3e0f35df701df,0xf2e06cf0461df000,0x925dfbbf961df18,0xf0b93dfa61df03fe,0x1dfb61df0361dfb7,0x71df06cf461df0b7,0xdf0f9f08f0b85df2,0xdf085df0a71df385,0xdf371dfc9f3e6185,0x5df955df931df315,0x771df0a45dfb5f48,0xdffafb41df00d0df,0x5dfc55dff21df915,0x1df0045df801df58,0x61df0c4fa7fcafd5,0xf0a25df16f571dfc,0xdfa85df009af971d,0x4000c93df0400c05,0x1e0ce3dfe93df1e0,0xdf21e0f83dfe83df,0xe00b3df3c00207f7,0xdff0f00306e3df31,0x94b94b1e601e61c7,0x60606661e0a4ba4b,0xd55df78f99c41df6,0x66066f1e0145dfaa,0x61e09a94cf660606,0x606661e06606066,0xfd93df1e066604e6,0x2e601e606fe03f3d,0x92c4b2c9eb4b6660,0x1da5d4b5da1d4beb,0xf99d41df625f65e0,0xe0245dfaae55df46,0xe61df25f5e605af1,0x5df2e60bf61e09a9,0xdf2e6285df61e073,0x93df4e02e606621,0x41df06fe0093df00,0x231dfa15dff71dfe,0xf901df095dff55df,0x1df00076f3e0345d,0x851df2e0b71df0b6,0x2c325df2c081dfeb,0xdf1d965dfebb21df,0x35df5d211df5d195,0x76f0007b7b001dc,0x1df0c71df07b0a2f,0xfe71df00660060d7,0x2fe0b25df99f181d,0x1fd010193df88fd0,0x5c2fd1e1010a14df,0x115553fc3fd51112,0x1dfb91df121121fd,0xca01df5b15df1182,0x1e14cf1fdfd1f5f1,0x10017b7b1011c05,0x81df5116617b7b10,0xe155151c4e11c11c,0xffde71dffd3e1fd3,0xb10fdf81dfeb0118,0xd5eb1fdb95dfeb1e,0xfd1111d5fda81df1,0xebc91dfebeb1fd11,0x5df0eeb1eb1921df,0x1c5b01df0e1d51c1,0x1cf7f5cf981dfacf,0xfc1f11c61dfe61df,0x12ceb5ebeb1441d,0xeb101ceb1da1dfeb,0xf1deb7a21df16161,0x5dfeb1eb5eb1d81d,0x5df111eb11ceb1c9,0x51c1d5b81df1d583,0x1c111c721df5111d,0x724dfeb1e0eb3e0,0x25df9e91df9eb1de,0xdf9391df9eb1eb15,0xf1e07eded7eb1025,0x5d9eb14e008f003c,0x7b2e07b01d9eb1,0x1691df9eb1006060,0x4df10fe0c25df9eb,0x25df291dfebae072,0x1df491df065dfeb4,0xf0036f1e0445dfc0,0xdfeb591dfeb1e0f9,0xebeb14e61afe0235,0x1eb1225dfeb2a1df,0xf1e07aa7eb19eaf9,0x5daeb14e60bf6083,0xb1df0eb0001daeb1,0xdf919eb16eb63e01,0xe61e0eb3e61e0d25,5]) (by decide +kernel)
def n26_d8_1 := decStates xRoots6 wBank 10 48 [0x7040002fc14000af,0x5e058005f8200015,0x2bc07000af02c002,0x200156000de0c000,0x3c2d1bc070b4af04,0x7517e010525f9d83,0x5711fc075c4bf01c,0x78042897e010b65f,0x22fc511fc011449,0x45f8180117e100,0x6008bf0d8022fc13,0x680117e1a8045b80,0x40227c05008bf0,0x6020045f8020117e,0x7c52008bf174022f,0x5f8200117e130045,0xaf020022bc0b008,0x117e370045f87e01,0x21fc18008bf01c0,0xe0116e0b004578,0x2f46f1fc21008b7,0x681017e5984]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_1 : LevelN true n26_T 8 n26_d8_1 := n26_g8 (decHints n26_P 3373 [0xe0eb00724dfeb8e0,0xeb2c92c9251dfeba,0x92c9651df2c631df,0x91df20fa31df2c2c,0xe0df1e020fd01df8,0x5dfeb4e0271df00d,0x2c9d11dfeb2c9b9,0x2c95d2c2c91d2cde,0xe06060007b2e07b0,0x220b1393df0b80bb,0x20220b00b00c10b2,0xfec0b0bf34df90b2,0xb0b11dc70b0bb44d,0xb11191351df21120,0x90b99c0b0b9ce7f0,0xb0b90b0be11df99,0xfa991a5df590b0b9,0xf0df0b90b000b5cb,0x9000b000b7b7b90e,0x60b60a1df0b97b7b,0x9c10b9c0b0b9c0b6,0xbf71df2e0b10b0b,0x1df90b2c90b861df,0x91df900b2c900b39,0xf0b4a1df9a5df0bd,0xe0b9c9c0b5a5df20,0xeeb2c9eb451dfeb1,0xfe01df3a1df20f2,0x90be9f2b2b79f0b2,0x2c2c9952f0b0bfaf,0x2c90b9ecfeb2c9eb,0xb0beaf90bcf0dfeb,0x2c92a5df1d0e2c90,0x2c0b2c9421df5d0e,0xbff0df2bf0e2c900,0xbf91df1a1df2c900,0xb2b0b2c9662c0b60,0xdf91e0b90b0b90b2,0x1922291493df94f3,0x229090759333957,0xa792112991179922,0x7979978cf7d79977,0x111e95551c81df51,0x97b7b90790a99a,0x174b664b7b7b9009,0x1df9181df2e91797,0xda9691df992c9996,0x9092c9097a5dfa95,0x92c971e97775a1df,0x45df7a5da7731df7,0xcf72c92c9c51df78,0xd28f2b2b061df7d0,0xeb79b2f77571df97,0x2c92c9ebad81df1d,0x7a7ebeba2e97972c,0x1df72c9079aa9a,0x92c969696a1df909,0x4dfb64df03fe0977,0x8f2b2b051df1e0c6,0x545df9b9b165df8,0xdf1e0caf3e092f1e,0xeb2b1e02b9b2b981,0xb5e02c2beb6b2c6b,0x5d9b1d6b5d6b1d9,0xf0ccf2e0a2f92f3e,0xc05fe0660060ba1d,0xb92c9eb1e0c74df2,0xe020f9b9b20f1cfe,0x92c9261df2c056f1,0x1e0971df0a9f2c2c,0x1e02c9eb9c95dfeb,0xc2c92c91d2cae0eb,0xe06066e0eb3e05d2,0x2c2ceb1e60e7b00f,0xa2f1e01d5d5d1deb,0x2ceb2ceb1e604f60,0xf9e05e61e01e61e0,0xf4a1df2cf4e0838d,0x5d5d865dfbaf125d,0x1df0096f1e0c45df,0xdf5d5de81df1e0a7,0x81e07b8b16fe0135,0xab1df1e08ab8ab1e,0xb82b81e02c1df3e0,0x9c1df84c1df81e0a,0xb5e0fc5df89b1df8,0x5df8ad5df85d5dfa,0xfab1df3e048fabac,0x5f08c1df2e0bb1d,0xf1e07b0007b03fe0,0xb1dfdc5df5c1df68,0xcb1df6d5df1d5dff,0xf00bb1df1e00d5df,0xf6c1df3c1df1e02a,0x207fe0ec5dfdb1d,0xb20027b0007b4e02,0xc1dfdc1dfdceb22e,0x2000cc1df21e0dcb,0x21e02e20202eb2eb,0xdf6b56b6b2002200,0x2b6b2b6b336df236,0xb8b852df6b6b9b6b,0xdf006b8b8b6b0006,0xb3d6b2b3ddbdb866,0x6b6b93f9b6b336b6,0x1dfdb6badcfa6bdb,0xbec1df9b3dbdb32d,0xf0d1dfdbfc1df6bd,0x9f6bf0e6b2b2b33,0x8ab8ab888f84df88,0x88b288384df6b,0x788df8000888b8b8,0x1880ebb8bb8688df,0xb3b83b9d1df88818,0xf4d881186b6b86ba,0x181ad1df3b819b1d,0x8ab8ab2e80003b1,0xb08b2e01b00584df,0x8000800074df088,0x8033b33b23b23b,0x441e04482e08b08b,0x4443444244424440,0x7b1e400447b40443,0x1e31e2174df4447b,0xe31e49e2401e45e0,0xb26b6b5e43e01e45,0xb2b6b136df036df6,0x9b6b6b362df9b6b6,0x8bb52df6b6b856df,0xf006b8b8b6b0006b,0xb1bf2b6bcbcb566d,0x1883b3d3d3b116b6,0xb116b9ddd1df9d6b,0xcb88cb30f2b3b113,0xe6b2b9ba3fcd1df,0xb6b0001b0077f19f,0x6b9b6b9b6b2b6b2,0x6b8b08b2e0f52df,0x6b3b333b3b223b00,0x446b1e08b08b3e0,0x87f2e00e1df006b,0x424442444002e41e,0x644d3df443444344,0x44661e4dd3df044,0x1e44e1df04440be4,0xe1df3e1df01e31e2,0xf05e39e28b008b00,0x404400d0df002e1d,0x4344434442444244,0x7b7b1e400447b404,0x1e45e01e31e2444,0x3e01e45e31e49e24,0xb116b444044401e4,0x100116b226b5c6b6,0x3d3d3b116b25c26b,0xb20028b08b3e083b,0xb6b562dfa32df6b6,0xb6b00136df036df6,0x8b08b3e06b9b6b9,0x8e1df008030f2b1e,0x6b29f5e06b02b9b0,0xbdb330556b0ab033,0x59b3339b579bdc7d,0xaba2dfa9b5ababdd,0x9b80f9b3553cc59b,0x6bab09b9b30f2b2b,0xb008b00ab6b852df,0xdf9b9be56df009b8,0x1dfdbababdb9bae1,0x5f1e9bce1dff1fbe,0x6bdccd9b336b97fc,0x29b12d2d339bdccd,0x332b3752b119b25c,0x19badb2dfa9b1885,0xdf9bb32df9b21121,0xb6b02b2b80f9be26,0x56df009b8b008b06,0x9bee1df30f1f1dfd,0x9b43ffe1df2d882d,0xb0f1df2b2b9b2b2b,0x59b446bb4f59f1e9,0x5122100449b556b5,0x1e0609b559b3339b,0x32df9b41b1b4668b,0xf2b2b9bd26df9be,0x9b07af9b09b7e03,0xe09b9b23f05f1df0,0x3df30f402df7bf4,0xfd5df21130fbbbb5,0xf1883b3d3d3b15c2,0x1df4d5f2df4dff1d,0xf30f2b2b211211ef,0xb6b080f9b9b80f30,0x30f30f8b008b06,0xfd46dfe46df30f0,0xbb88bb2bbf5df2b3,0xafcf1dfaf1df4d4d,0xf102df9f1dfa4f8,0x6df30f30f202df3,0x8d0df002dfdf1df5,0x3df0012df058f9bf,0xe5df802df800043,0xabfc1df916dfab8,0x802fe098f3e08b2e,0x702df2e08ab8ab1e,0x7fe0ab8902df81e0,0xb1e0608533512210,0x2b30f0041b1b4668,0x80f9b9b80f30f2b,0xe02df132df03af5e,0xa06dff16df9f1df,0x16b73f4e03af1e08,0xcbcb010226b05c01,0xb1130f25c2a12df1,0xd812df1883b3d3d3,0x211712df9df43df9,0x80f30f30f2b2b211,0xf30f9b462df9b30f,0x2df6b30f0616df80,0xf8b008b0030f6bb5,0x2bb12df226df0030,0xf9d9dcb88cb30f2b,0xfc3f412df4af312d,0x12dfff5df30fe02d,0xfc7f8bf69f912df6,0x1b01b322df40e1d,0x722df3ccd1df0004,0xdf3c522df21e5df2,0xd1df3836dff0fde5,0xff22dff0f636df30,0x232df068bc6f632d,0x6c22df8b00ed3df0,0xdf822df212df0006,0x6df326df302dfaf5,0x2df0416df9e1df93,0x2df00e1df432dfe2,0x2df8b0332df08ba0,0x22df412df312dfd0,0xdf8afaf1dfcf5df9,0x1dfa36df526df426,0xdf00c06dfb06dfbe,0xb0702df0632dff22,0xdf422df8b8b008b8,0xdf0006dffe1dfa22,0x8b008b08e1df032,0xb008b09f5df146df,0x7f0832df0b22df08,0x1b1b04400c4f66fa,0x351221004401b1b0,0xdf668b1e060aaf53,0xf1b1b01b1b0440e1,0xf2b2b30f0044d22d,0x2df080f9b9b80f30,0x8b08b6e0f52df053,0x26dfcf1df4af03af,0x3af6e0aaf0d06df6,0x736df606df006af,0xc5e05af1e05f1df0,0xf80f542df116b1c1,0xf8d1df80f6bb14d,0x2b15c29b2119b118,0x42df1885fc32b355,0x1042dffde04dffd1,0x1dfe42df80f21121,0x80fdf5df30f80f7f,0x422df1c881cce1df,0xb80f02b2b9b9b72f,0x8b0080f6b262df6,0xb2b8f1df0080f8b0,0xf9b9b2b9b342df9,0x23f80f2b2b706df3,0xf5f5cf242dff32df,0x116b22b2bbbbbf7f,0xd3d3b2e5df2b6b2b,0xd324df4d2b1883b3,0xf02b03b113b112b4,0x2dfbb88bb2b30f30,0x9b2b80f6b6bd2f52,0xf8b008b06b6b02b,0x30f6b6b9b2b2b003,0x446b00d9fe5f1e2b,0xf6b824df30fb42df,0x2df14430f6e5df30,0x853351130f22284,0xf41b1b4668b1e06,0xdf30fef5df152df3,0x6af008030f942,0x2b5e080f9b9b80f,0x1e02b000106df30f,0x6b1bf2b6b0b0b83f,0x2b924dfcd10e2b22,0x4df0b2b50f2b2bcd,0xb2a24df50f2b0bb2,0xf02b02ba12df20b0,0x2df0b802df2b0b30,0xb6b9b2b6b6b53f72,0x6df80f2b2b842df6,0x2b2f1df9b2b2b55,0xa42df8b008b06b6b,0xb0b86fabf1e2b00,0xf2b2b1222b20c12b,0xb2b18872bec7b34d,0x1129c12b0ba44df0,0xb2b30f0e2bb12df2,0xe2bb3f922df0b880,0xb942df2b2b1f1df0,0xb2b2b756df80f2b2,0x8b06b6b02b3f1df9,0xf42df052df2b8b00,0xde9fe7f1e2b002b0,0x2b5712b2222b17d7,0x222b73b6b752b333,0x2b12b2b73b2b226b,0xb2112712b9e44df9,0x2df216df9b102df2,0xf2b7d602df2b2be1,0x2b34fa22df7d902d,0x2b9b1e2b342df9b,0x252df8b008b06b6b,0xb00028f8cf1e2b00,0xb12bb0f6bb0f2b16,0x59b91f6b91f9b56,0x52df0c64df0552df,0x2b612df006061e03,0x9b9b726dfdf1df2b,0x1e0352df4e0e06df,0xb2bf32df1e0b22df,0x6bae0a2f09fe02b9,0xb3e5df6ba24df2b1,0xdf6bb38df9b56b12,0x8b952df8b59b2d1,0xdf8b8b60608b8b1e,0x26dfef1df2b2b712,0xdf8b00f06df9b9b8,0x2df0e8b0008b0952,0xb2b042df8b8b00c2,0xb002e8b08b8b02b9,0x8b002e8b08b8b08,0xe08ba2f8b008b8b0,0x23b008b8b08b08b1,0xa52df3b333b3b2,0x446b8b08b2e01b0,0xd22df3e0a52df2e,0xf9b80f2b30f2b30f,0x6b3e00af5e09b80,0xab6b9bab86b2b81e,0xf22dfae08b08b2e0,0xb02b6b6b2b086b00,0xdf009b6b6b9b0ab6,0xb08b2e092f000352,0x14e0652df06b2e08,0x76b9b70c16b2226b,0xb226b226b116b06b,0x28b08b2e00c6b6,0x2df006b0202df2b2,0x2df6b6b222df6b12,0xb0032dfc02df6bb0,0xb9b06b2e06b002b9,0x8b56f1e06b09b6b6,0xb26b22b16b9e08b0,0xf059b36b39b56b12,0x7b7b8b4e07b0098,0x2b2b30f401b01b04,0x80f9b9b80f30f,0xf1e0132df5e098f,0xa2f0dfe02b9b2b8,0xb24df2bdd1df6b9e,0x6b324df2b4e5df6b,0xcf6bc38df9bee5df,0x162df0438df9bd,0xb2b812df5e07b08b,0xf9b9b926dfff1df2,0xf5e0162df000016d,0x9b2b142df1e0232d,0x2b89e0a2f0dfe02b,0x7b000ab6b9bab86b,0x952df8b0162df08b,0xb8ab1e8a52df006b,0xdfaaf8b008b0008a,0x8ab82b8832f00632,0x8ab2b0088b008b1e,0xb9b00ab8b008bab8,0xf0ab1df000c52df8,0xd52dfe52df8bbb1d,0xb6b2b6b4e08f6f00,0xb1e07b09b6b9b6b2,0x7b7b8b1e07b07b8,0x2df2b2b912df1e,0xe0116df9b9ba26df,0x2df1e0832df008b7,0xa2f09fe02b9b2b24,0xf1e21fd1df4445e0,0xdf1e350f5df1b62d,0x7b01b2e01b05c76,0x1b041e1df47b2e,0x2df22762df441b1b,0xe0776df33876df66,0x962df4862df47,0x202020232a62df44,0x3430303030422420,0xb40040400043e043,0x3b19c6df71771773,0x227117112223b313,0x2111772ec722211,0xb1e28b1278b20727,0x8c2b2b8c73b7ec73,0x3b2711072df21771,0x771211213b7173b7,0x4422112211217cf7,0x181442121533df21,0x68b1e06225331208,0xb23b2e20241b1b46,0x2123c22020202023,0x20222021202]) (by decide +kernel)
def n26_d8_2 := decStates xRoots6 wBank 10 48 [0x7004202fc010809f,0x7a038405f8101015,0x1907f0e07f040202,0x60291e5f80c4797e,0x7c0423cbf0048f27,0x5f8f40617e008984,0xbf0700c2ed61030,0x613e048185f86a06,0xc2fc04030bb0040,0x185f8100615e080,0x1030bf0600c2fc07,0x420617e870185f88,0x4cbf5887f1107f0,0x20997e298265d86a,0x34132ec0104c9f02,0x38265f8100995e3,0x42104cbf104132fc,0x713e178f6080265e,0x442fc10278bf0049,0x6c4f8381b176039,0x70d8bf010362ec01,0x17c3f85c3f80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_2 : LevelN true n26_T 8 n26_d8_2 := n26_g8 (decHints n26_P 3772 [0xc1423c1f93df3b42,0x7df3c3c10a3df3c3,0xf3b3133b3c1000c8,0xd3df03c068b222f0,0xdf22000663c8b00f,0xdf23b23b23c22572,0xf8b2472df0202372,0xb3c12672df21172d,0x8b08e1df803b3d83,0x72df2123c18b00,0xd08b2028b8b01e20,0xdaf08b008b03b3,0x219f3df2144209af,0xd87df11a3df14421,0x668b1e0622533120,0x4421b1b01b1b0442,0xb23b212225c22202,0x228b022002202023,0x2022202120202012,0x120022002002003e,0xe87df111af3df11,0x4df0105111711100,0xdf11006061e010c7,0xdaf6e01e7111972,0x80efe016e072e11e,0x97df888f84df88,0x128218108ab89b80,0xe08b08b2e05c8818,0x802b808000800881,0x83b005c821218100,0x2e08b08b00803d3b,0x180c121e0772df28,0xa1f715c0c8f87df8,0x20c110c1122270c1,0x80b7ec8711122112,0x672df210b0b10b2b,0x2872df75c72c2f11,0xb1022b200b725c5c,0xb25c225c28b20b28,0x211210b0b10b72b0,0x1cf0df0b0b972df1,0xb0c8c06b21122112,0x6b00b1e206b00b16,0x50f22259b36b39b5,0xf00b00482df0b7b,0x1b0b427b7b382df5,0x9bdc5c225c421b0b,0xb6b582df6b0bdc9b,0x50f0b0b50f082df0,0x5c282f0b0b182df2,0x250f226b220b29b2,0x50f0b6b6b0b2e20b,0xf0b20b0b250f0b0b,0x2bf0b682df0b282d,0xb0b20bff0dfef0df,0xf3df773b20b0b220,0x1e203b873df773bb,0xb22203b1e303b03b,0x7b7b7703b00777b3,0xc23b421b3b1b3b42,0x7d73b3fc33b73b25,0x7782df21e77d6b6b,0x2732882df773b277,0xe23b23b223b223b7,0x233b33b333b333b2,0x27727001df1e7233,0x124240124242772,0x225c222122bb2bb2,0x26f2df122123b23b,0x1bb05331211e2112,0x214420e1b1460060,0x2122bb122121211e,0xb201242401242421,0x22123b23b2e2cb2c,0x1211e21122053df1,0x1cb0b96df513331,0x12122241b1b46006,0x402e4212122cb121,0x24442444001e406e,0x46660e1b34443444,0xce40e1b3e60e3df6,0x1e31e21e6064660,0xe61e31e65e21e61e,0x240124241c282605,0x231e232223220124,0x122f04df12212322,0x11982dfb82df1221,0x6011c0222312352,0x2122322241b1b460,0xe42121221c122532,0x42444767df667df2,0x443c3df444344244,0x61e41e3df0446404,0x31e27e437e4cc446,0x92df392df192df2e,0xb4bcc292df9e1df5,0x492dfcc5e3be2cc4,0xc8ab223ccb5f4b4b,0xb222ab1772253130,0x90f2b2b90f880c1a,0x85abab7721121991,0x5db9b9bdbdd58333,0x8877abab735535aa,0x92dfab8d4f692df7,0xb2235bf892dfab87,0x22db3db3de6dfdba,0xdbdb0bcbc122177,0xdbabdb20028b008b,0xb333db59bdbe92df,0xc735535aa577dd5d,0x7bcecdb992df7dcb,0x3dfddfcab0edb7db,0xb37fc3dcab355563,0x53ab3abfc3b07dfa,0xd5333907df333fc3,0x31e5dd5dd5ec757d,0xa92df7887dd35dd5,0xdf3555f858ae1df8,0x5dc7dc73d7f55b92,0x2dfc92df53553577,0x5535501df401dfd9,0xab833dfdbab35533,0xdbdb08888cab871f,0xbdbdb00db8b008b0,0x5dbdb53357dbdc7a,0xab33db5cc5db35aa,0xdbabdbabdbdbab88,0x3dddbab303dbdb88,0xc8cbc71fbc0053db,0x3dfdbab0bcbcd0f8,0xdb8b008b00dbdb27,0x2dfdcdb79bdbdb00,0xb333db5ec7dbdbda,0x35535aa5dbdbdd5d,0xedbabbca92dfbcbc,0xbbc0a2dfdbf92df0,0x431b31b34357f1ed,0xe33c3232333f0f33,0x33036303334c3df3,0xfab3d02fe3cc3363,0xf3b92df2e3ab692d,0xaccabbe1dfabf92d,0xdf3d1e33a2df3cca,0xccaacc992df3d5a2,0x1dfaa4a2dfcc5e3,0x24dfddfcab555cc8,0xfab375c2332ab332,0x2353ab3abfc3214d,0x7dd589a2df852333,0x80a2df7792df88ec,0x2df35d3f858ce1df,0xdd5dd51e363f553a,0x78a2dfec735531e5,0xf53355335775ecec,0xdfa01df7a2df6a2d,0x4c77355335535b01,0xb887771224c20c1,0x211210b0b10b2bab,0xcabab7881e7ab7ab,0xecdca1f4c84c8abe,0xb533ab3dd5ab4c4c,0x533ab5aa5db9babd,0xe01dfaa2df3cc5ab,0xffbb0f91f1fb555,0xc7bfb91f91ffb17b,0xf9b0fb7b5ccfbccc,0xccfb0db91ffb054d,0xaa2df7ccfb6fb6fb,0xdf591ffb557892df,0x9b9bdb5cccc55c92,0x5fbcc554a2dffbdb,0x775591ffbfb6a2df,0xfb5fb55fbdb79b75,0xdcccc2efb5fb5fb5,0xb55fbccfb5cc5fb5,0xab08882bab8ababf,0x8b048dfabab06b,0xabab88abab009b8b,0xb788abab0edbabdb,0x9b9bab9b3535dc7a,0xb5cb1dfaabacc5ab,0x29b1773cc5ab533a,0x6b6b09b9b0c19b22,0x9bab22322ab39b30,0xc20028b008b148df,0xab1a2df7dc9b7ecd,0x9bece3f5a2dfab9b,0xedb7db79b9b8a2df,0x9b7739b353dd9b52,0x35bc1dfa9bacc50e,0xaab0aa199155355,0x54b664b5557b007b,0x7a8cca555a5cc58a,0xfaadbacc3535dcaa,0x1553cc5a5332ea81,0xb007b0a81f0aa122,0x66211a22322a3137,0xa57a77a7aa757a52,0xaa7a73a353dda1e5,0xaa1991553553aa7,0xa38b37b007b0adb,0x54b664b8b8ba3030,0xbaadb9bdb5d92dfa,0x5dbaa7a7a2dfccad,0x535daa555a5cc353,0x31b5171e21744435,0xb1b1bcc53331b2df,0xdf4d1dfc54dfab0d,0x50cc0cc7b50db5d1,0xb1bcc51b5431f47b,0x31b2df3557227441,0x5dbde1dfabdb5dd5,0xb2df4fa2df45cccc,0xa2df32dd544cc550,0x354224272527272e,0x531f43cc34353535,0x5445545111df0ecc,0x51729b2ab1700045,0x7b4e030553ab3ab5,0x7401b01b0407b2e0,0x8e055abab557dcab,0x4fe057751e03b2df,0xe8008383dc883031,0x88b008b082d07d4,0x58333851221882d0,0x328111821aa12d87,0x3b3e2dab2e82d4e8,0x55773dc73ef3df77,0x73b54e3537373735,0x5eb2df7573b255c2,0xdc73b2355231e577,0x8ee1df84b2df73b7,0x3b37555b2df35775,0x775355353b7573b7,0x30335533553538f7,0xbc00cd32d3dc2dcd,0x1cbce67dfbcb63df,0x8b008b02d2d07d8c,0x5c22d19b2d2d002d,0x8752d3332d5112d2,0xf7b2df21121aa18,0xdf82d2d8bc4b2dfd,0xe2dbc8c8cbc2d6b2,0x333421e342711df5,0xc33f67df3332a3df,0x3335c3df3332223,0x2232213363330363,0x3233232323223223,0x2df33c12bb2df213,0xfe1df86b2df1e35b,0x1212131e2331aa18,0xf12e3186df1e3212,0x33dc33116faaab2d,0xb21b225e32322323,0x2d2ea2df1e213e21,0x21e12d0f1dfcb2df,0x7e2fb2df03fe211e,0xf1115e21c11df1e1,0x72e1077df111004d,0x154df1017b2e17b1,0x2df1e16161110111,0x1591ffbfb751110c,0xab2df12d9b9b2d1e,0x591ffb500fe157e1,0x2b4e87e1eb5e1fb7,0x8383dc88383086b0,0x38df0088b008bdc8,0xb2121ab6e82d2e8d,0xcb2df383537852b2,0xfa8a1189b9b89b9b,0x181211813281db1d,0x7b01670df091118,0xdca13030013137b0,0x1a111a11a7181661,0xa3537a57a212151e,0xa11a19baa2da1113,0x7df1104df121e132,0xb007b012d0911117,0x8b8b130300138b37,0x9b2da711c2df1661,0x7a212151e1a8aa2d,0x12eba1e1a1e13535,0xf5c0c8dc8180c121,0xd0c1dccd1222338d,0xdc71112211221e1c,0xdf87b2df7a1f4c4c,0xbb2df21e2f8181f1,0xc4c2dd55c72f3f11,0x40df2125c25c525,0x7a1f4c725c225c22,0x1221122174c14cdc,0xfe11df1c2df0c2df,0xc3fc3211221121ec,0x3fc3fc3fc35c223f,0xc2df5c225c2332ad,0x3c2df3f1df7c2df4,0x2df2ad74f8c2dfad,0x25c25c2f2fadad5c,0xf6c2dfad2e25c2ad,0xd2ad421dfcbf9c2d,0x42e3432adad22ada,0x1e3de3df3a3df1e3,0xdf21e3b67dfa67df,0xe3ca3df3c33238f7,0xfe30336333036302,0x3daa6dfac2df3d02,0x3e35e01e35e01e3,0xd67df0b80b3e01e3,0xb30b30c10b2220b1,0xb238df8c0b223220,0x11210b0b10b0b2b0,0xbac2df7778c7ec2,0x58c1e0b4c4c8c90f,0x8b00b0b05338c3dd,0xb3000b0338c8b00,0xab8ab00ab0e0b70b,0x5abab06bab08882b,0xab88ab009b8b008b,0x3d88abab0edbabdb,0x3abab6bbc2dfabab,0x9bab9bae5df8ab38,0xfaabacc2dfdbab9b,0x4fdbabdb33abdb48,0x35535535fc355536,0x55353535fc355357,0xb5535e5155515333,0xf3b773b531b51b1,0x31e510f7af0d2df1,0x573b73b3555fc2df,0x35521df1e535531e,0xf6e4dd2e43553355,0x67df667df1e44a3d,0x4440e1b244424447,0xe1b5e604446c3df,0x1e26664661e438e4,0xdf1d2df0fc2df2e3,0x1e31e67e21e605f1,0x12252e26621df5e6,0xdf117e252225c4e2,0x2df1c1e2121113d2,0x2211e21e11c23f2d,0x12e21b21b225e123,0xb5e21721df1e18e2,0xe082b2b8867df889,0x59b548458549b43,0x9b000d2df9b0ab1e,0x9b2d2df01d2df000,0x9b1e0ab35352121,0x1b449b61e0668b0,0x511282831e141b1b,0xf804d2df553ab382,0x88d1df7d1dfd54d,0xdf7b106b0df087b1,0x8811481b11b145d2,0xf86d2df55ab85511,0x8d2df1c8f8187f1d,0x15171803f117d2df,0x51dd5dd55e10c10c,0xd2df9d2df1511515,0xd2df1921df821dfb,0x414441e1982df11a,0x444241b41b444144,0x404441444341b41b,0x31e24447b444047b,0x1c8f1dffd2df1c1e,0x421e49e2411e41e1,0xa21df1e1431e45e3,0x5e41]) (by decide +kernel)
def n26_d8_3 := decStates xRoots6 wBank 10 48 [0x70d0062fc35018bf,0x7e0080c4f8120317,0x2fc08018af004062,0x45f80e0317e4800c,0x18bd084062fc4101,0x4613e0c00c5e8160,0x7f0347d5907d004,0x86a4f80a1a97e36,0x100d4bf010352fc0,0x23293e0586a5f8,0x51fc010f48f0dc7f,0x21a13e028685fac,0x154342fc040d0bf0,0x24f97e3f80e1a17e,0x149f024052fc0123,0x295e0080a5f8020,0x4052fc90014bf020,0x80a5f8820297e03,0x7f18c7f040052f42,0x13e158fe230fe380,0x12fc010249f00622,0x201]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_3 : LevelN true n26_T 8 n26_d8_3 := n26_g8 (decHints n26_P 3777 [0x82021bb15cbb8001,0xfbb80ab8ab8cb80b,0x8b008b00bbbba13d,0xb727dfbb8000bbbb,0xb3b11bb25c2bb18b,0x21bbbb1bbbb3bbba,0x1e8fe2df2bb111bb,0xebb8abbb8bb8bbbb,0x421b1b11b1b14423,0x1033df0533121224,0x124420e1b1460060,0x23b23b212225c222,0x3c221212bb21f2df,0x1221229f1df82221,0x4dfbbd0febf12212,0xbc41fcbd0f0b8cb3,0xb008b0bbbb041fbc,0x7dfbbd0f000bbbb8,0xbb25c2bb130fbbd7,0x3bbbbbec3dbb3b11,0xf21121bbbb1bbbb7,0xebb88cba6df8cd0,0xbd0f3e2dfbb2e2df,0xb3df3c3bd21df5eb,0xc13c3c1222844df7,0xf3c01f0f3b3133b3,0x1016103c3c17c3d,0x22a6df223c211161,0x2df27e2df23b23b2,0xf12ae2df8e2df20e,0x2ca6df2223c11e2d,0x2df82e2df3bab83b,0x75f8188afaf1dfde,0xdf2123c1be2df211,0xb3d3b212123c1ce2,0xdf6e2df113b713d3,0x9c211f21df78f9e2,0x18c3df053312122,0xb1b11b1b14426006,0x225c222122124421,0x22bb23f2df23b23b,0x22212211227f2df1,0x212121cf1dfee2df,0xe6df1e23c221212,0x2112211246f12112,0x17b1511173e19c11,0x111254df1017b2e,0x1518df11161661e1,0xbb3e11e71da6df2e,0x2df1bbdf1df0f2df,0xe19f2df8e173e16e,0x21227e1eb3e11e7a,0x21064df214425331,0xb14600601bb04421,0x662df81e214420e1,0x1221225c22212122,0x2212121223b3b222,0xab8ab2e82221bb1,0x20010088384df6b8,0x888b008b00818128,0xe8618df718df8000,0xe2df84d80ebb8bb2,0xbf2df8ab88de2dfe,0x1e6df85c82121818,0xf2df830fab3b83b,0x1fb1df4d8811888f,0x10b1211812f2df28,0x17b014d051a11,0x12027b7b17b7b1,0x18df11666117b7b1,0x181118114d818118,0xb115c82121e14d17,0x14dbb8bb4d173b73,0xb121e14f2df28118,0x484dfbb1051a1110,0x18b8b17b007b0011,0x1666118b8b100100,0xbb1ea6df11918df1,0xe2dfbb4d8bb002df,0x73b1121211bb1719,0x12ebbb1e1bb1173b,0x53b113b0c5111e21,0x1e17171f08df773b,0xb73b7ec73b721712,0xfab3e2df3b5c2273,0xbe2df21771ab102d,0xb7173b73b1112711,0x1273b5c23b211213,0xdf777172227223b2,0xc11e211221121731,0xc0bb10c01dc7170,0xc128b1118b15c0c,0xf2dfbb7ecec70c21,0x24e2df5cbb202dfb,0xe2df214d4d15c5c2,0xc27bb7ec72e4f11c,0xe121121771ec5c25,0x1211cfbbbb9f2df1,0xf2df225c4d25c121,0x221b2e21125c222c,0x32223c24441b23c2,0x22262223c2220222,0x4242442244122620,0xe23c222422424242,0x2df8df2df3b333b1,0x3c2e231e21991830,0xdf1393133b33b2e2,0xc10c11931df99ef2,0xe07ecec79e071710,0xc10c10cfe0303df6,0xd55e10c10c151710,0xdfd03df803df5ddd,0x7fe03df1603df502,0x5f11903dfa03df12,0x1551dd5dd5703df3,0xff03dfb03df15115,0x2df11c03df1fbf13,0x3b1e213b2221e1a8,0xdf703b53b1e353b1,0x3b077b3b0773b164,0xb3b1b1b73b427b70,0x3b1e23bdf3df4721,0x2df8113df3b1e33b,0x2777213df21e7860,0x3b23b23b23b2323b,0x233b33b33b33b2e2,0x72277270cf1e7233,0x2218cbf24df8cb27,0xcb1cbcb3bcb3d3b1,0x43df2cb111cb21cb,0x13dfbc88bb890f89,0xcbcb0717dfab88b,0xb1e8cb00cb8b008b,0xcbcbab8cb8cb8cbc,0x6f00374df1d3df00,0x3030003c0202000c,0x800062e061e0f0f0,0x7dfab83a6df413df,0xe88b6e0ab292df52,0x702df2e08ab8ab1,0x4fe0ab8513df82e,0x8080d24df8801088,0xfc38511825c28111,0x118218fd11c85583,0x2e81c8e8cf3df281,0x88b008b081c0ab,0x881c88713dfab81c,0x180b0e1cabab1c1c,0x20b0100c10b2220b,0x70bab0b0c80b2202,0x9c10b210b0b10b0b,0x80b0b8bb1e8220b1,0x1e0b8ab890f0b80b,0xc2dfab88927dfab8,0x82df0b80b000b83,0x913df0b88b008b0,0x12212b7d0e0b000b,0xd220227d03b05335,0x17d219917d7d73b7,0x13df88abab227d17,0x7d902df7d7d88c83,0x8713dfab87d513df,0x8b07d7d0880eab,0xd3df000e7d007d8b,0x2001b000c6f01b04,0x44f0f01e3003c01e,0x60b7f2e066004,0x4044004434342424,0x2df22c13df8b0400,0xe01f6df33d27df0e,0x32d13df2e0a02df1,0x3033020202202202,0x1e2182223e030303,0xf0bb5ab383ab5818,0xd7bbb0bb180c723d,0x23dfbb427bbb0804,0x4523df21bbb1b1b9,0x8ab8ab81e28608df,0x2dfb02dfa23df8bb,0x23df2bb4d8bbbbc0,0x2bb28282a8fbbbb4,0x823dfbb2e282bb28,0xbbb2bbab4dbbbbab,0xa9fbbbb623dfbb2b,0x662bbbb22bbbb2bb,0x666773dfee64e3df,0xb4d23df434342424,0x7df1e2df22b23df8,0xe23df8b2f6df33c3,0xb232c23df8bd02df,0x286df38b2172df28,0x32e17b27b2112223,0x427b2e07b6e05131,0xf7df4121b01b1b00,0x3df27e01e711e21f,0x20202021212000f2,0x23e020025e02e20,0x2e212e1f12200220,0x12cb2b43df23b23b,0x13331121223c2212,0x601133df0817df5,0x2df8122241b1b460,0xe1ba6f1212122e0,0x44244424440e1b7b,0x449c3df444344434,0x64669e40e1b5e604,0xe603af801e31e266,0x25f5e61e31e65e21,0x424e24df12424126,0xc32212225c222112,0x121c2a04df25322f,0x22352118813c2212,0x601233df0222321,0x2122322241b1b460,0x42404441df122532,0x40400403e434342,0x41b01b0089c3df44,0xdf1e0441e31e2404,0x1b461e0668b44541,0x80ab8ab2e80041b,0x1b01b4041e0584df,0xc6f081e01b01b404,0x100082e08008ab88,0x668b00803535212,0x1e41b1b01b44861e,0x424442444541b41b,0x4445444341b41b44,0xe24447b444047b40,0x2df933df71f52e31,0xbe2451e41e571f11,0xdf1e5431e45e31e4,0xc6df0c6dfae45641,0x1e48e3df31e42441,0xdfac3df1e4127df3,0x4464847df01e45e3,0x44144661e42e3df0,0xdf1e33c2e200fe42,0x14b4b18212df8b33,0x4bc33df15e39e232,0x15ccb5c0011c9f4b,0xbbd0f90f8c2021cb,0xfbc673dfbcd0f41f,0xcbd0f0917df41fd0,0xb008b00cbcb373df,0x2cb130fcbcb00cb8,0xbec3dcb3b11cb25c,0x1cbcb1cbcb73bcbc,0xd0f8c8ce33df2112,0xfd0fcbd33df0ecb8,0xb42941df1ecb5c6d,0x3c3c1222421b11b3,0xb319e3df33c3b3c1,0xf3c01a17dff0f3c3,0x1016103c3c1bc3d,0x3c22543df2211161,0x3df2143df23b23b2,0xf12443df243df2c1,0x3c1222643df2b23d,0x3df8d33df3b3d83b,0xf818412df312df74,0x216c6df2123c113b,0x713d3b3d3b212121,0xdf343df043df113b,0xb1b14421b41dfc41,0x31121224421b1b11,0x1cc3df0b17df5133,0x1b11b1b144260060,0x12225c222124421b,0x2cb2d43df23b23b2,0xf12e21122153df12,0xe212121214af843d,0x122112d41df12113,0x784df74e1e1f1121,0xb2e17b1c17df51e1,0x1754df354df11017,0x3df111616111001e,0x3dfcb3e11e72e135,0x1043df1cb612dfa4,0xe1eb3e11e7de176e,0x17df513331121227,0x42121464df21442d,0x41b1b4600601cb04,0x21122762df821222,0x12212121223b3b3e,0x884df9b3e82221cb,0x88086b0e17dfab88,0xdf0088b008b947df,0x9d80ecb8cb2e8a47,0xab888743df843df8,0xf830f3d3b83b2121,0x9d88118051dfa43d,0x21181c43df28168f,0xdf511984dfa1e191,0xf17b007b019d0f17,0x9d811181661e1fe1,0x3b21217118111811,0x819dcb8cb9d173b7,0x19121e1e43df2811,0x27df511a84dfa1e,0x8b8b17b007b01cb0,0xf16618b8b1001001,0xcb912dfcb111453d,0x121711343dfcb9d8,0xcb1e1cb1173b73b2,0x7df5c0c81e2112eb,0xc1f98dfa1f0c7174,0xc0c1c98df0c10c70,0xb871112211221e10,0x818b12df8e33df7a,0x4f11643df210c0df,0x5cab2253df75c725,0x5c225c2125c25c72,0x21771ec7ec725c22,0xdf453df353df1211,0x11221121451df351,0x11b21b1b12114442,0x1dd51133fc3132e,0x1017b10111564df1,0x1b1b111b14147b10,0xb7337112225c2144,0x1e1cbc12df753dfc,0x4111653df4553df4,0x4212121217232114,0x3343131373741221,0x1441141551df1e14,0xdc15c1e215c22241,0x5dc3e82df3b53df5,0x1b0427b2e07b6e0,0x3dfdc5c1e25c421b,0x3df29e0dce92dfc5,0x25c22000a53df295,0x5e02e2020202025c,0xe200220023e02002,0xb3ecab15171e2171,0x4dfab03d0c5dd53a,0xd0ab7b50abec3d66,0x7421b51b5427b503,0x5dd5abecab5571e2,0xb5abd12dfabd53df,0xf55e53df251c0dfa,0x5272725c725c5289,0x521e53d53d52e272,0x1df063dff53df525,0x255225525b51dfa5,0x173b225c27213b1e,0x3b573b330c37353b,0x7b3b0773b764df70,0x3b1b3b427b703b07,0xb73b2225c23b421b,0xf163df73b333fc33,0xe7313dfe12df463d,0xf773b2777263df21,0xb23b23b72732363d,0x33b33b33b2e23b23,0x7c51df1e7233233b,0x862df2e427722772,0xe4bf7df21e4962df,0xae3df31e4403df21,0x4464044517df31e4,0xe4044661e43e3df0,0xe25e01e31e27e407,0x401b01b044e05e39,0xcf7df21e0132df00,0xf31e0303df3c0020,0x417dff0f0030be3d,0xb33df00062e061e0,0xfdf2df4a6df663df,0xdf392df777dfc47d,0xf8b5e0963df00e07,0xdf0b6df763dfd33d,0x2df877dfe47df2e2,0x6e0a63df03f6dff9,0xf6b2df863df563df,0xc0d51df05fe07c6d,0x34df41f1c01080f1,0x25c21c1111c01c02,0x8551c3fc31c5111c,0xdf41f21121fdfd18,0xdfd0f41f6d2dff63,0x1c1c80a2df41f1b6,0x8c8c2dbc1c563df8,0x1c1c573df1c41f0,0xc8c1c001c8b008b0,0xcf9e1c8cbcd63dfb,0xa]) (by decide +kernel)
def n26_d8_4 := decStates xRoots6 wBank 10 48 [0x702c092fc10024bf,0x343f8783f80e0496,0x59c7f5987f0487f0,0x6020025f8080093e,0x7c520049f5c80127,0x4f8200093e1f0024,0x49f0200123c0b004,0x97e0a8024f92000,0x12fc070049f0540,0x22f8300093e038,0x71040127c1b0049f,0x1e108024fa1c0093,0x1fc1b004af06c012,0x22f8923f82e3fa16,0xc5f3b47f11c7f30,0x215e438fe118fe1,0x4042fc90010bf020,0x8085f8820217e03,0xb010b90b0042ec2,0x1d65f83c3ead03e8,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_4 : LevelN true n26_T 8 n26_d8_4 := n26_g8 (decHints n26_P 3761 [0xb0c10b2220b12b0b,0xdfec0b0b503df8c0,0xb10b0bdc70b0bc44,0xe8ce33df211210b0,0xb763df0e0b88cbb0,0xe0b7b2df8c8c90f0,0xc8c8cf77df41f8c1,0x8b00b0b08c4c2dfb,0xb0073df0b8c8b00,0x7d12b7d79f2e0b00,0x57d3337d5717d222,0x3b7d220227d03b07,0xf8c211219917d7d7,0x163df4f6dfbc3e2d,0x7d173df113df8c8c,0x3dfbc8c7d863df0e,0x7d7d08c2d1e8cd6,0xdf2e7d007d8b008b,0x333dfbe098f00061,0xab8ab1e85e0433df,0x3df81e0a63df5e08,0xb88ab5e01e8ab817,0xe0473df5e08b6e0a,0x5172bc2ab175555,0xdd53ab3e73dfab,0x7b50db3bcfcab0db,0x1b54bc7b5081f0ab,0xab557dcab74ab1b5,0xfabdb5dd5abe73df,0xdb022dff12dff73d,0x73dfc73df581fab5,0x2df77dd5ab47f55b,0x5575775db7dc758b,0xbd73df6e5db5bc57,0x5db55db5161dfdbd,0xc22025c215c2221e,0xf683df5dc14e2df5,0xfdc3f82dffc3c83d,0xc983df0cbdd5317d,0xd09d7bcb0cb1d0f0,0x1bcb1bcb427bcb09,0xe2df5c2225c25c42,0xbdc1a2df783dfdc4,0x122dfd83dfa83dfc,0x2cb9d9dcbcb222df,0xf5c2e6fcbcb483df,0x25c2cb5c25c2583d,0xcb83dfcb2e29d2cb,0xcbcb2cb9d9dcbcbd,0x61dfcbcb883dfcb2,0x2cbcb22cbcb2cb2,0xdf2293df1a33df00,0x5b47df1003df21a6,0x17df3092df33a7df,0x4e07b07b2e07b051,0xdf401b01b0407b8b,0x2df3b6df393dff33,0xa2df4a7df057df5e,0x83df08bae06f6df2,0xf193df2e0f83df0e,0xe0ac6df9b2df493d,0x172f50df2ab1717f,0xb6e07b53cc3ab7b5,0x1b01b0407b030007,0x55ccab557dcab740,0x57751e0593df8e0,0x17b27b21122214fe,0xb2e07b6e0513132e,0x11e21421b01b0427,0x2000693df27e01e7,0xe02e202020202121,0x200220023e020025,0xc1422b3df3b42111,0xdf23223222322323,0xf7a3df2d13df26a3,0x3c3c1c23df129a3d,0x13c17d2df3c3b3df,0x33f0f514b6df223c,0x22df8563df53a2df,0x1222333184f8184,0x16103c3c19d3df3c,0x233ba3df32261010,0x212123c1bb7df212,0x35313f0f5aa3df35,0xdf4cf8a3df5a3df1,0x634df12424121c61,0x1e23222322112424,0x221c2c04df232223,0x3df1221122014df1,0x2121352118d2df4b,0x601ad3df0222321,0x21b1b11b1b144260,0x31e2322122322244,0xe61df12223322253,0xdf04200021122112,0x23b23b2e200425b3,0x3df0008b02002020,0x3b1221004c6df06b,0x3030003c7e03b3d8,0x12162e060222f0f0,0xbbe0202022000222,0x69e425e45c2e40e1,0xf448b3df44466646,0xc2e2441c6df40c6d,0xe1b1e606af801e33,0xd3df444344434440,0x1e65e2325e60444b,0x449c2260bf5e61e3,0x24242424242e2442,0x21b2e2543df22242,0x3df3b333b3c21b22,0x13df822dfab3df66,0xe231e24449c999c4,0xb7dff0f4e2572df2,0x2202222c2df31e2e,0x6202226222f72df2,0x3df9c3933b33b33b,0x29c229c371df999b,0x2643dfce2ff2df6e,0x763df8ab8ab23c3e,0x4e29c999c8922df8,0x4e2672df2e2bb2df,0xc2df31e2fb7dff0f,0x222182df22202225,0xabcb3dfab6202226,0x3df9c9c999cac2df,0x4ae27229cfaf99bb,0xf2e3be2dfee24222,0x3df2e2263df2cf6d,0x22dfeb3df863df21,0x3df3227997513dfa,0xf222025e323de2ba,0xf76202226222782d,0xf6667571df99db3d,0xdf5a6df9b3dfc33d,0x2dfac7dfd47dfef2,0xf6fc3df66f07df49,0x1dffb3df01e6d64d,0x6dfbb3df043df02e,0xc7df157df6e2df5b,0xf01e67f6df4a2dfc,0xf5a3df0b22df0c3d,0xe6bc6dfab2dfdb3d,0xf01e60daf1c3df01,0xb04f660386df2d7d,0x405e4174dfae40e1,0x441e31e26664661e,0xdf4862df442d3df4,0x441e21e61e044962,0x34441e61e2442424,0xe60e1b1e61e34434,0x4434342424000609,0xdf05d3df042e0440,0x43dfd23df8b04474,0xf33257df7e2df221,0xf3d3df963df08f6d,0xb793df0432dfe22d,0x8b001b0c6f3d3df1,0xf2202326a3df8b00,0xf223cfa3df22372d,0x3302028b223cbd1d,0x3f0f0c7df33486df,0x3038b33f0fce5df3,0x771df00fb3df0444,0x1df00066dc3df8b0,0x4240468b7b1df08b,0x4400403e434342,0x1b532df0448b044,0x42243e240404001b,0x444004443343e3,0xb044461e0668b444,0x4001e41b1b01b1,0xfab86a6dfab3df80,0xd3df0ab592dfbc7d,0xd3df08b2e03e1df3,0x8743df8e23df8b08,0xb8857dfabde2df88,0xdf0a63df0ef6df8a,0x8b8b2e0632dff22,0xf0ab8eb3df88b8b0,0x283c8283c8086d3d,0xb0ab7e7df08b008b,0x8b3abf0f838f0fa,0x2df132dff22df8b0,0x8b0caf000c3df063,0x2c1df00066ec3df,0xab82b2b80068b2af,0x88b08b9e0ab9b9b,0xf957dfee2df843df,0x12187e0aaf00ff6d,0xab35352e6df0082,0x68b3e0aaf01d2df0,0xb1b0440d3df61e06,0x20221e04481b1b01,0xdce2dfae242224ee,0xdf0cd5a2dfdc7dfc,0x2483df20032df6d3,0xdf28b008b423df2e,0x1e28b5e203e2bb7,0x32e2f0f20cdcd3df,0x1c3df023c28b008b,0x1e266220971df00,0x424240e1b62cc1df,0x3df66044d3df4343,0x33f0f3c223c6664e,0x1e60132dfc6f0f0f,0xf301e623c202323c,0x24241e604f5e63f0,0xe641e60040043434,0x7df8e2df22243df4,0x6661e09f6df3335,0xdf661b6661b66606,0x6266620202327a3,0x630302200223c066,0x30033f0f06606366,0x64665e0660606663,0xe0a4ba4b94b94b66,0x8aaab89984e60661,0xe09a982e601e61e0,0x1e02000203c01e61,0x1e6300030f0f01e6,0x669e26660665e060,0xaa73e24222426662,0x2e2693df21e61e07,0x2e621e65e2f23df,0x1e632e2f0f21e61e,0x4b66626602e20260,0x661e0a4ba4b94b9,0x43df8b0400040666,0xfaa457df9e2df993,0x1e60832df1e0af6d,0x9a98a3df8b2e08b0,0x2000208b01e61e0,0xe63000308b01e61e,0x242466604f04e601,0x4474df5d3df43434,0x22443df66604e1df,0xf6df33557dfae2df,0x3df0332df8d3df0b,0xf202329a3df66089,0xf302021b3df2472d,0xdf03032c7df3586d,0x24446660b7f002c3,0x444344434442444,0x31e26467b6660444,0xe6469e249e61e01e,0x463e042e6465e342,0xc1100042e64642e6,0x93df8e07ab871189,0x77b12829c7b11e0a,0x207b6e0573ab385,0xf3df4fe3df07b00,0x7171401b1b001b0,0x2e08ab8ab1e817fe,0x3df4e08b000932df,0x828182e0ce3df0e9,0xb00583ab385ab182,0x7b00932df0007b7,0x41f3df07b4e07b8b,0x401b1b001b02f3df,0xe116fe0ab84f3df8,0x4df80b7ab8711882,0xb10b562dfa32dff8,0x110a3df1a3df10b0,0x385701282801807f,0xb5c8c2800b573ab,0x3df7b100b00b7b10,0x1b18f3df46f3df7f,0x7171481b1b1b0df1,0xb7ec0b5e10b18c1,0xaf3df1711710b0b1,0xb110b1281df0b0b,0x943df41b001b41e1,0xdf33a57dffe2df22,0x4343424245e0007,0x232cf3df00400404,0x3030303020202020,0x3dc71188113333e0,0x32df8b63df73fc33,0x112a3df3185f818b,0x5dc711282811365f,0xdc80dc575c3fc323,0xdf087b108e62dfdc,0xff3df4dc37b10040,0xc31431b1bdc11b1,0x1131e1cd1cd10c73,0xdc337313dc7fc373,0x104df004df1fc333,0x331131481df381df,0xe081e3ab1e81e311,0xde3df33a3df39,0x1e35ab1828281833,0x4df37b2e07b6e058,0xb1b001b0304df420,0x30035e0ab338431,0x33e02e303030003,0x2741b551b4300330,0x504dfc63df533572,0x704df5613dfc32df,0x5454343424245d8f,0x2725272723255454,0xdf404df535353535,0xb45581df681df804,0xf1e31e2441b4541,0xe510fd32df604df1,0x4244422e45454441,0x4445444341b41b44,0xe24447b444047b40,0x34445e3442424449,0x4445781df1e54434,0x72272e45452e4545,0x58e32df810f51e35,0x154455544a3df41e,0x5551b31b355151e2,0x57b505f62df5550,0xb551b5dd4547b505,0x52527272325441b1,0x3343535353542242,0x5445545881df1e54,0x9d2df1734df11145,0xa2df1e517b6df3e1,0x32df904df1c1e156,0x7b156e15a3df11cf,0xdf654df11017b2e1,0xe1616111001e1954,0x1228df9e1414df51,0xb5e1555114df55ce,0x11ad2df834df8e1e,0xe23122a62df82352,0x442121b74df21441,0x241b1b46006011c0,0x221221225c1e2322,0x21222532523fc232,0xc6e822211c122121,0x88181086b0ab6e81,0xbdd2df88181e74df,0xab8fd2df0088b008,0x21218189b88514df,0x585ab2b3e6df85c8,0x80f2d2dfabfc8353,0x88118981df904df8,0x1b04df2813c1dffd,0x1811858118812118,0x7b01e0f051e1811,0x2df81001001e17b0,0xf11614df511661ed,0xe0f115c82121e1e0,0x1cfd111fc83531e5,0xd04df281181e0f88,0x1bd2df934df121e1,0xdf1c7a2df58b6df1,0xe18a3df8fd81c242,0x8b17b007b011c051,0x6618b8b10010018b,0x12111c11714df511,0x1fd1e1353551c112,0x4dfdd52112ebfd1e,0xdf2b2bec7dd5dda3,0xdffc1c2b2b1c79b6,0xe0fe0f5fcfc33697,0x51e326f55aa3df35,0x8b5fcdd3d01c52b0,0x14df2b735538b555,0x3d335c32371cec78,0xdf1e533553357752,0x5535b81df1c1c114,0x333233fce0f3fc53,0x10cd84df0c135532,0x3df75c22363df70c,0x13df342df514dfd6,0xa3df2195f614df17,0x10c15c0c7294f11b,0xdf75c2721121e10c,0x22314df227212882,0xdf714df414df15c2,0x11221121d81dfc81,0xf35e0733710c0c12,0x35e073313000ca3d,0x2e3030300030300,0x10c0c1300330033e,0xe63df7fc33367df7,0x1813df642dfe14df,0xa3df316c0dff14df,0xc730c3137a0df11e,0x3731131e10c10c10,0xdf337313986df7fc,0xdfd14df1fc333c14,0x131191df091df024,0x8cb8880808311331,0x86b0ab82b2e80ecb,0x82b0088b008b2880,0x8181524df8886bab,0x182b2b82b3d3b83b,0xdf3b814c1df9d881,0x3b1181424]) (by decide +kernel)
def n26_d8_5 := decStates xRoots6 wBank 10 48 [0x22f407148bf0647d,0x7e588fe600fe080a,0x1fc2a17d0c1fc0e1,0x6110205f8f23f854,0x7c07040bf020102b,0x5f8820817e160205,0x7f084102fe23040,0x38165f8100595e2e,0x2102cbf1040b2fc0,0x300415e03810578,0x78907f22c7f17c7f,0x7e370fe0e8feb48f,0x1c802bc301fc551,0x6038485f80e1213e,0x7d0d1fc241fc2417,0x397e0c00e5f82a3,0x47f09c7f01c7f314,0x78580c17e3f8feb1,0x586f3085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_5 : LevelN true n26_T 8 n26_d8_5 := n26_g8 (decHints n26_P 4014 [0xf6e07ecec710c0c1,0x8b6e071711e00b3d,0x80008003e80cfe0,0x684df080ab89b800,0x484184df884841e0,0x6df8081e0ed6df88,0x80353580002121dc,0x1b44861e0668b00,0x1222c6df1e241b1b,0xb942df80b74c4c72,0xf3e29c1e210b0b10,0xdf59e2d98df2e2a1,0xb21b1b221bde2d28,0x11e210b0b10b74c0,0x4449e21eaf0b0b9c,0xdf840df52e344545,0x551840dfc42dfc24,0x441b4241b4451e41,0x341b41b3e4244be2,0x444047b404445444,0x551431e45e34447b,0x2df2e25e41991df5,0xe31b4e1f41b4448f,0x4b190fd42df890f1,0x4241b44e1f1e414b,0x33e42449e232441b,0x444d74df4443444,0x5e34447b444047b4,0xa91df4b4be1f11e4,0x1ab6df8810c15e41,0x559a2dfab85dd52e,0x8f818e42df8f63df,0x4f113b3df4b3df1e,0xdf2831280c0c118f,0xc1d84dfdd0c71ab6,0xc0c1b48df0c10c50,0xd54e6df1110c2e10,0x2539a2dfab385c5d,0x72dfe74df80134df,0x67f087b108c72dfb,0xf4334df434df7b10,0x81b1b45f11b1534d,0x51dddd5a34dfdd54,0xdf13d2df511dd515,0x1dfb91df934df734,0x1b82df11834df1c9,0xe07ab8700011883e,0x81128111e06b3df8,0x73ab3857be071712,0xdf07b2e07b024e05,0x1b001b0d34df4c34,0x43c223c08fe0401b,0x33dc41b9c044df1b,0x42df244df073dfdc,0xf8f544df9c913dff,0x3c23c2323c42249c,0x44df4343423c29c2,0x9c4644df4e96df44,0xdf9c3dc39c3dc3dc,0x1df0a1df744df144,0x1b49c41b41e29cf9,0x52df344df0b1e344,0xc49c44410b0b10b0,0x9e2441b4241b4449,0x44344432e4242444,0x4047b40444084df4,0x3434445e34447b44,0x411a1df0b0b9c144,0x49c49c2e49c49c44,0xb73374441122114,0xf410b0b10b152df8,0x221b1449c1148b3d,0x12121212321221b1,0x800b571e35742242,0xbe72dfd72df184df,0xf47b100b00b7b100,0xb1b9c11b15c4044d,0x33430b313730b441,0x1412a1df0b0b9c14,0x7878777878411441,0xc8184ca1f4c2e877,0x584c4c8d1f282120,0x312320c8853383dd,0x385aa589b8bc2523,0xbec8ab3e70df5853,0xb10b2b80b70faba,0x44df29c18122810b,0xf5b1353df13a1df9,0xaa2df944df72e1b0,0xb0b2b2b0b19c9c17,0x1f5b5b9c11bb3df5,0xc2df1b0f5b1b0fe,0xf5b15b9c19c5b15b,0x5b9c5b5b972df1b0,0x5be28df5b0f79c0e,0x55b6c2df91f0eb0f,0xb7b5b0e9c5b7b1,0xb05b282df2bb0f5b,0x5b65b144df9cb0f5,0xb19c9c19c5b669c,0xc9c0b5b115b0b72b,0xb115b9c5b19c15b2,0xab1e80e0b80b4e85,0x2b8282120c8182b8,0xc2dfab88f28dfab8,0x80582df6b8800887,0xb008b20218128200,0x80244df344df88,0xc182b2b82bab7878,0x122815c1df0b80b9,0xcec7772b7ec29c18,0xfcb3df82b8897dfd,0xba1f4c2b4c0e2b4b,0x4c20c4c124c212b2,0x6b05332b3dd52b4c,0xb232e34df2b2b06b,0x32b8b008b22b2332,0xf0e0b70b73002b03,0xb9c10e2b7750f50,0x1821121ed5df0b2b,0x90b91110b19c1119,0xb2120c0b10b0b899,0xa99038df590b0b20,0xb7b900b0b058c2df,0x2027b7b97b000b07,0x544df0b97b7b2001,0xbab0b0b70b660b6,0x1191729c10b1228e,0xb4c9990b970b0b71,0x935590b0b21210b0,0x97b007b00b0b0533,0x6339252330b23255,0xe0b1110b19c3660b,0xb11191453df21125,0x990b980b0b50f2b0,0xb21210b0b1c2df9,0xc2dfa99138df590b,0x682df0b90b000b59,0xb2028b8b97b007b0,0x6744df0b928b2000,0xb50f0b0b70b660b,0x21122c0b0b1110b1,0x4f44df44472e373e,0xdfd44df7d44c82df,0x471e414b4b17d252,0x241b42e2314df322,0x1b1e42445e2441b4,0x3e43445e3441b434,0x44047b40444284df,0xa1df4b4b714447b4,0x5b1444744471e416,0x5fb91ffb5715bb0f,0x177b0f5bb0f5b777,0x3df5b7d2b2b7d177,0x1414df5115b711db,0xb15b15b1555b55b1,0xfb515fb1e12e5b15,0x775b7b15b115bfb5,0x5b77b0f5b077b5b7,0xc7775b65b65b75b0,0xb5b115b75b1715b2,0xdf82b8463df88aba,0xeb3df0e7d2b7d173,0xeab8514dfab837f,0x6b6b03535882121,0x22b2783b28272b3b,0xe2b00d44df8b008b,0x22b16c1df92b9713,0x779977a792712b12,0x51614df517911191,0x790353511212155,0x20092027997b007b,0x2b997d974b664b29,0x977a7927191222e9,0x51797d997d2b7d79,0x51121215551714df,0x8b97b007b0790353,0x664b28b20092028b,0x21122c991119174b,0xdf0f2df2b2ba43df,0xf5e0107df9b9bb57,0xf1e00c3df3e0352d,0x4df3e02b9b2b904d,0x16bb0f6b12b00085,0x968df7e0b0f2b,0x91f9b56b91f6b59b,0x5e0d62dfc62df6e0,0xdf0554df4e0352df,0xf5b100660060454,0x79b9b79f2df15bb,0x3dfb0f000854df3e,0xfb0fb0f5bb0f5b88,0xdf11e01c3df0623d,0x17e0b0f5b15b228,0xf5b57000a54dfce,0xfb0f6e091f9b55bb,0x6064e015e0a72d,0xab3fc3abab2babec,0x6bab273dfdbb07df,0xab0abddabdb852df,0xdf3db81fabdb0db5,0x4dfab339fdbdb4c3,0xdb6b6bdbabfc3321,0x1fdb22b1ab2ab12b,0x33db3dbdb3db81f8,0xdb330ab330db33ab,0xbdb054dfdb5e3ab3,0xdb3dbdb3db7a1dfd,0xf81f0ab7b7bb54df,0x1bdb437bdb004b1d,0xccd13dbdb3431bdb,0x6b6b2d73370c1cdd,0xccddccd973dfbc2d,0xdf670df1e13dfbcd,0x349f115c3df31670,0xcd11cd11fc7330c1,0x1131e12cd112cd11,0x1330723073373373,0xf2d2d154df15e373,0x7b7bdc1311318a1d,0x37b100dc040df0cd,0x1e23113431b11b14,0x445454441e052e3,0x2424447e2401e41e,0x1b4441e31e41e244,0x1b4431e41e31b434,0x1e40443e0441b404,0x72274e47b444047b,0xa73df51e0553fc35,0xc3df41e0f13df2e5,0x5202027325540006,0x422420202215221,0x1b3001b30033033,0x443e01e4334303,0x447b4e07b7b8b044,0xb2b14004441b01b0,0x84df6bbb79b9b712,0x26b0bba13dfbb6b3,0x14d4d15c723df06b,0xf44f117c3df8c3df,0xbb116b117171033d,0x6b75e12bb1126b11,0x9b5736b57ecbb7ec,0x54df1e1711717713,0xf9a1dfbb484dfbb2,0xbb11bb1fa1dfea1d,0xf4d04d7b7be54df1,0x14f54df7b1005b1d,0xe31e21e146b1b11b,0xe01b4041b4441e01,0x42424445e2401e41,0x3434441e31e41e24,0x41b4041b2e41e344,0x44047b1e40443e04,0x2df22b43df4e47b4,0x207df33c57df1f,0x1b0001b3e0584df,0x4df40009c3df41e,0x16b2212b2020232a,0x9b30304224202022,0x433430303356b335,0x4004400b1df4e01e,0x447b4e07b7b8b04,0xdf2b14004441b01b,0xcb79b9b70c12bc98,0xcbb52df6b6b373df,0xcb26b06b5c983df,0xbc3dfcc3df19d9d1,0x7170c1133dfd6f11,0xb11cb116b11fc6df,0xcb76b75e12cb1126,0x17177139b5736b57,0x754df1354df1e171,0x1e1cb11aa1dfcbcb,0xd09d7b7b264df1cb,0x364df7b1006b1df9,0x1e81e146b1b11b14,0x52df8b08b08ab8ab,0xc3df8b2e08b8b00c,0x8b0ab82b88b8b00e,0x8a64df8181e8b08b,0x8b08b008bdd6df81,0xb78df85ab1e8b08b,0x8b008bcc2dfab58,0xe0c52df0e8b008b0,0x8b964df8b8b008b5,0x8b8b668b060864df,0x473df08ab8ab1e8,0x6f0d3df00d52df6b,0xb82b88b008b3e08c,0x4df82b82b8086b0a,0x8b28ad1df82842,0x9bab9bab0ab6b08b,0xbbe5df838538dfab,0x6b6b06b08b008b3a,0x554df0d52df652df,0x8b008b1b1e0ccf00,0x864df8b964df8b,0x8b8b05f08c1df0,0x8000d3df4e0e52df,0xb00823b23b2b82b8,0xb33b33b9bab9bab2,0x5e0e52df2e09b00a,0x88e08b08b081e01b,0xf2df22c43df1e044,0xdf0307df33d57df2,0x64df1b40652df074,0xb04df8b008b41b0e,0xb42242772df20232,0x43343886df302028,0xdf040f64df43038b,0x8b4040ba1df00454,0xb4041b41e01e31e2,0xe2440404441e0441,0x24441e2442424445,0x3443434441e34424,0x4041b4443434441e,0x4440404443e0441b,0x40403e47b444047b,0x4443e0833ab82284,0x84400042d3df41e0,0x221822182020232,0x335ab30304224202,0x1b0433430303358,0xe07b040045e01b00,0x174df4e64df47b2,0xdf4004441b1b001b,0x3e57df3f2df22d43,0xf52df1e0407df3,0x4d3df43e01b0001b,0x220232c04df4000,0x20202216b2212b22,0xb3359b3303304224,0xe01e433430303356,0x7b7b8b0440004043,0x74df4f64df47b4e0,0x40004441b001b01,0xdf0006b00bf2df2b,0x6b86b8d83df6ba83,0x2b9b06d3dfa23df,0xe026b2120c6b1080,0x9bab6bab9b76b71,0x6b1e0854df00806b,0x8b118226b2280c6b,0x8b21e0226b2e08b0,0x880e0b80b86e08b0,0x828524df1e8a23df,0x38df8abab88ab882,0x6b86bec2df8ab887,0xf81886b6b582df8,0x9c1df0b80ba64df5,0x8b8217f0b80b2288,0xdf874df88b00808b,0x8ab8ab2e80080774,0x81e0c6f7e098f1e0,0x281828181e0ab82b,0x7e03ab58385ab9e0,0xb4e07b7b8b8e098f,0x1b0174df4074df07,0x2b2b11e0401b1b00,0x6b573df1c59b9b51,0xdf083df1c262df6b,0xd1df6be74df6b183,0xe0fe0f1bcf023df8,0xdbf119d3dfad3df1,0xc116b115171233df,0x555e121c3126b111,0x31c2536b551c556b,0x654df1e151151551,0x1da1df1c1c954df1,0x7b974df11c1e11c1,0xac1dfe0f0e0f7b,0xb1b11b14a74df7b1,0x1e3cf2df2e21e146,0xe5df4f74df4441e0,0x5e232401e41e0447,0x2441e2441b4241b4,0xe3443434441e3444,0x441b4041b4431e41,0x444047b1e40443e0,0xc12d98df214e47b,0xdf000684df007337,0xb184df6b383df283,0x323df223df6e5df6,0xc14000bd3df41e0,0xb02102000d6df232,0x42242020221b0221,0x3033573357330330,0x1b1df4e01e433430,0xe07b7b8b04400440,0x4441b01b0447b4,0x83df6b0dc9bec2b4,0xbc97df823df6b6bb,0x2b0cd3df937df6b6,0x7002b2b814df9b,0x71e026b2120c6b10,0x72e036b353dd6b50,0x6b6b1e0a54df0070,0x8b08b2523312320c,0x22e08b08b30032e0,0xf4f2df22e43df200,0xe61e0507df33f57d,0x232d04df61b661b2,0x6303042241e62020,0x64004601e643341e,0xfa44dff43df66606,0xdf067df5f2dfcb6d,0x6e0607dfba2dfb58,0x4dfe04df1e0ed3df,0x7fe0ec6dfdb2dfe4,0x6e07b007b0]) (by decide +kernel)
def n26_d8_6 := decStates xRoots6 wBank 10 7 [0x306c6f2386f5a86f,0x76140f6b58f6088f,0xc31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_6 : LevelN true n26_T 8 n26_d8_6 := n26_g8 (decHints n26_P 323 [0xf6e07ecec712c2c1,0x9fe071711e0fd3d,0x22053df6e07b007b,0x7df33167df6f2df,0x4df1e60e3df65e07,0x1e620202020232f0,0xb667b2e630303030,0x7f2df22153df6e67,0x61e0807df33267df,0x2014df1e64e3df2e,0x301e62020202023,0x602e63e01e630303,0xdb6dfb44dfec1e60,0xe3df35e0fc33fcec,0x35e0fc33fc30006,0x2e30038b0303030,0x5c225c300330033e,0x7e3df25e0fc33fc,0x202020202325c200,0xe02332303030302e,0x98df0c1200220023,0xf673df73370c10cf,0xf1b13df462df884d,0x119e3df31a5f984d,0xc1fc7330c130b0df,0x1373731131e10c10,0xa84df784df12e373,0x3311313b1df2b1df,0xceb6dfc44dfec311,0xbe3df35e0fc33fce,0x35e0fc33fc3000,0x33e02e303030303,0x300330]) (by decide +kernel)
def n26_d8 : List (List Nat) := ((n26_d8_0 ++ (n26_d8_1 ++ n26_d8_2)) ++ ((n26_d8_3 ++ n26_d8_4) ++ (n26_d8_5 ++ n26_d8_6)))
theorem n26_l8 : LevelN true n26_T 8 n26_d8 := (LevelN_append (LevelN_append n26_l8_0 (LevelN_append n26_l8_1 n26_l8_2)) (LevelN_append (LevelN_append n26_l8_3 n26_l8_4) (LevelN_append n26_l8_5 n26_l8_6)))
def n26_x8 := toC16 n26_d8
set_option maxHeartbeats 0 in
theorem n26_len8 : 295 = n26_d8.length := by decide +kernel
def n26_d9_0 := decStates xRoots6 wBank 10 31 [0x75c07f0c47f0285f,0x7e010fe000de000f,0x1fc0c1fc8f1fc201,0x43f86c3f93c3f826,0x147f0d07f0d47f01,0x8fe008be048fe0,0x4521fd721fc041fc,0x7810378163f8203f,0x7f0607f01c7f2407,0x108fe870fe208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l9_0 : LevelN true n26_T 9 n26_d9_0 := levelStep_fast (nl := 295) (nx := n26_x8) (decHints n26_P 2621 [0xf02fe1b551df1b1b,0xccfc1f9a1df33f52,0x1f0ba1df12fea1df,0x2fa3fb2f1e6022ff,0xe6042f43f0aa1df6,0x5e608a1df1b1df01,0x5c0000e7b624f,0xb5e0dd000fc0000c,0x3f661b61b6667b07,0xb1df53f4b1dfc2fb,0xe06b1df72fab1df7,0xe634f60e7b00e7b1,0x5b1dfd2f82f32f1,0x1e7b1e01e61e7b1e,0xe7b1e67b01e7b1e6,0x62df000c51df0001,0xdd000fc0000e7bc,0x61b61b6667b07b5e,0x1e07ecec710c0c16,0x71711e6d4f61e7b,0xe01e60e7b00e7b1e,0x67b01e7b1e61e7b1,0xd51df0001e7b1e,0x9c2df5c1e0441df0,0x1dffc1e008f0c1e0,0x1e7b692dfdd1e02a,0xe6f661b61b6667b0,0x9c1df54f2af0b0df,0x1e06c1dff2f7d1df,0x7b7b07b00e7b063f,0xf45f37f1e67a0df6,0xb00e7b1e03c1dfe4,0xe7b1e01e67b7b07,0x2e7b1e67b7b07b0,0xe7b60e7b1e60e7b,0x1bfdbf026f04bf06,0xb7f6d1df044f49f0,0x6600e7b4d1dfdcf0,0x9f2c1df1b0df07f0,0x5f03f8d1dfac1df8,0xf0e3fd7f64f65f00,0x39f47f24f6694ff4,0xf17f04c1df35ff6f,0xdf05c1df66d6f0f3,0x8f665d1df068fcd1,0xd0df0c3bf1e0660a,0xf0c77f5c2e1df5c0,0x74ffc7f1dfdd6e1d,0xf58fb4fdd5f1dffc,0x1df09bf07b8b891d,0xdf7b7b97f8b00e9,0xdf59f1b01b084f0c,0xbe1df1d0df67fc81,0xd8f8f1df1f1dfe8f,0x8f058fb4f00ee1df,0x6bf09f8b008b0f,0xf95f29f19fa5f22f,0x8b085f7bf0ce1d,0x1df0de1df0087f8b,0x3f8b008b0ae1dfef,0x73f0c5f06c0df002,0xc16e0e3f63fd7f0,0x962df0c0c1acf0c,0xcdd70c1fc70c100,0x91df00c07b8b5c0c,0xb00c17b7b0c8b00f,0x5af0c10b2df11b01,0xf66f07ecec70c10c,0x6fc4f8b008b085,0x8bf7170c1c7f42f0,0x8b8b00c00c0c00,0x8b07ec010018b8b,0xf3f00a7f070078b0,0x40027f40084f46e0,0xc403dd4025c4020c,0x1df6067b60e1b03f,0x7f1b01b7b7b1e60a,0x2df33e02dff5f22f,0xe1be5f1b1e61e0d0,0x1b1e62020232d9f1,0x1e61e1b1e630301e,0xddfcfc67e1b01b60,0xc30cfc5c35cfc0c3,0xcfc3781dffc03fcf,0xc37bcc030fc7b30f,0xfeca92df31b31b3f,0xfcfc3fcfcec36f8c,0xd8f0af86ffcde0df,0x7f3cc72f56fccabf,0x33e9ffc312fcccce,0xcc83fec92fecfcfc,0x3fc3cccc3cceca2f,0x28fcc2e3fc3cc3fc,0xcccc3cc03ff2f96f,0x61df0c0c33cccc33,0xc0c1162df0c0c30,0xc3881df0c035c0c3,0xc37b103017b300c0,0xc1992df31b31b30,0xcf0df70c10c401df,0xaf95fb8f2bf7fc33,0x1ef0df31d2fb5f19,0xfc0c70c30c1362f1,0xc3731131e10c10c1,0xdf337313402df7f,0x5bf001df1fc333ff,0x331133113135fe4f,0x398f003161df00,0xdf0c0003ac2df5c0,0x3007b3000fc03c61,0xec031b31b3037b00,0x33fcec312df701df,0x3fc300057f35e0fc,0xc0030030035e0fc3,0x330033e02e30300f,0x5fc4461df5fc4300,0xc25c45c20c4f52df,0xfc4a81df5040e1b0,0x1bfc1b7b2e67b600,0x901df53fc357227,0x1b1e606c0dfc01df,0x2b01df51e1ba01df,0x1e1b1e627202fc3,0xe62e1bfc1b1e6353,0x15c0c0c5e1b6a8f1,0xdd70c1fc70c10c0c,0x100c0c1b81df0c01,0xb0c10c17b101017b,0xdfa82df0c11b11b1,0x70c412df1e0c1982,0xe8f38f111df7ecec,0xf153f711df1f01df,0xdfc1f11211df311d,0xf0c170c116f71011,0xf1110c2e10c0c199,0x171771ec7ec7032d,0x9f54fbbf411df171,0xf001e1f5f111af18,0xc0005c000891d,0x2e07b1e0dd000fc0,0xf0001b01b1b1e07b,0x1df4af221dfecf79,0xfabf942df642dff0,0x1df3e0f8f2e0632d,0x9afcbf121df1e002,0xc40e1b14fe0222df,0xfc3dd40c25c45c20,0x1dfb21df04dd3fc4,0x7b2e67b60027f4d8,0xdf551df1b921df1b,0x3f42df011df22821,0xb1e60a5febf0aaf3,0x2a21df2e1b921df1,0x1e1b1e62c7f2023,0xe61e1b1e63502df3,0x15c0c0c5e1b647f1,0xa1dffc0c70c10c0c,0x1442dfdd0c70c14,0x7b100c0c1e81df0c,0x1b11b10c17b10101,0xe0c731df0c452df1,0xff21df7ecec70c10,0x1b3fbaf1ecf67f88,0x821df52f1178f46f,0xc10c1322df7170c1,0x171771ec7ec75e10,0xe6f631df231df171,0xe1f7f11331df107f,0x2df5c1e08d0df001,0xc1e0c11df0c1e0cc,0x342dfdd1e05a1dff,0x1b0007b2e07b1e0,0x12dffbff21df001b,0x662df652df111df6,0xf7e0a9f0832df86f,0xdf2bf0cf13f1e0b9,0x1b6e065f0dfe0422,0x12dfb41dfe21df0e,0xcfdaf552dfb11df1,0x51dfc31df242df3,0x651df6421df1c0df,0x8f621df6c3fa51df,0x211df712dfc41df7,0x2dfe7f372df752df,0x1df6bf251dfb9f93,0x41df634f751df602,0x522dfef0dfd41df7,0x2df06f451df941df,0x72df6d4f851df6d2,0xf657f602dfb72df0,0xe41df66cb1dff72d,0x1b694f7a0df951df,0xd40c25c45c20c40e,0xf2cf04dd3fc4fc3d,0xdf67b60084f4591d,0x7b7b1e61a1df6b51,0xdf2246f1b921df1b,0xa32df33852df311,0x5e1b1e6009f351df,0xc4f20232c9f921df,0x2df2e1bfcf1b1e62,0xf1b1e63702df3013,0x1e6a01df2e1b172d,0xf2e1bf41df1b6f4f,0xf0c0c162e1b61be5,0xe0c10c1d01df0cfa,0x9ffcfcdd51812df0,0x1df19f761df13f5e,0xfc9f132f861df112,0xc1a21dfb2f11741d,0x91df0c015c0c50c0,0xb101017b100c0c19,0xe01df11b11b10c17,0xc50c1b61dffc0c7,0x2e10c0c1192df0c1,0x1dffc5232df1110c,0x11dd51551fcdd5a6,0xf961df6cf1b01df5,0xe1d9f1118f139f37,0x122df0571df0001,0x6e07ecec710c0c10,0xfc0000c3e0941df,0x7b2e07b1e0dd00,0xc07171001b01b0,0xdf0ccaf0c0c415fe,0x70c120bf210c4022,0x1b1e6087ff9f0733,0xc4fc30c44e1bfcf,0xc4b91df0c04dd3,0x11b0c1b7b2e67b60,0xb1e621206af2320c,0x1e1b1e637300c3e1,0x1df0c5e1b6d6f1e6,0x1dfdc2e0c5c20c73,0xfb71dffbfdc8cf97,0xd71df9c221df1d0d,0xf9c9cc41df29cc2f,0xf0c5c20c5c5c2233,0x25af0c5c20c2401d,0xe5c2220bf220c29c,0xffc0e5c2492dfdd0,0xf5c5c205c5c2501d,0x7b205c027b9c0276,0xc21b204f771df5c2,0xcc71dfdc5c21b1b5,0xcdce71df9c701dfd,0xdfa71df9c29c9c29,0x29c1b0df0b0dff71,0x25c2729c9c229c9c,0x7042df73fc3716f7,0x11df75c25c2b31df,0x7cbf29f281df0cfe,0x7d41df2782f381df,0x3b61dffc0c72a3f7,0x2727275c5c25c20c,0x73737370c0c32e27,0x25cf75c20723323,0x81df27b207027b7,0xf181df75c21b21b2,0x227727f6f45f481d,0x2dfa71df231df277,0xa2df952df411dfa1,0xdf01e7bb32df28f1,0x1e6e41df60c5f581,0x2df001df181df6cf,0xa7f681df01e7b72,0x2dfda2df01e7b1e6,0xb6b0df7b7b1e6080,0x1af22331df1e63e7,0xf004c32df33a52df,0xb1e62e0469f0491d,0x23218f1e1bf41df1,0xe62020040c25c204,0x4dd3fc3041e1b1,0x2e67b64e1b1e6303,0x3e1b601e61b01b7b,0x2dfb71df88f1e1b0,0xf2a2dfb52df38fb1,0xfb4f0a9f0d32df0a,0x351df8b008b2e058,0x1dfebff1f00251df,0x822dfb8f281df76,0xce61df066f691df,0xcf22df0cc8f5ceaf,0x32df00f9f8b008b5,0x2df0902dfdb2df03,0x3e1dffceb2dfdd59,0xf8b008bfc801dfdd,0xdfb4fc01df00792d,0x4f00581df058f8d0,0x7b7bf81df8b2e06,0x1df7b8bd3f055f00,0x91df391df091df19,0xf75f1b1ba4f01b02,0x99f0c25c20c1e027,0x1df0dc92f3a2dfdc,0xc25c225f5c07bf69,0xf28b008b521df5c5,0x92df0c243f00451d,0x20c0c00c05c20c21,0x1e28b2028b8b0020,0x5c2dd5c0dcc91df0,0x28b008bfc5c5c2,0x17f00681df00e0c2,0x27b7b5c8b20020,0x2a91df27b2e2f05c,0xfbaf20025c21b21b,0xdf711dfd12dfd71d,0xe32df56f4a2dfc52,0x1df62e7b01e7b1e0,0xf381df861df1e675,0xc01e7b1e0922dfb5,0x1e7b1e01e65c2e00,0x1e7b1e6fc2e0dd0,0xb7b07b7b1e65e07b,0xb6d91df6060e7b67,0xdf71221661b1b661,0xf01e7b1e07a2f5a2,0xf6721df00202641d,0xb202021211e6851d,0x7b1e01e62e7b01e7,0xb1e6fc00202dd01e,0xe6000202007b01e7,0x61b6661e7b07b7b1,0xdff71df631df661b,0x6a2dfd52dfbbff12,0xb073f1e0f32df96f,0x51df68b2e08b01e7,0xbf481df961df1e69,0x8b01e7b1e0a22df5,0x1e7b1e01e68b2e0,0xb01e7b1e68b2e08b,0x6b0df07b7b1e62e7,0x661b61b6661e7b]) n26_cfg n26_l8 n26_len8 rfl (by decide +kernel)
def n26_d9 : List (List Nat) := n26_d9_0
theorem n26_l9 : LevelN true n26_T 9 n26_d9 := n26_l9_0
def n26_x9 := toC16 n26_d9
set_option maxHeartbeats 0 in
theorem n26_len9 : 31 = n26_d9.length := by decide +kernel
def n26_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l10_0 : LevelN true n26_T 10 n26_d10_0 := levelStep_fast (nl := 31) (nx := n26_x9) (decHints n26_P 64 [0xf44fa4f94fd4fd2f,0x1ff3f53f37f33f64,0x4f7b22f03f7bc3fc,0x2f72f24f1b1bb3f3,0xfc2f7a0dfa3fd7f3,0x42fe4f7bf4f52ff2,0xf45f4bf1b1b82f7b,0x89f74f7bf1f65fd3,0x3f7b43f1b1bf6f7b,0xbe3f7b62f12f35f6,0x67b1b7bb2f1b1]) n26_cfg n26_l9 n26_len9 rfl (by decide +kernel)
def n26_d10 : List (List Nat) := n26_d10_0
theorem n26_l10 : LevelN true n26_T 10 n26_d10 := n26_l10_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 11 := lowSearch n26_B n26_l10 (by decide +kernel)

def raw : Nat := 4630357109935636458
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n26_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 30) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n26_B n26_L h hlt

end PEqualNP.Outside.V_meta_127448__k13

theorem PEqualNP.Outside.V_meta_127448__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4630357109935636458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4630357109935636458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127448__k13.upper, PEqualNP.Outside.V_meta_127448__k13.lower⟩
