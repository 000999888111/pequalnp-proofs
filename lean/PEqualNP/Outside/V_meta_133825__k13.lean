import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133825__k13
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xff00ff00ff00ff00
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xffffaaaaffffaaaa
def Jh : Nat := 0xcc00cc00cc00cc00
def Ji : Nat := 0xfffffffff0f0f0f0
def Jj : Nat := 0x0c0c0c0c0c0c0c0c
def Jk : Nat := 3435973836
def Jl : Nat := 0xffffff00ffffff00
def Jm : Nat := 4278255360
def Jn : Nat := 0x0f000f000f000f00
def Jo : Nat := 0xcccccc00cccccc00
def Jp : Nat := 0xf300f300f300f300
def Jq : Nat := 0xff00ff0033003300
def Jr : Nat := 0xff000000ff000000
def Js : Nat := 0x3300330033003300
def Jt : Nat := 0x00cc00cc00cc00cc
def Ju : Nat := 0x33ff22aa33ff22aa
def Jv : Nat := 0xfcfcfcfcfcfcfcfc
def Jw : Nat := 0x0000f0f00000f0f0
def Jx : Nat := 0x00f0f0f000f0f0f0
def Jy : Nat := 0xffffcc00ffffcc00
def Jz : Nat := 0xfff0fff0fff0fff0
def JA : Nat := 0xffffffffff00ff00
def JB : Nat := 3422604288
def JC : Nat := 0x0000ff000000ff00
def JD : Nat := 0x0c000c000c000c00
def JE : Nat := 0xeeaaeeaaeeaaeeaa
def JF : Nat := 0xf0f0f0f0fcfcfcfc
def JG : Nat := 0xffffffff0c0c0c0c
def JH : Nat := 0x00ff000000ff0000
def JI : Nat := 0x00f000f000f000f0
def JJ : Nat := 0xff00ff00ffccffcc
def JK : Nat := 0xff0cff0cff0cff0c
def JL : Nat := 0x00ff00aa00ff00aa
def JM : Nat := 0xfcf0fcf0fcf0fcf0
def JN : Nat := 0xffffffffcc00cc00
def JO : Nat := 202116108
def JP : Nat := 0xffffffffcccccccc
def JQ : Nat := 0xf0f0f0f0fcf0fcf0
def JR : Nat := 0xffccffccffccffcc
def JS : Nat := 0xffffffff0c000c00
def JT : Nat := 0x3030303030303030
def JU : Nat := 0x5050505050505050
def JV : Nat := 0xc0ccc0ccc0ccc0cc
def JW : Nat := 0xcccccccc00cc00cc
def JX : Nat := 0xf000f000f000f000
def JY : Nat := 0x333322aa333322aa
def JZ : Nat := 0x5500550055005500
def J0 : Nat := 4294945450
def J1 : Nat := 4294967040
def J2 : Nat := 0x0f0f0a0a0f0f0a0a
def J3 : Nat := 0x0f0f0f000f0f0f00
def J4 : Nat := 0x33ff000033ff0000
def J5 : Nat := 0xf0f0f0f0fff0fff0
def J6 : Nat := 0xf0fcf0fcf0fcf0fc
def J7 : Nat := 0xfffff0f0fffff0f0
def J8 : Nat := 0xffffffff00cc00cc
def J9 : Nat := 0xffffffff0f000f00
def Ka : Nat := 0xffffffffffff0000
def Kb : Nat := 251662080
def Kc : Nat := 0x3333000033330000
def Kd : Nat := 0x5555000055550000
def Ke : Nat := 0xbbaabbaabbaabbaa
def Kf : Nat := 0xddccddccddccddcc
def Kg : Nat := 0xf0f00000f0f00000
def Kh : Nat := 0xff0f0000ff0f0000
def Ki : Nat := 0xffaaffaaffaaffaa
def Kj : Nat := 0x0000cccc0000cccc
def Kk : Nat := 0xaaff0000aaff0000
def Kl : Nat := 0xccff0000ccff0000
def Km : Nat := 0xfcfcfcf0fcfcfcf0
def Kn : Nat := 0xffffffffcccccc00
def Ko : Nat := 0x0c0c0c0cff0cff0c
def Kp : Nat := 0x0f000f00cfcccfcc
def Kq : Nat := 0x33cc33cc33cc33cc
def Kr : Nat := 0xf3f3f300f3f3f300
def Ks : Nat := 0xff00aa00ff00aa00
def Kt : Nat := 0xff33ffaaff33ffaa
def Ku : Nat := 0xffffccccffffcccc
def Kv : Nat := 0xffffff0033333300
def Kw : Nat := 0xa0f0a0f0a0f0a0f0
def Kx : Nat := 0xaaaaaaaaaeaeaeae
def Ky : Nat := 0xaaaaaaaaeeaaeeaa
def Kz : Nat := 0xaeaaaeaaaeaaaeaa
def KA : Nat := 0xc0f0c0f0c0f0c0f0
def KB : Nat := 0xccc0ccc0ccc0ccc0
def KC : Nat := 0xcccccccccc00cc00
def KD : Nat := 0xf3f0f3f0f3f0f3f0
def KE : Nat := 0xff00ff00f300f300
def KF : Nat := 0xffff0000ffffcc00
def KG : Nat := 0xffff0c00ffff0c00
def KH : Nat := 0xffffffff33003300
def KI : Nat := 4291624908
def KJ : Nat := 0x00ff00cc00ff00cc
def KK : Nat := 0x0f0c0f0c0f0c0f0c
def KL : Nat := 0x3333330033333300
def KM : Nat := 0xcccc8888cccc8888
def KN : Nat := 0xeeeeeeeeeeeeeeee
def KO : Nat := 0xfc00fc00fc00fc00
def KP : Nat := 0xff00cc00ff00cc00
def KQ : Nat := 0xff00ff00ff0cff0c
def KR : Nat := 52428
def KS : Nat := 13369548
def KT : Nat := 3435973632
def KU : Nat := 4293984240
def KV : Nat := 0x00000c0c00000c0c
def KW : Nat := 0x000c000c000c000c
def KX : Nat := 0x0c0c0c000c0c0c00
def KY : Nat := 0x0f0f0f0f0f000f00
def KZ : Nat := 0x8888888888888888
def K0 : Nat := 0xccccc0c0ccccc0c0
def K1 : Nat := 0xcccccccccccc0000
def K2 : Nat := 0xf0f0f0f0fcfcfcf0
def K3 : Nat := 0xf30cf30cf30cf30c
def K4 : Nat := 0xf3f3a2a2f3f3a2a2
def K5 : Nat := 0xff00ff0033cc33cc
def K6 : Nat := 0xff00ff00cc00cc00
def K7 : Nat := 0xffaf0000ffaf0000
def K8 : Nat := 0xffcf0000ffcf0000
def K9 : Nat := 0xffff3300ffff3300
def Qa : Nat := 0xffffaaaa33332222
def Qb : Nat := 0xffffffff0c0c0c00
def Qc : Nat := 0xfffffffffcf0fcf0
def Qd : Nat := 4294954188
def Qe : Nat := 0x0030003000300030
def Qf : Nat := 0x0030f0f00030f0f0
def Qg : Nat := 0x0050005000500050
def Qh : Nat := 0x0050f0f00050f0f0
def Qi : Nat := 0x0f0f0c0c0f0f0c0c
def Qj : Nat := 0x2232223222322232
def Qk : Nat := 0x4454445444544454
def Ql : Nat := 0x5454545454545454
def Qm : Nat := 0xaafaaafaaafaaafa
def Qn : Nat := 0xafaf0000afaf0000
def Qo : Nat := 0xccfcccfcccfcccfc
def Qp : Nat := 0xcfcf0000cfcf0000
def Qq : Nat := 0xf000f500f000f500
def Qr : Nat := 0xf0a0f0a0f0a0f0a0
def Qs : Nat := 0xf0c0f0c0f0c0f0c0
def Qt : Nat := 0xf0f0f0f030f030f0
def Qu : Nat := 0xf0ffa0aaf0ffa0aa
def Qv : Nat := 0xf3f3f3f3f300f300
def Qw : Nat := 0xf3ffa2aaf3ffa2aa
def Qx : Nat := 0xf3fff3ff00000000
def Qy : Nat := 0xfafafafafafafafa
def Qz : Nat := 0xff00ff0000005500
def QA : Nat := 0xff33ff00ff33ff00
def QB : Nat := 0xfff0fff033303330
def QC : Nat := 0xffffaaaa00ff00aa
def QD : Nat := 0xffffaaaa33ff22aa
def QE : Nat := 0xffffaaaaf3f3a2a2
def QF : Nat := 0xffffeeaaffffeeaa
def QG : Nat := 0xfffffffff0fcf0fc
def QH : Nat := 252448524
def QI : Nat := 252643850
def QJ : Nat := 252645120
def QK : Nat := 855651072
def QL : Nat := 858989226
def QN : Nat := 872358570
def QO : Nat := 3234644172
def QP : Nat := 4076925696
def QQ : Nat := 4092850938
def QR : Nat := 4093637370
def QS : Nat := 4244438268
def QT : Nat := 4279041804
def QU : Nat := 4294963440
def QV : Nat := 0x0000fcfc0000fcfc
def QW : Nat := 0x00aa00aa00aa00aa
def QX : Nat := 0x00f0000000f00000
def QY : Nat := 0x00fc00fc00fc00fc
def QZ : Nat := 0x00ff00f000ff00f0
def Q0 : Nat := 0x00ff00ff00ff0000
def Q1 : Nat := 0x0300030003000300
def Q2 : Nat := 0x0303020a0303020a
def Q3 : Nat := 0x030f020a030f020a
def Q4 : Nat := 0x0a0a0a0a0a0a0a0a
def Q5 : Nat := 0x0c0c0c0c000c000c
def Q6 : Nat := 0x0f000f0003000300
def Q7 : Nat := 0x0f000f000f0c0f0c
def Q8 : Nat := 0x0f0f0f0f0303020a
def Q9 : Nat := 0x0f0f0f0f030f020a
def Va : Nat := 0x0f0f0f0f0c0c0c0c
def Vb : Nat := 0x0f0f0f0f0f0f0000
def Vc : Nat := 0x0fff00000fff0000
def Vd : Nat := 0x3310331033103310
def Ve : Nat := 0x3330333033303330
def Vf : Nat := 0x3333333333003300
def Vg : Nat := 0x5510551055105510
def Vh : Nat := 0xa0a0f0f0a0a0f0f0
def Vi : Nat := 0xa0f0f0f0a0f0f0f0
def Vj : Nat := 0xaa00aa00aa00aa00
def Vk : Nat := 0xaa22aa22aa22aa22
def Vl : Nat := 0xaaaaffaaaaaaffaa
def Vm : Nat := 0xbabababababababa
def Vn : Nat := 0xc0c0c0c0c0c0cccc
def Vo : Nat := 0xc0c0c0ccc0c0c0cc
def Vp : Nat := 0xc0c0f0f0c0c0f0f0
def Vq : Nat := 0xc0f0f0f0c0f0f0f0
def Vr : Nat := 0xcc00cc00cc00cccc
def Vs : Nat := 0xcc00cc0ccc00cc0c
def Vt : Nat := 0xcc00dd00cc00dd00
def Vu : Nat := 0xcc44cc44cc44cc44
def Vv : Nat := 0xcccc00cccccc00cc
def Vw : Nat := 0xcccccccc000000cc
def Vx : Nat := 0xcccccccc00000c0c
def Vy : Nat := 0xccccccccffccffcc
def Vz : Nat := 0xccccffccccccffcc
def VA : Nat := 0xcfcccfcccfcccfcc
def VB : Nat := 0xdcdcdcdcdcdcdcdc
def VC : Nat := 0xf000f0f0f000f0f0
def VD : Nat := 0xf0f0f0f0fffcfffc
def VE : Nat := 0xf0f0f0f0fffffafa
def VF : Nat := 0xf0f0f0f0fffffff0
def VG : Nat := 0xf0f0fff0f0f0fff0
def VH : Nat := 0xf0fff0fff0fff0f0
def VI : Nat := 0xf3f3f2faf3f3f2fa
def VJ : Nat := 0xf3ff0000f3ff0000
def VK : Nat := 0xf3fff2faf3fff2fa
def VL : Nat := 0xfcfcfcfcfcfcf0f0
def VM : Nat := 0xff00ff00f000f500
def VN : Nat := 0xff00ff00ff00ffcc
def VO : Nat := 0xff00ff0cff00ff0c
def VP : Nat := 0xff30ff30ff30ff30
def VQ : Nat := 0xff50ff50ff50ff50
def VR : Nat := 0xff55ff00ff55ff00
def VS : Nat := 0xffaaaaaaffaaaaaa
def VT : Nat := 0xffccccccffcccccc
def VU : Nat := 0xfff0f0f0fff0f0f0
def VV : Nat := 0xfff0fff0f3f0f3f0
def VW : Nat := 0xffff000033ff0000
def VX : Nat := 0xffff0000ffffcccc
def VY : Nat := 0xffff0000ffffff00
def VZ : Nat := 0xffff00f0ffff00f0
def V0 : Nat := 0xffff0c0cffff0c0c
def V1 : Nat := 0xffff0f00ffff0f00
def V2 : Nat := 0xffff5500ffff5500
def V3 : Nat := 0xfffff300fffff300
def V4 : Nat := 0xffffff00ffff3300
def V5 : Nat := 0xffffffff0000ff00
def V6 : Nat := 0xffffffff00ff00f0
def V7 : Nat := 0xffffffff0f0c0f0c
def V8 : Nat := 0xffffffff0f0f0a0a
def V9 : Nat := 0xffffffff0f0f0f00
def Xa : Nat := 0xffffffff333322aa
def Xb : Nat := 0xffffffff33ff22aa
def Xc : Nat := 0xffffffffccccc0c0
def Xd : Nat := 0xfffffffff300f300
def Xe : Nat := 0xfffffffffcfcfcf0

def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[Q4,JU,Jc],[Jj,JT,Je],[0x2a2a2a2a2a2a2a2a,Jc,Jb],[0x3232323232323232,Je,Jb],[0x4c4c4c4c4c4c4c4c,Je,Jb],[Ql,Jc,Jb],[KZ,KN,Jb],[0xa8a8a8a8a8a8a8a8,Jc,Jb],[Je,0xb0b0b0b0b0b0b0b0,Jc],[Je,0xc8c8c8c8c8c8c8c8,Jb],[Je,Jc,0xd0d0d0d0d0d0d0d0],[Je,Jc,0xf2f2f2f2f2f2f2f2],[Je,Jc,0xf4f4f4f4f4f4f4f4],[Je,0xecececececececec,Jb],[Jc,0xeaeaeaeaeaeaeaea,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[Q4,Je,Jc,Jb],[Jj,Je,Jc,Jb],[0x2222222222222222,Je,Jc,Jb],[JT,Je,Jc,Jb],[0x4444444444444444,Je,Jc,Jb],[JU,Je,Jc,Jb],[KZ,Je,Jc,Jb],[0xa0a0a0a0a0a0a0a0,Je,Jc,Jb],[Je,0xc0c0c0c0c0c0c0c0,Jc,Jb],[Je,Jc,KN,Jb],[Je,Jc,Jb,Qy],[Je,Jc,Jb,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0x52b2081b1a0b104b,1732846395]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Je,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0410b860a753921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0x0ad80ad80ad80ad8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(13107,5,[0,3,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1]]
def s1_d_5 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [1]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_5 : 1 = s1_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 0x8e8e8e8e8e8e8e8e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[Je,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[Je,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x8efe8efe8efe8efe
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(65280,4,[0,1,2],false),(13107,3,[0,2,3],false),(21845,3,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,15],[0,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,32768]
def s4_QM : List Nat := [1,256,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[3,4,5,0,1,2,6,7,8,9,10,11]]
def s4_d_2 : List (List Nat) := [[Je,VB,JX],[Vm,Jc,JX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[JT,Je,Jc,JX],[JU,Je,Jc,JX],[Je,Jc,JX,Qy],[Je,Jc,JX,Jv],[Je,Jc,Jb,0xfa00fa00fa00fa00],[Je,Jc,Jb,KO],[Je,VB,Jb,Ja],[Vm,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 5 [65554]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 8 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[JT,Je,Jc,Jb,Ja],[JU,Je,Jc,Jb,Ja],[Je,Jc,KN,Jb,Ja],[Je,Jc,JX,Jb],[Je,Jc,Jb,Qy,Ja],[Je,Jc,Jb,Jv,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 8) (nx := s4_x_3) (decHints s4_P 16 [0x6723061215904a0b,8]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 6 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 6) (nx := s4_x_4) (decHints s4_P 13 [0x0006308531745249]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0xacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[Je,Jc,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x88eff0e088eff0e0
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1431655765,6,[2,1,4,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (4042260480,4,[0,1,3],false) := mkSlice (w := 20) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (5570645,3,[1,4,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_8 : SliceProp true s6_R s6_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_9 : SliceProp true s6_R s6_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(1431655765,6,[2,1,4,3],false),(4042322160,6,[0,1,3,4],false),(286331153,5,[2,3,4],false),(4042260480,4,[0,1,3],false),(3342387,3,[0,4,2],false),(5570645,3,[1,4,2],false),(808464432,3,[0,3,4],false),(1347440720,3,[1,3,4],false),(2852170240,3,[1,2,4],false),(3422604288,3,[0,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,s6_s_3,s6_s_4,s6_s_5,s6_s_6,s6_s_7,s6_s_8,s6_s_9,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(9,[]),(2,[]),(5,[]),(8,[]),(4,[]),(2,[(3,1,2)]),(1,[(0,2,3)]),(2,[(2,0,2)]),(1,[]),(2,[(2,0,1)]),(6,[]),(2,[(0,0,2)]),(7,[]),(2,[(2,0,1),(3,3,2)]),(1,[(3,1,2)]),(1,[(1,1,2),(0,4,3)]),(1,[(3,0,2)]),(1,[(1,0,2),(0,4,3)]),(1,[(3,1,2),(0,2,3)]),(2,[(0,1,2)]),(1,[(3,0,2),(0,2,3)]),(1,[(3,1,2),(1,4,0)]),(1,[(3,0,2),(1,4,1)]),(1,[(0,2,3),(3,1,2),(1,5,0)]),(1,[(1,1,2),(0,2,3)]),(1,[(1,1,2)]),(2,[(1,1,2)]),(1,[(0,2,3),(3,0,2),(1,5,1)]),(1,[(1,0,2),(0,2,3)]),(1,[(1,0,2)]),(2,[(0,0,1)]),(2,[(0,1,2),(3,3,0)]),(0,[(2,0,3),(1,4,2)]),(2,[(2,1,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,6,7,12,13,14,15,16,17,18,19,21,22,23,27,31],[0,1,2,3,4,8,9,10,11,20,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,128,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608,134217728,2147483648]
def s6_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,1048576,16777216,33554432,67108864,268435456,536870912,1073741824]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 35 35 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,3,4,2,5,6,7,10,20,8,11,13,9,27,35],[36,39,49,50,15,17,31,38,45,46,12,14,34,37,40,41],[42,43,44,47,61,72,84,48,64,65,103,26,51,54,59,62],[73,74,78,89,93,100,129,16,18,22,23,30,32,66,75,76],[77,88,91,92,94,96,98,107,112,136,139,140,141,142,19,21],[52,53,60,63,67,68,70,71,79,81,82,85,87,95,97,99],[102,105,106,108,109,110,114,118,119,120,128,130,134,135,138,145],[146,147,148,149,24,25,28,29,55,56,57,58,69,80,83,86],[90,101,104,111,113,115,116,117,121,122,123,124,125,126,127,131],[132,133,137,143,144,150,33,151,152,153,154,155,156,157,158,159],[160,161,162]]
def s6_d_4 : List (List Nat) := [[Jw,Qj,Je,Ja,Jd],[Jw,JT,Je,Kl,Ja],[Jw,Vd,Je,Ja,Jd],[Jw,Qk,Jc,Ja,Jd],[Jw,JU,Kk,Jc,Ja],[Jw,Vg,Jc,Ja,Jd],[Qf,Je,Jc,Ja,K8],[Qh,Je,Jc,Ja,K7],[Jx,0x2232323222323232,Je,Ja,Jd],[Jx,0x4454545444545454,Jc,Ja,Jd],[Jx,Je,Qn,Jc,Ja],[Jx,Je,Jc,Qp,Ja],[Jx,Je,Jc,Ja,K7],[Jx,Je,Jc,Ja,K8],[Qj,Je,Jb,Jr,Jd],[Qk,Jc,Jb,Jr,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 3 [2482716491]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 16 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jw,Qe,Je,Jc,Ja,Jd],[Jw,Qg,Je,Jc,Ja,Jd],[Jw,JI,Je,Jc,Ja,Kh],[Jw,JT,Js,Je,Ja,Jd],[Jw,JU,JZ,Jc,Ja,Jd],[Jw,Kw,Je,Jc,Ja,Jd],[Jw,Je,Qm,Jc,Ja,Jd],[Jw,Je,Kk,Jc,Jb,Ja],[Jw,Je,KA,Jc,Ja,Jd],[Jw,Je,Jc,Qo,Ja,Jd],[Jw,Je,Jc,Kl,Jb,Ja],[Jw,Je,Jc,Ja,VP,Jd],[Jw,Je,Jc,Ja,VQ,Jd],[Jw,Je,Kf,Jb,Ja,Jd],[Jw,Ke,Jc,Jb,Ja,Jd],[Qe,Je,Jc,Jb,Jr,Jd],[0x0030303000303030,Jx,Je,Jc,Ja,Jd],[Qf,Je,Jc,Jb,Ja,Jd],[Qf,Je,Jc,Ja,Jd],[Qg,Je,Jc,Jb,Jr,Jd],[0x0050505000505050,Jx,Je,Jc,Ja,Jd],[Qh,Je,Jc,Jb,Ja,Jd],[Qh,Je,Jc,Ja,Jd],[QX,Jx,Je,Jc,Ja,Jd],[JI,Jx,Je,Jc,Jr,Jd],[JI,Jx,Je,Jc,Ja,Kh],[JI,Jx,Je,Jc,Ja,Jd],[Jx,JH,Je,Jc,Ja,Jd],[Jx,JT,Je,Jc,Ja,Jd],[Jx,Kc,Je,Jc,Ja,Jd],[Jx,JU,Je,Jc,Ja,Jd],[Jx,Kd,Je,Jc,Ja,Jd],[Jx,Je,0xaafafafaaafafafa,Jc,Ja,Jd],[Jx,Je,Jc,0xccfcfcfcccfcfcfc,Ja,Jd],[Jx,Je,Jc,Jr,Ja,Kh],[Jx,Je,Jc,Ja,Kh],[Jx,Je,Jc,Ja,Kh,Jd],[Jx,Je,Jc,Ja,Jd],[JH,Kw,Je,Jc,Jb,Jd],[JH,Je,KA,Jc,Jb,Jd],[JH,Je,Jc,Qr,Jb,Jd],[JH,Je,Jc,Qs,Jb,Jd],[JH,Je,Kf,Jb,Jd],[JH,Ke,Jc,Jb,Jd],[0x00ffff0000ffff00,Je,Jc,Jb,Ja],[0x0f3f00000f3f0000,Je,Jc,Jb,Ja,Jd],[0x0f5f00000f5f0000,Je,Jc,Jb,Ja,Jd],[Qj,Je,Jb,Ja,Jd],[0x3000f0f03000f0f0,Je,Jc,Jb,Ja,Jd],[JT,Js,Je,Jb,Jr,Jd],[JT,Je,Kl,Jb,Ja,Jd],[0x3300f3f03300f3f0,Je,Jc,Jb,Ja,Jd],[Vd,Je,Jb,Ja,Jd],[Kc,Je,Qs,Jb,Ja,Jd],[Kc,Je,Jb,Jr,JR,Jd],[0x3f0f00003f0f0000,Je,Jc,Jb,Ja,Jd],[Qk,Jc,Jb,Ja,Jd],[0x5000f0f05000f0f0,Je,Jc,Jb,Ja,Jd],[JU,JZ,Jc,Jb,Jr,Jd],[JU,Kk,Jc,Jb,Ja,Jd],[0x5500f5f05500f5f0,Je,Jc,Jb,Ja,Jd],[Vg,Jc,Jb,Ja,Jd],[Kd,Jc,Qr,Jb,Ja,Jd],[Kd,Jc,Jb,Jr,Ki,Jd],[0x5f0f00005f0f0000,Je,Jc,Jb,Ja,Jd],[0xa0f00000a0f00000,Je,Jc,Jb,Ja,Jd],[0xa0f0a0a0a0f0a0a0,Je,Jc,Jb,Ja,Jd],[Kw,Je,Jc,Jb,Jr,Jd],[Kw,Je,Kf,Jb,Ja,Jd],[Vi,Je,Jc,Jb,Ja,Jd],[Vi,Je,Jc,Ja,Jd],[Je,0xaafa0000aafa0000,Jc,Jb,Ja,Jd],[Je,Qm,Jc,Jb,Jr,Jd],[Je,Kk,Jc,Kg,Jb,Ja],[Je,Kk,Kf,Jb,Ja,Jd],[Je,Qn,Jc,Jb,Jr,Ja],[Je,0xafff0000afff0000,Jc,Jb,Ja,Jd],[Je,0xc0f00000c0f00000,Jc,Jb,Ja,Jd],[Je,0xc0f0c0c0c0f0c0c0,Jc,Jb,Ja,Jd],[Je,KA,Jc,Jb,Jr,Jd],[Je,Vq,Jc,Jb,Ja,Jd],[Je,Vq,Jc,Ja,Jd],[Je,Jc,0xccfc0000ccfc0000,Jb,Ja,Jd],[Je,Jc,Qo,Jb,Jr,Jd],[Je,Jc,Kl,Kg,Jb,Ja],[Je,Jc,Qp,Jb,Jr,Ja],[Je,Jc,0xcfff0000cfff0000,Jb,Ja,Jd],[Je,Jc,0xf030f000f030f000,Jb,Ja,Jd],[Je,Jc,0xf050f000f050f000,Jb,Ja,Jd],[Je,Jc,0xf0a0f0f0f0a0f0f0,Jb,Ja,Jd],[Je,Jc,0xf0c0f0f0f0c0f0f0,Jb,Ja,Jd],[Je,Jc,Jb,0xf333f000f333f000,Ja,Jd],[Je,Jc,Jb,0xf555f000f555f000,Ja,Jd],[Je,Jc,Jb,Jr,QA,Jd],[Je,Jc,Jb,Jr,VR,Jd],[Je,Jc,Jb,Ja,0xff300000ff300000,Jd],[Je,Jc,Jb,Ja,0xff500000ff500000,Jd],[Je,Jc,Jb,Ja,K7],[Je,Jc,Jb,Ja,K7,Jd],[Je,Jc,Jb,Ja,K8],[Je,Jc,Jb,Ja,K8,Jd],[Je,Kl,Jb,Ja,JR,Jd],[Je,0xdcccdcccdcccdccc,Jb,Ja,Jd],[Je,0xddccccccddcccccc,Jb,Ja,Jd],[Je,Kf,Kg,Jb,Ja,Jd],[Je,Kf,Jb,Jr,Jd],[Je,Kf,Jb,Ja,Jd,V2],[Kk,Jc,Jb,Ja,Ki,Jd],[0xbaaabaaabaaabaaa,Jc,Jb,Ja,Jd],[0xbbaaaaaabbaaaaaa,Jc,Jb,Ja,Jd],[Ke,KA,Jc,Jb,Ja,Jd],[Ke,Jc,Kl,Jb,Ja,Jd],[Ke,Jc,Kg,Jb,Ja,Jd],[Ke,Jc,Jb,Jr,Jd],[Ke,Jc,Jb,Ja,Jd,K9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 16) (nx := s6_x_4) (decHints s6_P 107 [0x4b26ba05ba710f1d,0x021212c03c5bcb6b,0xc0c3f04ccdcc0a3f,0xb04eb0470705cdd8,0x7b4bfd277c6c10fd,0xc1b31b315b31f0b1,0x6b41f1b18bcbed22,0x7b41f023c0b10b13,0xddeb18b31f0db121,0xf212cd54ccddd25c,0x00006293f21262b3]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 115 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[Jw,JI,Je,Jc,Ja,Jd],[Jw,JT,Je,Jc,Ja,Jd],[Jw,Js,Je,Jc,Jb,Ja,Jd],[Jw,JU,Je,Jc,Ja,Jd],[Jw,JZ,Je,Jc,Jb,Ja,Jd],[Jw,Je,Jc,Jb,Ja,Ki,Jd],[Jw,Je,Jc,Jb,Ja,JR,Jd],[JC,JH,Je,Jc,Jb,Ja],[Qe,Je,Jc,Jb,Ja,Jd],[0x0033000000330000,Je,Jc,Jb,Ja,Jd],[Qg,Je,Jc,Jb,Ja,Jd],[0x0055000000550000,Je,Jc,Jb,Ja,Jd],[QX,Je,Jc,Jb,Ja,Jd],[JI,JH,Je,Jc,Jb,Jd],[JI,Je,Jc,JX,Ja,Jd],[JI,Je,Jc,Jb,Jr,Ja,Jd],[JI,Je,Jc,Jb,Jr,Jd],[JI,Je,Jc,Jb,Ja,Kh],[JI,Je,Jc,Jb,Ja,Kh,Jd],[JI,Je,Jc,Jb,Ja,VZ],[Jx,Je,Jc,Jb,Jr,Ja,Jd],[Jx,Je,Jc,Jb,Ja,Jd],[Jx,Je,Jc,Jr,Ja,Jd],[Jx,Je,Jc,Ja,Jd],[JH,Js,Je,Jc,Jb,Jd],[JH,JZ,Je,Jc,Jb,Jd],[JH,Je,Jc,JX,Jb,Ja,Jd],[JH,Je,Jc,JX,Jb,Jd],[JH,Je,Jc,VC,Jb,Ja,Jd],[JH,Je,Jc,Jb,Jr,Ja],[JH,Je,Jc,Jb,Jr,Ja,Jd],[JH,Je,Jc,Jb,Ja,Jd],[JH,Je,Jc,Jb,Ki,Jd],[JH,Je,Jc,Jb,JR,Jd],[JL,Je,Jc,Jb,Ja,Jd],[KJ,Je,Jc,Jb,Ja,Jd],[Vc,Je,Jc,JX,Jb,Ja,Jd],[Vc,Je,Jc,Jb,Ja,Jd],[0x3000300030003000,Je,Jc,Jb,Ja,Jd],[0x3030000030300000,Je,Jc,Jb,Ja,Jd],[JT,Js,Je,Jb,Ja,Jd],[JT,Kc,Je,Jb,Ja,Jd],[JT,Je,Jc,Jb,Jr,Ja,Jd],[0x3300000033000000,Je,Jc,Jb,Ja,Jd],[Js,Je,KA,Jc,Jb,Ja,Jd],[Js,Je,Jc,Kl,Jb,Ja,Jd],[Js,Je,Jc,Kg,Jb,Ja,Jd],[Js,Je,Jc,Jb,Jr,Jd],[Js,Je,Jc,Jb,Ja,Jd,K9],[Js,Je,Jb,Ja,JR,Jd],[Js,Ke,Jc,Jb,Ja,Jd],[Kc,Je,Vp,Jc,Jb,Ja,Jd],[Kc,Je,Jc,JX,Jb,Ja,Jd],[Kc,Je,Jc,Jb,Jr,Ja,Jd],[Kc,Je,Jb,Ja,JR,Jd],[KL,Je,Jc,Jb,Ja,Jd],[0x5000500050005000,Je,Jc,Jb,Ja,Jd],[0x5050000050500000,Je,Jc,Jb,Ja,Jd],[JU,JZ,Jc,Jb,Ja,Jd],[JU,Kd,Jc,Jb,Ja,Jd],[JU,Je,Jc,Jb,Jr,Ja,Jd],[0x5500000055000000,Je,Jc,Jb,Ja,Jd],[JZ,Kw,Je,Jc,Jb,Ja,Jd],[JZ,Je,Kk,Jc,Jb,Ja,Jd],[JZ,Je,Jc,Kg,Jb,Ja,Jd],[JZ,Je,Jc,Jb,Jr,Jd],[JZ,Je,Jc,Jb,Ja,Jd,V2],[JZ,Je,Kf,Jb,Ja,Jd],[JZ,Jc,Jb,Ja,Ki,Jd],[Kd,Vh,Je,Jc,Jb,Ja,Jd],[Kd,Je,Jc,JX,Jb,Ja,Jd],[Kd,Je,Jc,Jb,Jr,Ja,Jd],[Kd,Jc,Jb,Ja,Ki,Jd],[0x5555550055555500,Je,Jc,Jb,Ja,Jd],[Vh,Je,Jc,Jb,Ja,Jd],[Kw,Je,Jc,Jb,Ja,Jd],[0xaa00ff00aa00ff00,Je,Jc,Jb,Ja,Jd],[Je,0xaaaafafaaaaafafa,Jc,Jb,Ja,Jd],[Je,Vl,Jc,Jb,Ja,Jd],[Je,Qm,Jc,Jb,Ja,Jd],[Je,Kk,Jc,Jb,Ja,Jd],[Je,0xaaffaaaaaaffaaaa,Jc,Jb,Ja,Jd],[Je,0xaf00af00af00af00,Jc,Jb,Ja,Jd],[Je,Qn,Jc,Jb,Ja,Jd],[Je,Vp,Jc,Jb,Ja,Jd],[Je,KA,Jc,Jb,Ja,Jd],[Je,0xcc00ff00cc00ff00,Jc,Jb,Ja,Jd],[Je,Jc,0xccccfcfcccccfcfc,Jb,Ja,Jd],[Je,Jc,Vz,Jb,Ja,Jd],[Je,Jc,Qo,Jb,Ja,Jd],[Je,Jc,Kl,Jb,Ja,Jd],[Je,Jc,0xccffccccccffcccc,Jb,Ja,Jd],[Je,Jc,0xcf00cf00cf00cf00,Jb,Ja,Jd],[Je,Jc,Qp,Jb,Ja,Jd],[Je,Jc,0xf0000000f0000000,Jb,Ja,Jd],[Je,Jc,JX,Jb,Jr,Jd],[Je,Jc,VC,Jb,Ja,Jd],[Je,Jc,Qr,Jb,Ja,Jd],[Je,Jc,Qs,Jb,Ja,Jd],[Je,Jc,Kg,Jb,Ja,Ki,Jd],[Je,Jc,Kg,Jb,Ja,JR,Jd],[Je,Jc,Jb,0xfaaafaaafaaafaaa,Ja,Jd],[Je,Jc,Jb,0xfcccfcccfcccfccc,Ja,Jd],[Je,Jc,Jb,Jr,Ja,Jd],[Je,Jc,Jb,Jr,Ja,Jl],[Je,Jc,Jb,Jr,Ki,Jd],[Je,Jc,Jb,Jr,JR,Jd],[Je,Jc,Jb,0xff000f00ff000f00,Ja,Jd],[Je,Jc,Jb,Ks,Ja,Jd],[Je,Jc,Jb,KP,Ja,Jd],[Je,Jc,Jb,Ja,0xff00fff0ff00fff0,Jd],[Je,Jc,Jb,Ja,Kh],[Je,Jc,Jb,Ja,Kh,Jd],[Je,Jc,Jb,Ja,VP,Jd],[Je,Jc,Jb,Ja,QA,Jd],[Je,Jc,Jb,Ja,VQ,Jd],[Je,Jc,Jb,Ja,VR,Jd],[Je,Jc,Jb,Ja,0xffaa0000ffaa0000,Jd],[Je,Jc,Jb,Ja,VS,Jd],[Je,Jc,Jb,Ja,0xffcc0000ffcc0000,Jd],[Je,Jc,Jb,Ja,VT,Jd],[Je,Jc,Jb,Ja,VZ],[Je,Jc,Jr,Ja,VU,Jd],[Je,Vz,Jb,Ja,Jd],[Je,Kf,Jb,Ja,Jd],[Vl,Jc,Jb,Ja,Jd],[Ke,Jc,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 115) (nx := s6_x_5) (decHints s6_P 1099 [0x7c5b4c02ac9c0a5f,0x0b4beb0a0b042c4b,0x6c0a7b2144f0cba0,0x1b05b8ca0404cbdb,0x3c0acc2322f06ba0,0x1415b02121436b5c,0x158302d1f14b0515,0x8b4b0d1813f23f30,0x5f1012835115f013,0x0132d5b00f3855f6,0x101307101312105f,0x0f1729c701201010,0x1303d7028bc2f2dc,0x32c79c01071f7107,0x473d202701070101,0x281f05ec02705143,0x04d5214f73d079c0,0x01da1fd3f91f10f5,0x0fb1fc1f0704f29c,0x614d02dc0520f021,0x132631606d17d312,0x13202103605d350f,0x062064d012301010,0x6030f13616201302,0x10306040f1613501,0x5f20204143206060,0x101fb12d4f018148,0x9b402f19b41419b0,0x101040b01401bccb,0xf7bc14e2f08b210b,0xb4fa4f101495f281,0x0f653f150843f196,0xfd0f01fb63f2120e,0xc52024b2f573f2d2,0x2412613b83f131fb,0xf143fed143215e0f,0x25f1410121453f83,0x4dc08d41f2f21912,0xb0103b08d160f401,0x84f028275fbb2013,0xab4343ab0303fb32,0x034039d6bab490f3,0x2f02d231b203041b,0x20233f92ec79d34a,0x328fc0239662f74f,0xfbf0f232692f021f,0x452f01f5282fad02,0x3b11f341f59d2502,0x2f11f3fcfd243262,0x30121221f5432349,0x0f43bd2193235f34,0xb0f332f403420f0b,0xb2123a033b0303b0,0x2342f0adab2803a0,0x3021c055d52f3cab,0x301c03a3a3231c3b,0x3f1f8343830301c0,0x0f63c0f4cab3072f,0x2f62080f1bad21f9,0x63064f63636325c8,0x41b511b3021b5362,0x102121aa2f01b212,0x9b2154f0d0f9b280,0x1c3b105026db2f6c,0x010101c01a10a121,0x9b10c4f181870f18,0xd0fe0f02f61c2f7c,0x1616dbd2f2034f0b,0x0b1020b261094f16,0x52e2f00b21240b43,0x402022b205202ac7,0x32f2bb0101414343,0xf5bb30f2e1f021bb,0x501240f524f05160,0xb323021bb3200f51,0xc209151050d150db,0x0f959d1f1272027a,0x8b8d59012c3f2d2b,0x9020ac2052015a3f,0x30c30c300c013090,0x4340b1f710c10c17,0x1f7100c1414300c3,0x0b01a0f343070acc,0x0e4f13003f1eb0b1,0x4131b031b53bf2f1,0xf13045f18c1b12f1,0xe3f0202904bd10f4,0x6232932912ddf3f2,0x15cd61f551f05059,0x103031b5f6515159,0x5120202ac0275020,0x1215151fd5401020,0x0f12101f2ccf0ffd,0x23ed240503032325,0x3f27b63fed124323,8196631]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 127 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[Jw,Je,Jc,Jb,Ja,Jd],[JC,Je,Jc,Jb,Ja,Jd],[JI,Je,Jc,Jb,Ja,Jd],[JH,Je,Jc,Jb,Ja,Jd],[JT,Je,Jc,Jb,Ja,Jd],[Js,Je,Jc,Jb,Ja,Jd],[Kc,Je,Jc,Jb,Ja,Jd],[JU,Je,Jc,Jb,Ja,Jd],[JZ,Je,Jc,Jb,Ja,Jd],[Kd,Je,Jc,Jb,Ja,Jd],[Je,Jc,JX,Jb,Ja,Jd],[Je,Jc,Kg,Jb,Ja,Jd],[Je,Jc,Jb,Jr,Ja,Jd],[Je,Jc,Jb,Ja,Ki,Jd],[Je,Jc,Jb,Ja,JR,Jd],[Je,Jc,Jb,Ja,Jd,Jg],[Je,Jc,Jb,Ja,Jd,Ku],[Je,Jc,Jb,Ja,Jd,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 127) (nx := s6_x_6) (decHints s6_P 456 [0x3f04e4f04d0f076f,0x5b06b3cacb0a21f4,0x0456f94f4b02c4ca,0x0201c33f0436ff4f,0x05f18dbb2f385c05,0x16f2d08c17b2b46c,0x830853f63f51f61f,0x8b4b7b2b10812b30,0xf16ebb4f34cc101d,0xc45f81f08c147c25,0x671f91f30633fdce,0xd9c1063da1f10630,0x5d14045cdcec0cc4,0xf2f0b06d35f6c73f,0x50f5b2b40f30f404,0x9b5d1bc66f02f410,0x01034f7d14e2fd1f,0x9b12bc30f415f24f,0x043d121f1f22ce1f,0x83f7d1d2f44f06d1,0x12f408d40f4d4f7c,0xba5f70f340160f01,0x404c2f1b080fc4fd,0xfc3022fcb2b90f9d,0x32fab70f246f52f4,0x0f02064fa0f24a2f,0x42fab32fc9d4a4fb,0x0f34071f323ad26b,0xbc5fa0f392f74f08,0x62f40c0f90f484fe,0x0f54e0f2bb372f03,0x2475f5bb62f022b7,0xbd27b2b12f052b5d,0xc003f27b2bacc1f0,0x2f13ffb80f0fb4d9,0xd0e1f23ffb6d0404,0xf24e5f2922f098cb,0x50f0572f0ad01fa0,0x0f1f11f7d5406f59,0xfd3f2b26f0bd260f,0x8b003f2004ff3fe3,0xf0f20fdcec07071d,0xf212c0ffcfc4dcec,0x3c13f00fdb100f55,0x1d5f291f12101f24,0x5158dbcbc4eb1020,0x44c23f0d6c10d65f,0x01f5f5a1f15111f5,0x4f85f0404047c105,0x0303bb1f95f04041,0xff0f54f040182f04,32]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_x_7 := toC16 s6_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_7 : 18 = s6_d_7.length := rfl
def s6_d_8 : List (List Nat) := [[Je,Jc,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_8 : LevelN true s6_T 8 s6_d_8 := levelStep_fast (nl := 18) (nx := s6_x_7) (decHints s6_P 25 [0xc8b6ccc45c2b461f,0xdb4c1d3c7b46b2b7,0xb5b51f8c4beb2c2b,12]) s6_cfg s6_l_7 s6_n_7 rfl (by decide +kernel)
def s6_x_8 := toC16 s6_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_8 : 1 = s6_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 9 := lowSearch s6_B s6_l_8 (by decide +kernel)

def s7_T : Nat := 0x0188018801880188
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(3855,5,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,128,256]
def s7_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 (ofL [67117057]) (ofL [549755813887]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_5 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x08b808b808b808b8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,3,[0,2,1],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(255,3,[0,2,1],false),(43690,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,2048]
def s8_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_3 : List (List Nat) := [[JI,Je,Jc,Jb],[KZ,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 5 [131380]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 0xeac8eac8eac8eac8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x00abeca800abeca8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (252645135,6,[1,0,4,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (858993459,5,[0,2,4,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (84215045,5,[1,3,4],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (65535,4,[0,1,3,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (983055,3,[0,4,1],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(252645135,6,[1,0,4,3],false),(1431655765,6,[1,3,2,4],false),(858993459,5,[0,2,4,3],false),(84215045,5,[1,3,4],false),(65535,4,[0,1,3,2],false),(983055,3,[0,4,1],false),(3342387,3,[0,4,2],false),(572662306,3,[2,4,3],false),(3233857728,3,[0,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,s10_s_3,s10_s_4,s10_s_5,s10_s_6,s10_s_7,s10_s_8,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(8,[]),(3,[]),(4,[]),(7,[]),(2,[]),(2,[(2,2,3)]),(0,[(1,2,3)]),(5,[]),(1,[(3,1,3)]),(0,[(2,2,3)]),(1,[(0,1,3)]),(1,[(1,0,2),(0,4,3)]),(1,[(1,0,2),(2,4,1)]),(1,[(1,0,2),(2,4,1),(3,5,3)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,7,10,11,13,14,15,16,17,19,21,23],[0,1,2,4,6,8,9,12,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768,65536,131072,524288,2097152,8388608]
def s10_QM : List Nat := [1,2,4,16,64,256,512,4096,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 15 15 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,4,3,5,8,15,7,17,18,19,20,6,16,9],[10,21,22,23,24,26,29,11,12,13,14,25,27,28,30,31]]
def s10_d_4 : List (List Nat) := [[QV,Ql,Jc,Ja,Jd],[Je,Jc,Jv,Ja,0xff030000ff030000],[Je,Jc,Jv,Ja,0xffff00fcffff00fc],[Je,Jv,KP,Jd],[Je,Jv,Ja,Jd,K9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 5 [129815]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 5 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[QV,Je,Jc,Jv,Ja,Jd],[QY,Je,Jc,Jv,Ja,Jd],[JH,Je,Jc,Jv,Ja,Jd],[KJ,Je,Jc,Jb,Ja,Jd],[KJ,Je,Jc,Jb,Jd],[Js,Je,Jv,Ja,Jd],[Ql,Jc,Jv,Ja,Jd],[Je,Jc,Jb,KP,Jd],[Je,Jc,Jb,Ja,QA,Jd],[Je,Jc,Jb,Ja,Jd,K9],[Je,Jc,0xfcfc0000fcfc0000,Jv,Ja,Jd],[Je,Jc,Jv,Ja,Jd,Jl],[Je,Jc,Ja,VU,Jd],[Je,Jb,Ja,VT,Jd],[Je,Jv,Ja,Jd,Ku],[Jc,Jb,Ja,VS,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 5) (nx := s10_x_4) (decHints s10_P 42 [0xb02b1eb3b907101b,0x671313210b323102,0x101310101db0b0a1,10]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 16 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[JC,Je,Jc,Jb,Ja,Jd],[JH,Je,Jc,Jb,Ja,Jd],[Js,Je,Jc,Jb,Ja,Jd],[Kc,Je,Jc,Jb,Ja,Jd],[Je,Jc,Jb,Jr,Ja,Jd],[Je,Jc,Jb,Ja,JR,Jd],[Je,Jc,Jb,Ja,Jd,Ku],[Je,Jc,Jb,Ja,Jd,Jl],[Je,Jc,Jv,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 16) (nx := s10_x_5) (decHints s10_P 112 [0x0104b4608602304c,0x04042b5b94b0845b,0xb123101b149b0123,0x052c0cb3c0305108,0x10151010404621c6,0xa7b1015bb1312510,0x0810108ab323200b,0x3b10bb1b56b26404,162203404]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 9 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[Je,Jc,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 9) (nx := s10_x_6) (decHints s10_P 13 [0xb0b2a6b91b58b29b,15223]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 0x88e088e088e088e0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(61680,4,[0,1,3],false),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,4,1,5,2,6,7,8,9,10,11]]
def s11_d_2 : List (List Nat) := [[JI,Vk,Jc],[JI,Je,Vu]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[QW,JI,Je,Jc],[Jt,JI,Je,Jc],[JI,Vj,Je,Jc],[JI,Je,Jh,Jc],[0x30f030f030f030f0,Je,Jc,Ja],[0x50f050f050f050f0,Je,Jc,Ja],[Vk,Jc,Jb,Ja],[Je,Vu,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 5 [135460]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 8 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[QW,Je,Jc,Jb,Ja],[Jt,Je,Jc,Jb,Ja],[JI,Je,Jc,Ja],[KZ,Je,Jc,Jb,Ja],[Vj,Je,Jc,Jb,Ja],[Je,Jh,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 8) (nx := s11_x_3) (decHints s11_P 18 [0x803261402951a30b,1652]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 6 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 6) (nx := s11_x_4) (decHints s11_P 14 [0x0040238015705369]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x88e0efe088e0efe0
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(4294901760,6,[0,1,2,3],false),(858993459,5,[0,2,3,4],false),(1431655765,5,[1,2,3,4],false),(4026593280,4,[0,1,4],false),(13107,3,[0,3,2],false),(21845,3,[1,3,2],false),(572662306,3,[2,3,4],false),(3435921408,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,s12_s_4,s12_s_5,s12_s_6,s12_s_7,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(7,[]),(6,[]),(5,[]),(0,[]),(2,[]),(1,[]),(4,[]),(0,[(2,2,3)]),(1,[(0,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,21,22,23,27,31],[0,1,2,3,4,12,16,17,18,19,20,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,2097152,4194304,8388608,134217728,2147483648]
def s12_QM : List Nat := [1,2,4,8,16,4096,65536,131072,262144,524288,1048576,16777216,33554432,67108864,268435456,536870912,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,6,5,4,10,11,13,7,12,14,8,9,15],[16]]
def s12_d_4 : List (List Nat) := [[0x10f010f010f010f0,Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[Jx,Je,Jc,Jr,Ja],[Je,Jc,0xe0e0e0e0e0e0e0e0,Jb,Ja,Jd],[Je,Jc,0xee00ee00ee00ee00,Jb,Ja,Jd],[Je,Jc,KN,Jb,Jr,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 8 [212336323336]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 4 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[JT,Je,Jc,Jb,Ja,Jd],[Js,Je,Jc,Jb,Ja,Jd],[JU,Je,Jc,Jb,Ja,Jd],[JZ,Je,Jc,Jb,Ja,Jd],[Je,Jc,KN,Jb,Ja,Jd],[Je,Jc,Jb,Jr,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 4) (nx := s12_x_5) (decHints s12_P 64 [0x321014141013211b,0x0250231202014120,0x1252524030231302,0x0a030a939100b108,103]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 6 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[Je,Jc,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 6) (nx := s12_x_6) (decHints s12_P 21 [0x0469050b0541b55b,20233748551]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 0x0aae0aae0aae0aae
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(52428,4,[2,3,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,7,9,11],[0,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,128,512,2048]
def s13_QM : List Nat := [1,16,64,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1]]
def s13_d_4 : List (List Nat) := [[Je,Jc,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def stop_T : Nat := 0xf3fff3aa30fc31a0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,5,4,1,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[2,4,0,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[2,5,0,3,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,8,[5,4,0,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (252645135,6,[1,4,0,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (225176545447116,6,[2,5,0,3],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,6,[2,5,1,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297641735351828480,6,[2,5,1,3],false) := mkSlice (w := 17) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (65535,5,[2,0,3,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16557098929935,5,[5,0,3,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,4,2,5],true) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (84215045,5,[1,4,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16711935,4,[2,4,1,0],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4222189076152335,4,[4,5,0,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (150117696964744,4,[2,5,3],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (186916976765440,4,[2,5,1],false) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12249790989299875840,4,[2,5,1],false) := mkSlice (w := 25) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (13107,3,[2,3,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (61680,3,[0,3,1],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2863267840,3,[2,1,3],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3311419785987,3,[5,3,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16557098926080,3,[0,3,1],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (211930866303168,3,[5,0,3],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (225176545394688,3,[2,0,3],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (72340172838076673,3,[5,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (723390690314813440,3,[5,1,3],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4629771061636907072,3,[5,4,3],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131751843889152,3,[2,4,3],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[2,5,4,1,3],false),(4294967295,8,[2,4,0,1,3],false),(281470681808895,8,[2,5,0,3,1],false),(1085102592571150095,8,[5,4,0,1,3],false),(252645135,6,[1,4,0,3],false),(225176545447116,6,[2,5,0,3],false),(6148820867675914240,6,[2,5,1,3],false),(12297641735351828480,6,[2,5,1,3],false),(65535,5,[2,0,3,1],false),(16557098929935,5,[5,0,3,1],false),(6124988953138320640,5,[1,4,2,5],true),(84215045,5,[1,4,3],false),(16711935,4,[2,4,1,0],false),(4222189076152335,4,[4,5,0,1],false),(150117696964744,4,[2,5,3],false),(186916976765440,4,[2,5,1],false),(12249790989299875840,4,[2,5,1],false),(13107,3,[2,3,0],false),(61680,3,[0,3,1],false),(286331153,3,[2,3,4],false),(2863267840,3,[2,1,3],false),(3311419785987,3,[5,3,0],false),(16557098926080,3,[0,3,1],false),(211930866303168,3,[5,0,3],false),(225176545394688,3,[2,0,3],false),(72340172838076673,3,[5,3,4],false),(723390690314813440,3,[5,1,3],false),(4629771061636907072,3,[5,4,3],false),(4919131751843889152,3,[2,4,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(21,[]),(11,[]),(24,[]),(5,[]),(23,[]),(12,[]),(19,[]),(6,[]),(13,[]),(14,[]),(17,[]),(15,[]),(4,[(1,0,3)]),(9,[]),(7,[(1,0,1)]),(8,[]),(7,[(3,1,2)]),(7,[(3,0,2)]),(18,[]),(22,[]),(7,[(0,2,3)]),(3,[(0,3,4)]),(1,[(0,3,4)]),(5,[(0,1,3)]),(5,[(0,0,3)]),(0,[(0,3,4)]),(10,[]),(7,[]),(1,[]),(3,[]),(1,[(2,3,4)]),(4,[(3,0,3)]),(0,[(3,1,3),(3,5,4)]),(0,[(3,0,3),(3,5,4)]),(26,[]),(3,[(2,3,4)]),(25,[]),(5,[(2,2,3)]),(1,[(1,1,2)]),(20,[]),(1,[(1,3,4)]),(3,[(1,1,2)]),(2,[]),(3,[(1,3,4)]),(3,[(3,3,4)]),(2,[(3,0,3)]),(2,[(3,1,3)]),(2,[(0,3,4)]),(0,[(3,1,4),(0,5,3),(1,6,0)]),(0,[(3,0,4),(0,5,3),(1,6,1)]),(1,[(3,3,4)]),(28,[]),(2,[(1,0,1)]),(1,[(1,1,4),(0,5,3)]),(1,[(1,1,2),(1,1,4),(0,6,3)]),(3,[(1,1,4)]),(1,[(0,3,4),(1,5,1)]),(3,[(1,1,2),(1,1,4)]),(3,[(1,1,4),(0,5,3)]),(1,[(0,3,4),(1,5,2)]),(4,[(0,0,3)]),(3,[(1,1,2),(1,1,4),(0,6,3)]),(27,[]),(1,[(1,1,4)]),(3,[(0,3,4),(1,5,1)]),(0,[(3,1,4)]),(0,[(3,0,4)]),(0,[(0,3,4),(3,5,2)]),(1,[(1,1,2),(1,1,4)]),(0,[]),(1,[(1,1,3)]),(7,[(0,2,3),(3,1,2)]),(3,[(3,1,4)]),(3,[(1,1,4),(2,5,3)]),(7,[(0,2,3),(3,0,2)]),(3,[(0,3,4),(1,5,2)]),(0,[(3,1,3)]),(0,[(3,0,3)]),(1,[(3,1,3)]),(1,[(1,1,2),(2,5,4)]),(1,[(3,1,3),(1,1,2)]),(0,[(3,1,3),(0,3,4)]),(0,[(0,3,4),(1,5,2)]),(0,[(3,0,3),(0,3,4)]),(0,[(3,1,4),(0,5,3)]),(0,[(3,0,4),(0,5,3)]),(1,[(3,1,4)]),(1,[(1,1,4),(2,5,3)]),(3,[(1,1,3)]),(0,[(2,3,4)]),(1,[(0,3,4),(1,5,0)]),(5,[(2,1,3)]),(5,[(2,0,3)]),(2,[(0,3,4),(1,0,1)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(1,5,0)]),(0,[(3,3,4),(3,5,2)]),(3,[(3,1,3)]),(0,[(0,3,4),(1,0,1)]),(3,[(0,3,4),(1,5,0)]),(0,[(3,1,4),(3,5,3)]),(3,[(1,1,2),(0,5,4)]),(3,[(1,1,2),(2,5,4)]),(0,[(3,0,4),(3,5,3)]),(3,[(3,1,3),(1,1,2)]),(2,[(0,3,4),(3,5,2)]),(0,[(2,3,4),(1,0,1)]),(2,[(3,1,2)]),(2,[(3,0,2)]),(1,[(3,3,4),(1,1,2)]),(3,[(1,1,2),(2,5,0)]),(3,[(3,3,4),(1,1,2)]),(7,[(3,1,2),(1,4,0)]),(7,[(3,0,2),(1,4,1)]),(4,[(1,1,3)]),(4,[(1,1,3),(0,4,0)]),(1,[(0,1,3),(3,3,4)]),(4,[(2,0,3)]),(0,[(3,1,4),(0,3,4)]),(0,[(3,0,4),(0,3,4)]),(0,[(1,0,1),(3,5,3),(3,6,4)]),(3,[(0,1,3),(3,3,4)]),(3,[(1,1,2),(2,5,0),(2,5,4)]),(1,[(1,1,2),(0,5,4)]),(4,[(1,1,2),(1,1,3)]),(4,[(1,1,2),(1,1,3),(0,5,0)]),(2,[(1,0,1),(0,5,3)]),(1,[(0,1,3),(3,3,4),(1,1,2)]),(6,[(1,0,1)]),(6,[(0,2,3)]),(1,[(1,1,2),(2,5,0)]),(3,[(0,1,3),(3,3,4),(1,1,2)]),(0,[(1,1,4)]),(7,[(1,1,2)]),(7,[(1,0,2)]),(4,[(3,1,3)]),(4,[(1,1,3),(2,4,0)]),(0,[(1,0,4)]),(0,[(3,1,3),(3,0,4),(1,5,6)]),(0,[(3,1,3),(1,0,4),(3,5,6)]),(0,[(1,1,3),(0,5,4)]),(4,[(2,0,1)]),(4,[(1,0,1)]),(0,[(1,1,4),(0,5,3)]),(0,[(2,3,4),(1,5,1)]),(0,[(1,0,1),(3,1,3),(3,6,4)]),(4,[(0,0,3),(3,4,1)]),(4,[(0,0,3),(1,4,1)]),(0,[(1,0,1),(0,3,4),(3,6,2)]),(4,[(0,0,3),(1,4,2)]),(0,[(0,3,4),(1,1,3)]),(0,[(3,1,4),(3,0,3),(1,5,6)]),(0,[(3,0,3),(1,1,4),(3,5,6)]),(0,[(3,0,3),(1,0,1),(3,1,3),(3,7,4)]),(0,[(1,0,4),(0,5,3)]),(0,[(1,0,1),(3,0,3),(3,6,4)]),(0,[(3,1,3),(1,0,1),(3,0,3),(3,7,4)]),(0,[(3,1,3),(3,0,3),(3,6,4)]),(0,[(1,0,3),(0,5,4)]),(0,[(3,0,3),(3,1,3),(3,6,4)]),(0,[(0,3,4),(1,0,3)]),(4,[(1,1,2),(0,4,3)]),(1,[(1,1,2),(2,5,0),(2,5,4)]),(0,[(2,3,4),(1,5,0)]),(0,[(3,1,3),(1,5,4)]),(4,[(2,0,1),(1,1,2)]),(0,[(3,1,3),(0,5,4),(3,6,2)]),(0,[(1,0,1),(3,5,3),(3,6,2)]),(0,[(3,0,3),(1,5,4)]),(0,[(3,0,3),(0,5,4),(3,6,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,8,12,13,18,19,20,21,22,23,28,29,33,35,37,39,40,41,44,45,46,47,48,49,50,51,52,53,54,55,56,57,60,61,62,63],[0,1,2,3,4,6,9,10,11,14,15,16,17,24,25,26,27,30,31,32,34,36,38,42,43,58,59])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,256,4096,8192,262144,524288,1048576,2097152,4194304,8388608,268435456,536870912,8589934592,34359738368,137438953472,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,64,512,1024,2048,16384,32768,65536,131072,16777216,33554432,67108864,134217728,1073741824,2147483648,4294967296,17179869184,68719476736,274877906944,4398046511104,8796093022208,288230376151711744,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 171 171 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,4,3,2,5,6,7,11,9,12,8,10,19,20,13],[16,14,32,18,15,17,52,63,37,23,27,22,21,24,35,25],[61,31,40,36,118,38,41,28,44,51,39,47,29,43,46,174],[48,175,42,171,176,26,177,185,187,30,64,178,192,45,50,172],[173,180,186,191,209,210,211,49,56,58,183,190,193,194,206,53],[57,65,69,92,115,130,181,189,196,202,216,217,220,221,222,245],[33,68,93,179,184,197,203,224,226,34,54,76,125,188,195,200],[201,204,207,208,213,219,223,250,292,312,324,55,59,60,62,73],[75,182,198,215,218,227,231,243,248,249,253,275,279,284,315,318],[319,321,344,352,71,72,74,87,89,91,199,205,214,225,228,233],[237,240,251,254,255,256,257,258,260,261,269,276,282,283,289,304],[311,313,336,343,353,354,356,358,370,371,373,388,396,430,433,80],[83,88,103,105,106,143,212,230,234,235,236,238,239,241,242,252],[259,262,264,266,267,268,270,272,273,281,290,291,293,294,298,299],[303,306,308,316,317,322,323,325,329,330,331,337,339,345,346,359],[361,364,365,368,369,372,376,381,384,395,407,422,427,428,434,436],[84,98,100,229,232,244,247,263,271,274,277]]
def stop_d_3 : List (List Nat) := [[QQ,Jo,Jb,Kt],[Q8,Jo,Kt,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[QL,Jo,Jb,Kt,Jf],[QQ,JY,Jo,Jb,Ja],[QR,Ju,Jc,Jb,Jl],[Q2,Jo,Jb,Kt,Jf],[Q8,JY,Jo,Ja,Jf],[Q9,Ju,Jc,Jl,Jf],[Jo,Jb,VI,Kt,Jf],[Jo,Jb,Kt,Jf,Xa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 5 [0x00040f8d40f8d50f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Kb,Jo,Jb,Ja,Jg,Jf],[QL,JY,Jo,Jb,Ja,Jf],[QN,Ju,Jc,Jb,Jl,Jf],[Jk,Jj,Ja,Jg,Jl,Ji],[Jk,Je,Kr,Ja,Jd,Ji],[Jk,Jp,Ja,Jd,Jg,Ji],[QR,Ju,Jc,Jb,Ja,Jd],[Jm,Jn,Jc,Jg,Jl,Ji],[Jm,J3,Jc,Ja,Jg,Ji],[Jm,JY,Jo,Jb,Ja,Jf],[Jm,Ju,Jc,Jb,Jl,Jf],[Jm,Jo,Jb,Ja,Jg,Kn],[Jm,Jo,Jb,Ja,Jg,Ji],[J0,JL,Jc,Jb,Jq,Jd],[J1,Jn,Jc,Ja,Jg,Ji],[J1,Ju,Jc,Jb,Ja,Jf],[JL,J2,Jc,Jp,Jd,Jf],[JL,Jc,Jb,VM,Jd,Jf],[Q2,JY,Jo,Jb,Ja,Jf],[Q3,Ju,Jc,Jb,Jl,Jf],[Jj,Je,Ja,Jd,Kv,Ji],[Jj,Jq,Ja,Jd,Jg,Ji],[Jn,JY,Jo,Jb,Ja,Jf],[Jn,Ju,Jc,Jb,Jl,Jf],[Jn,Jo,Km,Ja,Jg,Jf],[Jn,Jo,Ja,Jg,Jf,Ji],[J3,Ju,Jc,Jb,Ja,Jf],[Q9,Ju,Jc,Ja,Jd,Jf],[JY,Vt,Jo,Jb,Ja,Jf],[JY,Vt,Jo,Jb,Jf],[JY,Jo,Jb,VI,Ja,Jf],[JY,Jo,Jb,Ja,Jf,Xa],[JY,Jo,Jb,Ja,Jf,Ji],[JY,Jo,Jb,Kt,Jf],[Ju,Jc,Qq,Jb,Jd,Jf],[Ju,Jc,Jb,VK,Jl,Jf],[Ju,Jc,Jb,Qz,Jd,Jf],[Ju,Jc,Jb,Jl,Jf,Xb],[Ju,Jc,Jb,Jl,Jf,Ji],[Jo,Jb,J5,Ja,Jg,Jf],[Jo,Jb,Jp,Ja,Jg,Jf],[Jo,Jb,0xf3f3a2aaf3f3a2aa,Ja,Jf],[Jo,Jb,Jq,Ja,Jg,Jf],[Jo,Jb,Ja,0xffffaaaa333322aa,Jf],[Jo,Jb,Ja,Jg,Jf,J9],[Jo,Jb,Ja,Jg,Jf,Xe],[Jo,Jb,Ja,Jg,Qb],[Jo,K2,Ja,Jg,Jf],[Jc,Jb,Qw,Ja,Jl,Jf],[Jc,Jb,Ja,QD,Jl,Jf],[Jc,Jb,Ja,QE,Jl,Jf],[Jc,Jb,Ja,Jg,Jl,JS],[Jc,Jb,Ja,Jg,Qb],[Jc,JQ,Ja,Jg,Jl,Jf],[Jc,K2,Ja,Jg,Jf],[Jb,Km,Ja,Jg,Jf,Kn]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 46 [0xf3c16b8dac07c82f,0x73c4dac03c17c150,0x06d100f40f7bd9d0,0x50f88d00f01c4dbd,0x0000131313139d10]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 56 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[KR,Jc,Jb,Jq,Ja,Jg,Jf],[JO,Jc,Jb,Ja,Jg,Jl,Jf],[Kb,Je,Jo,Jb,Ja,Jd,Jf],[Kb,Jc,Jb,Ja,Jg,Jl,Jf],[QH,Je,Jh,Jb,Ja,Jd,Jf],[QI,JL,Jc,Jb,Ja,Jd,Jf],[QJ,Jc,Jb,Ja,Jg,Jf],[869020620,Kq,Je,Jb,Ja,Jd,Jf],[QN,Ju,Jc,Jb,Ja,Jd,Jf],[JB,Jj,Je,Ja,Jd,Ji],[JB,Jc,Jb,Ja,Jg,Jl,Jf],[KT,Jo,Jb,Ja,Jg,Jf],[KT,Jc,Jb,Ja,Jg,Jf],[Jk,J0,JL,Jc,Jb,Ja,Jd],[Jk,J0,Jh,Jb,Ja,Jd,Jg],[Jk,JC,Jj,Je,Ja,Jd,Ji],[Jk,JD,Je,Ja,Jd,Ji],[Jk,Jj,Je,Jp,Ja,Jd,Ji],[Jk,Jj,Je,Jq,Ja,Jd,Ji],[Jk,Jj,Je,Ja,JJ,Jd,Ji],[Jk,Jj,Je,Ja,JK,Jd,Ji],[Jk,Jj,Je,Ja,Jd,Jl,Ji],[Jk,Jj,Jb,Ja,Jg,Jl,Jf],[Jk,Jj,Ja,Jd,Jg,Ji],[Jk,Kp,Je,Jc,Ja,Jd,Ji],[Jk,J3,Jc,Jb,Ja,Jg,Jf],[Jk,Je,Jc,Jp,Ja,Jd,Ji],[Jk,Je,Jb,Jp,Ja,Jd,JG],[Jk,Je,Jb,Kr,Ja,Jd,Jf],[Jk,Je,Jp,Ja,Jd,Ji],[Jk,Je,KD,Ja,Jd,Ji],[Jk,Jh,Jb,Ja,Jg,Jl,Jf],[Jk,Jh,Jb,Jg,Jl,Jf],[Jk,Jo,Jb,Ja,Jg,Jf],[Jk,Jc,Jb,Ja,VN,Jg,Jf],[Jk,Jc,Jb,Ja,Jg,Jl,Ji],[Jk,Jb,Jp,Ja,Jd,Jg,Jf],[Jm,Jn,Je,Jc,Jd,Jl,Ji],[Jm,Jn,Jc,Jb,Jg,Jl,Jf],[Jm,Jn,Jc,Ja,Jd,Jg,Ji],[Jm,J3,Je,Jc,Ja,Jd,Ji],[Jm,J3,Jc,Jb,Ja,Jg,Jf],[Jm,Ju,Jc,Jb,Ja,Jd,Jf],[Jm,Je,JV,Jc,Ja,Jd,Ji],[Jm,Je,Jo,Jb,Ja,Jd,Kn],[Jm,Je,Jo,Jb,Ja,Jd,Ji],[Jm,Je,Jc,J6,Ja,Jd,Ji],[Jm,Jh,Jc,Jb,Jg,Jl,Jf],[Jm,Jo,Jc,Jb,Ja,Jg,Jf],[Jm,Jo,Jb,Ja,Jg,Jf],[Jm,Jc,Jb,Ja,Jg,Jl,Ji],[KI,Je,Jh,Jb,Ja,Jd,Ji],[J0,Ju,Jc,Jb,Ja,Jd,Jf],[J0,Jc,Jb,Qu,Ja,Jd,Jf],[J0,Jc,Jb,Jq,Ja,Jd,Jg],[J1,Jj,Jc,Jb,Ja,Jg,Jf],[J1,Jn,Je,Jc,Ja,Jd,Ji],[J1,Jn,Jc,Jb,Ja,Jg,Jf],[J1,Jh,Jc,Jb,Ja,Jg,Jf],[J1,Jc,Jb,Ja,Jg,Ji],[KV,Jc,Jb,Jp,Ja,Jg,Jf],[0x00005500cc00dd00,Jc,Jb,Ja,Jd,Jg,Jf],[Jt,Jc,Jb,Jg,Jl,Jf,Ji],[JL,Jj,J2,Jc,Ja,Jd,Jf],[JL,Jc,Jb,VE,Ja,Jd,Jf],[JL,Jc,Jb,Jp,Jd,Jg,Jf],[JL,Jc,Jb,K4,Ja,Jd,Jf],[JL,Jc,Jb,Jq,Jd,Jg,Jf],[JL,Jc,Jb,Ja,Jd,Qa,Jf],[JL,Jc,Jb,Ja,Jd,Jf,V8],[0x00ff00aaccff88aa,Jc,Jb,Ja,Jd,Jg,Jf],[0x00ff00aaccffccee,Jc,Jb,Ja,Jd,Jg,Jf],[0x030c030c030c030c,Kq,Je,Jb,Ja,Jd,Jf],[Q3,Ju,Jc,Jb,Ja,Jd,Jf],[JD,Jc,Jb,Ja,Jg,Jl,Jf],[0x0c005d000c005d00,Jc,Jb,Ja,Jd,Jg,Jf],[KX,Jo,Jb,Ja,Jg,Jf],[KX,Jc,Jb,Ja,Jg,Jf],[Jj,Ko,Je,Jc,Ja,Jd,Ji],[Jj,J2,Jh,Ja,Jd,Jg,Jf],[Jj,Je,Jc,Jq,Ja,Jd,Ji],[Jj,Je,Jb,Ja,Jd,Kv,Jf],[Jj,Je,JF,Jq,Ja,Jd,Jf],[Jj,Je,Jq,Ja,Jd,Ji],[Jj,Je,Ja,Jd,KH,Ji],[Jj,Jh,Jb,Ja,Jg,Jl,Jf],[Jj,Jh,Jb,Jg,Jl,Jf],[Jj,Jo,Jb,Ja,Jg,Jf],[Jj,Jc,Jb,Ja,VO,Jg,Jf],[Jj,Jc,Ja,Jg,Jl,Jf,Ji],[Jj,Jb,Jq,Ja,Jd,Jg,Jf],[Ko,Je,Jc,Jb,Ja,Jd,JA],[Ko,Je,Jc,Ja,Jd,Ji],[Ko,Jc,Jb,Ja,Jd,Jg,Jf],[0x0cff08aa0cff08aa,Jc,Jb,Ja,Jd,Jg,Jf],[0x0cff0cae0cff0cae,Jc,Jb,Ja,Jd,Jg,Jf],[Jn,Ju,Jc,Jb,Ja,Jd,Jf],[Jn,Je,Jo,Km,Ja,Jd,Jf],[Jn,Je,Jo,Ja,Jd,Jf,Ji],[Jn,Je,JW,Jc,Ja,Jd,Ji],[Jn,Je,Jc,Ja,Jd,J8,Ji],[Jn,Jh,Jc,Jb,Jg,Jl,Jf],[Jn,Jo,Jc,Jb,Ja,Jg,Jf],[Jn,Jo,Jb,Ja,Jg,Jf],[Jn,Jc,Ja,Jg,Jl,Jf,Ji],[Kp,Je,Jc,Ja,Jz,Jd,Jf],[Kp,Je,Jc,Ja,Jd,Ji],[Kp,Jc,Jb,Ja,Jd,Jg,Jf],[KK,Je,Jh,Ja,Jd,Jf,Ji],[J2,Ju,Jc,Jb,Ja,Jd,Jf],[J2,Jc,Jb,Ja,Jd,QC,Jf],[J2,Jc,Jp,Ja,Jd,Jg,Jf],[J3,Jh,Jc,Jb,Ja,Jg,Jf],[J3,Jc,Ja,Jg,Jf,Ji],[JY,Jo,Jc,Jb,Ja,Jf],[JY,Jo,Jb,Ja,Jf],[Kq,Je,Jb,0xf3fcf3fcf3fcf3fc,Ja,Jd,Jf],[Kq,Je,Jb,Ja,Jd,Jf,0xffffffff33cc33cc],[Kq,Je,Jb,Ja,Jd,Jf,Ji],[J4,Je,Jc,Jb,Ja,JS],[J4,Je,Jc,JQ,Ja,Jf],[J4,Jc,JE,Jb,Ja,Jf,Ji],[Ju,Jh,Jc,Jb,Ja,Jl,Jf],[Ju,Jh,Jc,Jb,Jl,Jf],[Ju,Jc,Jb,VK,Ja,Jd,Jf],[Ju,Jc,Jb,Ja,Jd,Jf,Xb],[Ju,Jc,Jb,Ja,Jd,Jf,Ji],[Ju,Jc,Jb,Ja,Jy,Jf],[Ju,Jc,Jb,Ja,J7,Jf],[Ju,Jc,Jb,Ja,Jl,Jf],[Ju,Jc,Jb,Ja,Jf,Ka],[Ju,Jc,Jb,Jl,Jf],[Je,0xc3ccc3ccc3ccc3cc,Jb,Ja,Jd,Jf],[Je,Jh,Jb,VD,Ja,Jd,Jf],[Je,Jh,Jb,Kr,Ja,Jd,Jf],[Je,Jh,Jb,Kr,Jd,Jf],[Je,Jh,Jb,0xf3fff3fff0fcf0fc,Ja,Jd,Jf],[Je,Jh,Jb,Ja,Jd,Kv,Jf],[Je,Jh,Jb,Ja,Jd,Jf,V7],[Je,Jh,Jb,Ja,Jd,Jf,0xffffffff30fc30fc],[Je,Jh,Jb,Ja,Jd,Jf,QG],[Je,Jh,Jb,Ja,Jd,J8,Ji],[Je,Jh,Jb,Ja,Jd,JG,JA],[Je,Jh,Jb,Jd,Kv,Jf],[Je,Jh,JF,Ja,Jz,Jd,Jf],[Je,Jh,J6,Ja,Jd,Jf,Ji],[Je,Jo,Jb,J5,Ja,Jd,Jf],[Je,Jo,Jb,Jp,Ja,Jd,Jf],[Je,Jo,Jb,Jq,Ja,Jd,Jf],[Je,Jo,Jb,Ja,Jd,Jf,J9],[Je,Jo,Jb,Ja,Jd,Jf,Xe],[Je,Jo,Jb,Ja,Jd,Qb],[Je,Jo,K2,Ja,Jd,Jf],[Je,0xcccccccc33cc33cc,Jb,Ja,Jd,Jf],[Je,Jc,Qt,Ja,KF,Jf],[Je,Jc,Jb,Jp,K3,Jd,Jf],[Je,Jc,Jb,K3,Ja,Jd,Jf],[Je,Jc,Jb,K3,JK,Jd,Jf],[Je,Jc,Jb,K3,Jd,Jf],[Je,Jc,Jb,VJ,Ja,JS],[Je,Jc,Jb,Qx,Ja,KG],[Je,Jc,Jb,Jq,K5,Jd,Jf],[Je,Jc,Jb,K5,Ja,Jd,Jf],[Je,Jc,Jb,K5,JJ,Jd,Jf],[Je,Jc,Jb,K5,Jd,Jf],[Je,Jc,Jb,Ja,KQ,Jd,JG],[Je,Jc,Jb,Ja,JJ,Jd,JG],[Je,Jc,Jb,Ja,JK,Jd,JS],[Je,Jc,Jb,Ja,Jd,Kv,Ji],[Je,Jc,Jb,Ja,Jd,0xffffff00f3f3f300,Jf],[Je,Jc,Jb,Ja,Jd,Jl,JS],[Je,Jc,Jb,Ja,Jd,Qb],[Je,Jc,Jb,Ja,KG,JS],[Je,Jc,Jb,Ja,Jy,Jf,Qc],[Je,Jc,Jb,Ja,Jy,JS],[Je,Jc,JQ,Ja,JJ,Jd,Jf],[Je,Jc,JQ,Ja,VW,Jf],[Je,Jc,JQ,Ja,Jd,Jl,Jf],[Je,Jc,JQ,Ja,KF,Jf],[Je,Jc,JQ,Ja,Jy,Jf],[Je,Jc,K2,Ja,Jd,Jf],[Je,Jc,JF,Jq,Ja,Jd,Ji],[Je,Jc,JF,Ja,KQ,Jd,Jf],[Je,Jc,JF,Ja,JK,Jd,Jf],[Je,Jc,J6,Ja,Jd,J8,Ji],[Je,Jc,Jp,Ja,Jd,JG,Ji],[Je,Jc,Kr,Ja,Jd,Jf,Ji],[Je,Jb,JM,Ja,Jy,Jf,JP],[Je,Jb,Km,Ja,Jd,Jf,Kn],[Je,Jb,Jv,Ja,Jy,Jf,JN],[Kx,Jc,Jb,Jp,Ja,Jd,Jf],[Kx,Jc,Jb,Jq,Ja,Jd,Jf],[Kx,Jc,Jb,KE,Ja,Jd,Jf],[Ky,Jc,Qt,Ja,Jd,Jf],[Ky,Jc,JQ,Ja,Jd,Jf],[Kz,Jc,Jb,Qx,Ja,Jd],[Kz,Jc,Jb,Ja,Jd,JS],[Vn,Jc,Jb,Ja,Jg,Jf],[Vo,Jc,Jb,Ja,Jg,Jf],[JV,Jc,Jb,Ja,Jg,Jl,Jf],[Jh,K0,Jb,Ja,Jg,Jf],[Jh,Jo,Jb,Ja,QF,Jf],[Jh,K1,Jb,Ja,Jg,Jf],[Jh,Jc,Qq,Jb,Jd,Jg,Jf],[Jh,Jc,Jb,Qz,Jd,Jg,Jf],[Jh,Jc,Jb,Jg,Jl,Jf,Ji],[Jh,Jb,K4,Ja,Jd,Jg,Jf],[Jh,Jb,Ja,Jd,Qa,Jg,Jf],[Vr,Jc,Jb,Ja,Jg,Jf],[Vs,Jc,Jb,Ja,Jg,Jf],[Jo,Jc,Jb,Ja,Jg,Jf,Ji],[Jo,Jb,Km,Ja,Jg,Jf],[Jo,Jb,Ja,Jg,Jf,Kn],[Jo,Jb,Ja,Jg,Jf,Ji],[Vw,Jc,Jb,Ja,Jg,Jf],[Vx,Jc,Jb,Ja,Jg,Jf],[JW,Jc,Jb,Ja,Jg,Jl,Jf],[Jc,JE,Jb,Ja,Jd,Jf,Qc],[Jc,JE,Jb,Ja,Jd,JS],[Jc,JE,JQ,Ja,Jd,Jf],[Jc,Jb,JF,Ja,Jg,Jl,Jf],[Jc,Jb,J5,Ja,Jg,Jl,Jf],[Jc,Jb,VF,Ja,Jg,Jf],[Jc,Jb,VH,Ja,Jg,Jf],[Jc,Jb,0xf300a200f300a200,Ja,Jd,Jg,Jf],[Jc,Jb,Jp,Ks,Jd,Jg,Jf],[Jc,Jb,Jp,Ja,Jg,V3,Jf],[Jc,Jb,Jp,Ja,Jg,Jl,Jf],[Jc,Jb,Jp,Ja,Jg,Jf,Ka],[Jc,Jb,0xf300f700f300f700,Ja,Jd,Jg,Jf],[Jc,Jb,Qv,Ja,Jd,Jg,Jf],[Jc,Jb,Qw,Ja,Jd,Jg,Jf],[Jc,Jb,Qw,Ja,Jd,Jf],[Jc,Jb,JM,Ja,Jg,Jl,Jf],[Jc,Jb,Km,Ja,Jg,Jf],[Jc,Jb,VL,Ja,Jg,Jf],[Jc,Jb,0xff00aa0033002200,Ja,Jd,Jg,Jf],[Jc,Jb,Ks,Jq,Jd,Jg,Jf],[Jc,Jb,Jq,Ja,Jd,Jg,Ji],[Jc,Jb,Jq,Ja,Jg,J7,Jf],[Jc,Jb,Jq,Ja,Jg,V4,Jf],[Jc,Jb,Jq,Ja,Jg,Jl,Jf],[Jc,Jb,0xff00ff0033007700,Ja,Jd,Jg,Jf],[Jc,Jb,VM,Ja,Jd,Jg,Jf],[Jc,Jb,KE,Ja,Jd,Jg,Jf],[Jc,Jb,Ja,QB,Jd,Jg,Jf],[Jc,Jb,Ja,Jd,QD,Jg,Jf],[Jc,Jb,Ja,Jd,QD,Jf],[Jc,Jb,Ja,Jd,0xffffaaaaf0ffa0aa,Jg,Jf],[Jc,Jb,Ja,Jd,QE,Jg,Jf],[Jc,Jb,Ja,Jd,QE,Jf],[Jc,Jb,Ja,Jd,Jg,JS],[Jc,Jb,Ja,Jg,Jl,Jf,JG],[Jc,Jb,Ja,Jg,Jl,Jf,J9],[Jc,Jb,Ja,Jg,Jl,Jf,JN],[Jc,Jb,Ja,Jg,Jf,V6],[Jc,Jb,Ja,Jg,Jf,V9],[Jc,Jb,Ja,Jg,Jf,Xc],[Jc,Jb,Ja,Jg,Jf,Kn],[Jc,Jb,Ja,Jg,JG,Ka],[Jc,JQ,Ja,Jd,Jg,Jf],[Jc,JF,Ja,Jg,J7,Jf],[Jc,Jp,Ja,Jd,Jg,Jf,Ji],[JE,Jb,JM,Ja,Jd,Jf,JP],[JE,Jb,Jv,Ja,Jd,Jf,JN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 741 [0xf8d122fa080dfa4f,0xbb70df23f48df70d,0xf39450f71b034059,0x34f94f12c12f3cc2,0x31716fab1ab93f01,0x1317ab1026f1ab17,0x9565c6a5f7c92fab,0x0f16b7bdc7b4b636,0x10f15b4d16b4d6d8,0xb6d3c1651344d9d5,0x15b6341d90df9d64,0x93f01a5f138a5f13,0xd514d216b1ab12ab,0xf6b00f000f00f5b9,0x64fb1f1082f6b582,0x12131212b1f12f0f,0x04f64f60f078da0f,0x0ff0f13f5b6b0f0f,0x192f041c73fa82f0,0x70f073cd5b3cd5b3,0x80df313fcd3b35b3,0xf8b1dd7cdd8b10a4,0x1f01b01013cab192,0xf01015b32f4ca3f0,0x4f02f7b8f8b18bb0,0xb3f78b10178b7510,0x0f3c1654f3c15151,0x9541a90df10f94b8,0xf01854f854f1216b,0x0f34d85b78b78bb0,0x21f80103019394b1,0x5121221f12d1f33f,0xf33f8d84f7010121,0x6b34fd1f0111f034,0x16564bcd00fd1f5b,0x512dd011c06fa150,0x2b13f82f2b5a2f3c,0x3f107ac010ac1b0b,0x43ff5f63f0acc1f5,0x1f017ac0140fe1f7,0x011b1660f07b2f11,0x1fbd801ac181b11c,0xc1090f1083f74f13,0xf1ac98f1b0162f11,0xfac1b10162f1c898,0xb1fa8a2f21f01098,0xf11ba80162f1c70f,0xc150f83f81c01f31,0xb08151c890f11c81,0x4f93fb0fa0f7b817,0x394f17302f17f1f8,0x1bb132f0180f83b1,0x326f1715c2f13b3f,0x3153b4089d2f6d81,0x011c705015083c51,0x0173070101798f01,0x0a73f30a06f30203,0x10a5f54fa121890f,0x17370130181f0150,0x201733fd2f151212,0x173d2f7f1f1780df,0x7680df02064f7f1f,0x1fe70dff1f1b2f9b,0xb8d0f0fe70df04fd,0x15132b4017c31319,0x0305b057c07c5a0f,0x01080b0f1480df03,0x34f51518a3f71cb1,0x20312b151512b151,0x093f1080df110f3c,0x2f1bb101023f3401,0xb8a0df22f5101bb1,0xb38384f738732f1b,0x3737375733c05306,0xf83b38cb7373b04f,0xdf51bbc2f127270d,0x000009d4152db170]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 265 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[KR,Jk,Jc,Jb,Ja,Jg,Jf],[KR,Je,Jc,Jb,Jq,Ja,Jd,Jf],[KS,Je,Jc,Jb,Jq,Ja,Jd,Jf],[KS,Je,Jc,Jb,Jq,Jd,Jf],[201329664,Je,Jc,Jb,Ja,Jd,Jf],[JO,JC,Je,Jc,Jb,Ja,Jd,Jf],[JO,Js,Je,Jb,Ja,Jd,Jf],[JO,Je,Jh,Jb,Ja,Jd,Jf],[JO,Je,Jc,Jb,Jp,Ja,Jd,Jf],[JO,Je,Jc,Jb,Jq,Ja,Jd,Jf],[JO,Je,Jc,Jb,KE,Ja,Jd,Jf],[JO,Je,Jc,Jb,Ja,KQ,Jd,Jf],[JO,Je,Jc,Jb,Ja,JJ,Jd,Jf],[JO,Je,Jc,Jb,Ja,JK,Jd,Jf],[JO,Je,Jc,Jb,Ja,Jd,Jl,Jf],[JO,Je,Jc,Jb,Ja,Jd,JG],[JO,Je,Jc,JF,Ja,Jd,Jf],[JO,Kx,Jc,Jb,Ja,Jd,Jf],[JO,Jc,Jb,Ja,Jd,Jg,Jf],[Kb,Jt,Je,Jc,Jb,Ja,Jd,Jf],[Kb,Je,Jc,Jb,Ja,Jd,Jl,Jf],[Kb,Je,Jc,Jb,Ja,Jd,J9],[Kb,Je,Jc,J5,Ja,Jd,Jf],[Kb,Jc,Jb,Ja,Jd,Jg,Jf],[QH,Je,Jc,Jb,Ja,Jd,Jf],[QI,Jc,Jb,Ja,Jd,Jg,Jf],[252644364,Je,Jc,Jb,Ja,Jd,Jf],[QJ,Je,Jc,Jb,Ja,Jd,Jf],[QK,Je,JW,Jb,Ja,Jd,Jf],[QO,Jn,Je,Jc,Jb,Ja,Jd,Jf],[QO,Je,Jc,Jb,Ja,Jd,Jf],[JB,Jj,Je,Jb,Ja,Jd,Jf],[JB,J4,Je,Jc,Jb,Ja,Jf],[JB,Je,JW,Jb,Ja,Jd,Jf],[JB,Je,Jc,Qt,Ja,Jd,Jf],[JB,Je,Jc,Jb,Jq,Jd,Jf],[JB,Je,Jc,Jb,Ja,JJ,Jd,Jf],[JB,Je,Jc,Jb,Ja,VW,Jf],[JB,Je,Jc,Jb,Ja,Jd,Jl,Jf],[JB,Je,Jc,Jb,Ja,Jd,JN],[JB,Je,Jc,Jb,Ja,Jd,Ji],[JB,Je,Jc,Jb,Ja,KF,Jf],[JB,Je,Jc,Jb,Ja,Jy,Jf],[JB,Je,Jc,Jb,JJ,Jd,Jf],[JB,Je,Jc,JQ,Ja,Jd,Jf],[JB,Je,Vy,Jb,Ja,Jd,Jf],[JB,Je,Jb,Jv,Ja,Jd,Jf],[JB,Ky,Jc,Jb,Ja,Jd,Jf],[JB,Jc,JE,Jb,Ja,Jd,Jf],[JB,Jc,Jb,Ja,Jd,Jg,Jf],[3435187392,Je,Jc,Jb,Ja,Jd,Jf],[3435956360,Jc,Jb,Ja,Jd,Jg,Jf],[KT,Je,Jo,Jb,Ja,Jd,Jf],[KT,Je,Jc,Jb,Ja,Jd,Jf],[Jk,J0,Jc,Jb,Ja,Jd,Jg],[Jk,JC,Jj,Je,Jb,Ja,Jd,Jf],[Jk,JC,Je,Jh,Jb,Jd,Jf],[Jk,JC,Je,Jc,Jb,Ja,Jd,Ji],[Jk,0x0000ff00ccccffcc,Je,Jc,Jb,Ja,Jd,Jf],[Jk,JL,Jc,Jb,Ja,Jd,Jg,Jf],[Jk,JD,Je,Jb,Ja,Jd,Jf],[Jk,Jj,Je,Jc,Ja,Jd,Ji],[Jk,Jj,Je,Jb,Jp,Ja,Jd,Jf],[Jk,Jj,Je,Jb,Jq,Ja,Jd,Jf],[Jk,Jj,Je,Jb,Ja,JJ,Jd,Jf],[Jk,Jj,Je,Jb,Ja,JK,Jd,Jf],[Jk,Jj,Je,Jb,Ja,Jd,Jl,Jf],[Jk,Jj,Je,Jb,Ja,Jd,JG],[Jk,Jj,Je,JF,Ja,Jd,Jf],[Jk,Jj,Je,Ja,Jd,Ji],[Jk,Jj,Jb,Ja,Jd,Jg,Jf],[Jk,Q6,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Jn,Je,Jc,Ja,Jz,Jd,Jf],[Jk,Jn,Je,Jc,Ja,Jd,Ji],[Jk,Jn,Jc,Jb,Ja,Jd,Jg,Jf],[Jk,Q7,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Kp,Je,Jc,Jb,Ja,Jd,Jf],[Jk,J2,Jc,Jb,Ja,Jd,Jg,Jf],[Jk,J3,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Js,Je,Jb,JF,Ja,Jd,Jf],[Jk,Js,Je,Jb,Ja,JJ,Jd,Jf],[Jk,Js,Je,Jb,Ja,Jz,Jd,Jf],[Jk,Js,Je,Jb,Ja,Jd,Ji],[Jk,Ve,Je,Jb,Ja,Jz,Jd,Jf],[Jk,J4,Je,Jh,Jb,Ja,Jf],[Jk,Je,Jh,Jb,Jq,Jd,Jf],[Jk,Je,Jh,Jb,Ja,JJ,Jd,Jf],[Jk,Je,Jh,Jb,Ja,Jz,Jd,Jf],[Jk,Je,Jh,Jb,Ja,Jd,Jl,Jf],[Jk,Je,Jh,Jb,Ja,Jd,JN],[Jk,Je,Jh,Jb,Ja,Jd,Ji],[Jk,Je,Jh,Jb,Ja,Jy,Jf],[Jk,Je,Jh,Jb,JJ,Jd,Jf],[Jk,Je,Jh,Jb,Jd,Jl,Jf],[Jk,Je,KB,Jb,Ja,Jz,Jd,Jf],[Jk,Je,KB,Jb,Ja,Jd,Jf],[Jk,Je,Jo,Jb,Ja,Jd,Jf],[Jk,Je,Jc,Jb,VG,Ja,Jd,Jf],[Jk,Je,Jc,Jb,Jp,Ja,Jd,Jf],[Jk,Je,Jc,Jb,Jq,Ja,Jd,Ji],[Jk,Je,Jc,Jb,KE,Ja,Jd,Jf],[Jk,Je,Jc,Jb,0xff00ff00ff003300,Ja,Jd,Jf],[Jk,Je,Jc,Jb,Ja,VN,Jd,Jf],[Jk,Je,Jc,Jb,Ja,KQ,Jd,Jf],[Jk,Je,Jc,Jb,Ja,JJ,Jd,Ji],[Jk,Je,Jc,Jb,Ja,JK,Jd,Jf],[Jk,Je,Jc,Jb,Ja,QB,Jd,Jf],[Jk,Je,Jc,Jb,Ja,VV,Jd,Jf],[Jk,Je,Jc,Jb,Ja,0xfff0fff0fffcfffc,Jd,Jf],[Jk,Je,Jc,Jb,Ja,Jd,Kv,Jf],[Jk,Je,Jc,Jb,Ja,Jd,Jl,Ji],[Jk,Je,Jc,Jb,Ja,Jd,J8],[Jk,Je,Jc,Jb,Ja,Jd,JG],[Jk,Je,Jc,Jb,Ja,Jd,JN],[Jk,Je,Jc,Jb,Ja,KF,Jf],[Jk,Je,Jc,Jb,Ja,Jy,Jf],[Jk,Je,Jc,JQ,Ja,Jd,Jf],[Jk,Je,Jc,JF,Ja,Jz,Jd,Jf],[Jk,Je,Jc,JF,Ja,Jd,Ji],[Jk,Je,Jb,Jp,Ja,Jd,Jf],[Jk,Je,Jb,KD,Ja,Jd,Jf],[Jk,Je,Jb,KO,Ja,Jd,Jf],[Jk,Je,Jb,JM,Ja,Jd,Jf],[Jk,Je,Jb,Jv,Jq,Ja,Jd,Jf],[Jk,Je,Jb,Jv,Ja,JJ,Jd,Jf],[Jk,Kx,Jc,Jb,Ja,Jd,Jf],[Jk,Ky,Jc,Jb,Ja,Jd,Jf],[Jk,Jh,JE,Jb,Ja,Jd,Jf],[Jk,Jh,Jb,Ja,Jd,Jg,Jf],[Jk,Jc,JE,Jb,Ja,Jd,Jf],[Jk,Jc,Jb,Ks,Ja,Jd,Jg,Jf],[Jk,Jc,Jb,Jq,Ja,Jd,Jg,Jf],[Jk,Jc,Jb,Ja,JJ,Jd,Jg,Jf],[Jk,Jc,Jb,Ja,Jz,Jd,Jg,Jf],[Jk,Jc,Jb,Ja,Jd,Qa,Jg,Jf],[Jk,Jc,Jb,Ja,Jd,Jg,Ji],[Jk,Jc,Jb,Ja,Jg,J7,Jf],[Jk,Jc,Jb,Ja,Jg,Jl,Jf],[3486306252,Jn,Je,Jc,Jb,Ja,Jd,Jf],[4042326000,Je,Jc,Jb,Ja,Jd,Jf],[4043108604,Je,Jc,Jb,Ja,Jd,Jf],[QP,Jj,Je,Jc,Jb,Ja,Jd,Jf],[QP,Je,Jc,Jb,Ja,Jd,Jf],[4092654576,Je,Jc,Jb,Ja,Jd,Jf],[4227922944,Je,Jc,Jb,Ja,Jd,Jf],[4243651824,Je,Jc,Jb,Ja,Jd,Jf],[QS,Je,Jh,Jb,Ja,Jd,Jf],[4278233600,Jc,Jb,Ja,Jd,Jg,Jf],[4278242304,Je,Jc,Jb,Ja,Jd,Jf],[Jm,J0,Jc,Jb,Ja,Jd,Jg],[Jm,Kj,Jc,Jb,Ja,Jg,Jf],[Jm,Jt,Je,Jc,Jb,Ja,Jd,Ji],[Jm,Q5,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Jj,Je,Jc,Jb,Ja,Jd,JA],[Jm,Jj,Je,Jc,Ja,Jd,Ji],[Jm,Jj,Jc,Jb,Ja,Jd,Jg,Jf],[Jm,0x0c0c0c0c0f0c0f0c,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Ko,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Jn,Je,Jc,Jb,Jd,Jl,Jf],[Jm,Jn,Je,Jc,Ja,Jd,Ji],[Jm,Jn,Jc,Jb,Ja,Jd,Jg,Jf],[Jm,KK,Je,Jc,Jb,Ja,Jd,Jf],[Jm,J2,Jc,Jb,Ja,Jd,Jg,Jf],[Jm,Qi,Je,Jc,Jb,Ja,Jd,Jf],[Jm,J3,Je,Jc,Jb,Ja,Jd,Jf],[Jm,KY,Je,Jc,Jb,Ja,Jd],[Jm,KL,Je,Jb,Ja,Jd,Jf],[Jm,Je,JV,Jc,Jb,Ja,Jd,Jf],[Jm,Je,Jh,Jc,Jb,Jd,Jl,Jf],[Jm,Je,Jo,Jc,Jb,Ja,Jd,Jf],[Jm,Je,Jo,Jb,Ja,Jd,Jf],[Jm,Je,Jc,Jb,J6,Ja,Jd,Jf],[Jm,Je,Jc,Jb,Ja,Jd,Jl,Ji],[Jm,Je,Jc,Jb,Ja,Jd,J9],[Jm,Je,Jc,Jb,Ja,Jd,KH],[Jm,Je,Jc,Jb,Ja,Jd,JN],[Jm,Je,Jc,Jb,Ja,KF,Jf],[Jm,Je,Jc,Jb,Ja,Jy,Jf],[Jm,Je,Jc,JQ,Ja,Jd,Jf],[Jm,Je,Jc,J5,Ja,Jd,Ji],[Jm,Ky,Jc,Jb,Ja,Jd,Jf],[Jm,Jh,Jc,Jb,Ja,Jd,Jg,Jf],[Jm,KM,Jc,Jb,Ja,Jd,Jg,Jf],[Jm,Jc,JE,Jb,Ja,Jd,Jf],[Jm,Jc,Jb,Ja,Jd,QC,Jg,Jf],[Jm,Jc,Jb,Ja,Jd,Jg,Ji],[Jm,Jc,Jb,Ja,VY,Jg,Jf],[Jm,Jc,Jb,Ja,Jg,J7,Jf],[Jm,Jc,Jb,Ja,Jg,Jl,Jf],[QT,Jj,Je,Jc,Jb,Ja,Jd,Jf],[QT,Je,Jc,Jb,Ja,Jd,Jf],[KI,Jn,Je,Jc,Jb,Ja,Jd,Jf],[KI,Je,Jh,Jb,Ja,Jd,Jf],[KI,Je,Jc,Jb,Ja,Jd,Ji],[KU,Jn,Je,Jc,Ja,Jd,Jf],[KU,Jc,Jb,Ja,Jd,Jg,Jf],[J0,JL,Jc,Jb,Ja,Jd,Jf],[J0,Jj,Jc,Jb,Ja,Jd,Jg,Jf],[J0,Jn,Jc,Jb,Ja,Jd,Jg,Jf],[J0,Jh,Jc,Jb,Ja,Jd,Jg,Jf],[Qd,Jn,Je,Jc,Jb,Ja,Jd,Jf],[Qd,Je,Jc,Jb,Ja,Jd,Ji],[QU,Jc,Jb,Ja,Jg,Jf],[J1,Jj,Je,Jc,Jb,Ja,Jd,Jf],[J1,Jn,Je,Jc,Jb,Ja,Jd,Jf],[J1,Je,Jh,Jc,Jb,Ja,Jd,Jf],[J1,Je,Jc,Jb,Ja,Jd,Ji],[J1,Jc,Jb,Ja,Jg,Jf],[KV,Jj,Jc,Jb,Ja,Jg,Jf],[KV,Je,Jc,Jb,Jp,Ja,Jd,Jf],[Kj,Jn,Jc,Jb,Ja,Jg,Jf],[Kj,Jc,Jb,Ja,Jg,Jf,Ji],[0x0000eeaa0000eeaa,Jh,Jc,Jb,Ja,Jd,Jf],[JC,Jt,Je,Jc,Jb,Jd,Jf,Ji],[JC,Jj,Je,Jh,Jb,Jd,Jf],[JC,Jj,Je,Jc,Ja,Jd,Jf,Ji],[JC,Je,JV,Jc,Jb,Ja,Jd,Jf],[JC,Je,Jh,Jc,Jb,Jd,Jf,Ji],[JC,Je,JW,Jc,Jb,Ja,Jd,Jf],[JC,Je,Jc,Jb,JF,Ja,Jd,Jf],[JC,Je,Jc,Jb,Ja,Jd,Jf,JG],[KW,Je,Jc,Jb,Jp,Ja,Jd,Jf],[KW,Je,Jc,Jb,Jp,Jd,Jf],[Jt,Jn,Je,Jc,Ja,Jd,Jf,Ji],[Jt,Js,Je,Jb,Ja,Jd,Jf,Ji],[Jt,Je,Jh,Jb,Ja,Jd,Jf,Ji],[Jt,Je,Jc,Jb,J5,Ja,Jd,Jf],[Jt,Je,Jc,Jb,Jp,Ja,Jd,Jf],[Jt,Je,Jc,Jb,Jp,Jd,Jf],[Jt,Je,Jc,Jb,Jq,Ja,Jd,Jf],[Jt,Je,Jc,Jb,Jq,Jd,Jf],[Jt,Je,Jc,Jb,Ja,Jd,Jf,J9],[Jt,Je,Jc,Jb,Ja,Jd,Jf,QG],[Jt,Je,Jc,Jb,Ja,Jd,J8,Ji],[Jt,Je,Jc,Jb,Jd,Jl,Jf,Ji],[Jt,Je,Jc,J6,Ja,Jd,Jf,Ji],[Jt,Jc,Jb,Ja,Jd,Jg,Jf,Ji],[Jt,Jc,Jb,Jg,Jl,Jf],[JL,Jj,Jc,Jb,Ja,Jd,Jg,Jf],[JL,J2,Jc,Jb,Ja,Jd,Jf],[JL,Jc,Jb,Ja,Jd,Jg,Jf,Ji],[KJ,Je,Jc,Jb,Ja,Jd,Jf,Ji],[QZ,Jc,Jb,Ja,Jg,Jf],[Q0,Jc,Jb,Ja,Jg,Jf],[Q1,Je,JV,Jb,Ja,Jd,Jf],[JD,J4,Je,Jc,Jb,Ja,Jf],[JD,Je,JV,Jb,Ja,Jd,Jf],[JD,Je,Jc,Jb,Jp,Jd,Jf],[JD,Je,Jc,Jb,VJ,Ja,Jf],[JD,Je,Jc,Jb,Qx,Ja,Jd],[JD,Je,Jc,Jb,Ja,JK,Jd,Jf],[JD,Je,Jc,Jb,Ja,Jd,Jl,Jf],[JD,Je,Jc,Jb,Ja,Jd,JS],[JD,Je,Jc,Jb,Ja,KG,Jf],[JD,Je,Jc,Jb,Ja,Jy,Jf],[JD,Je,Jc,Jb,JK,Jd,Jf],[JD,Je,Jc,JM,Ja,Jd,Jf],[JD,Je,Jc,Ja,Jd,Jf,Ji],[JD,Je,VA,Jb,Ja,Jd,Jf],[JD,Je,Jb,Ja,Jd,Jf,JP],[JD,Kz,Jc,Jb,Ja,Jd,Jf],[JD,Jc,JE,Jb,Ja,Jd,Jf],[JD,Jc,Jb,Ja,Jd,Jg,Jf],[0x0c0c08080c0c0808,Jc,Jb,Ja,Jd,Jg,Jf],[KX,Je,Jo,Jb,Ja,Jd,Jf],[KX,Je,Jc,Jb,Ja,Jd,Jf],[Q5,Je,Jc,Jb,Ja,Jd,Jf],[0x0c0c0c0c0c000c00,Je,Jc,Jb,Ja,Jd,Jf],[Jj,Ko,Je,Jc,Jb,Ja,Jd,Jf],[Jj,0x0c0cff0c0c0cff0c,Je,Jc,Jb,Ja,Jd,Jf],[Jj,J2,Jc,Ja,Jd,Jg,Jf],[Jj,Js,Je,Jb,Ja,JK,Jd,Jf],[Jj,Js,Je,Jb,Ja,Jd,Jf,JG],[Jj,Js,Je,Jb,Ja,Jd,Jf,JA],[Jj,Js,Je,Ja,Jd,Jf,Ji],[Jj,Vf,Je,Jb,Ja,Jd,Jf,JA],[Jj,J4,Je,Jh,Jb,Ja,Jf],[Jj,Je,Jh,Jb,Jp,Jd,Jf],[Jj,Je,Jh,Jb,Ja,JK,Jd,Jf],[Jj,Je,Jh,Jb,Ja,Jd,Jl,Jf],[Jj,Je,Jh,Jb,Ja,Jd,Jf,JA],[Jj,Je,Jh,Jb,Ja,Jy,Jf],[Jj,Je,Jh,Jb,JK,Jd,Jf],[Jj,Je,Jh,Jb,Jd,Jl,Jf],[Jj,Je,Jh,JM,Ja,Jd,Jf],[Jj,Je,Jh,Ja,Jd,Jf,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 265) (nx := stop_x_6) (decHints stop_P 1982 [0xb8d012406f15b4cf,0xdf8da570df37317a,0x10f41dfc41df8d41,0x0a130f12606c0f34,0x317101413130510b,0xa61df134be2f5bf1,0x70dfb61df134b52f,0x77f6197ffb013109,0xa7ffb00bf7bfb031,0x40f451df0120b07b,0x897f431077f2b431,0xdf058b61df010bbb,0xf4a1df8010127f91,0x70df64b440f55a1d,0x230343434350f4df,0x4bbb4d52b3a1df03,0x434e91df056d2b9c,0x349d9b39b4380df5,0xb19b3601180df0bb,0xf3fbd3bb9bf70dfc,0x4163b40db564b3b7,0x2f11b151f60f3b79,0x6bf7160166b0af16,0x7cf16bcaf16c0f14,0x1df4b3bffb03b2c1,0x1df17a0df1b6a0d4,0x51df0b03b0166bb5,0x1067cf31b1f2c3cc,0x1df10b10660f1494,0xf10b1016216cafd5,0x1df165b1661fe51d,0x17bfc0f38f41dfe4,0xf3b51dfd51df3b64,0xf14db32c143b2cf3,0xf1473b1b6066bf7b,0xdf161b60603f681d,0xf801210152f14fa1,0x387b1f12a1df1a1d,0xb1bd91df0189c0f7,0x0b1081bab1311b1a,0x27ab55f0114fbaf1,0x51df141017364f17,0xb13f0f171ab2c5cf,0xcd3b43b3ab26f341,0xa170f692f1bab3b3,0xa39f10170f9161b1,0x5c92fab1319f009f,0xf1276f34dd2b7b17,0x3f74f194231314a2,0x01f7b4bc1f6f4f92,0xf5f49f76b80f7bdc,0xf4f1274f2b10f11f,0xfc1f01f60f141b2b,0x3f23f80fdd142486,0x1470f10f121f4244,0x1f21f2b173f2be6f,0x533f107f534b3b41,0x11df14651dd56fcf,0x2b4b54b51ab2b056,0xb3406b53c133f7b5,0x352b5d1f2b3c5ab2,0xb157b3153f7b3151,0x0360171616db8015,0x763e1f7af1a7b35f,0x51f16413dd1db161,0x13176151f1617101,0x2b2fa5f8a31dfa5f,0xb7315015c351a5f1,0x7363f17a155f014d,0xfa2f4c17bbc95951,0x632c4b517bc1f985,0xf3106fa0601312ca,0x1f4b94b316014b97,0x534b7b4ba7f57b10,0xf21bf16b317c7b09,0x31010db513110f31,0xb31eb6131030bfdb,0xb821860db763b60d,0xf3b4741763b63bfd,0xf73f4c64b5131485,0xb4b7b2b43f7be90d,0x611b61653f2b7b27,0xb7b632b1e5f162b1,0xdb318a61df011b12,0xf6db1b6124f31860,0xba71df8210141724,0xcd871bb2fe1f1832,0xffbfa171b11b60db,0xf8d2c10ab1ab891d,0xab310a2c1ab1e60d,0x1bab3100a1df5145,0xf12991df343841ab,0x0b1df13431f51321,0x5ab6b3aba91df014,0x13f1ab1ab1ab2421,0x91df0b1f40f781df,0xe1f11f2f0fab1abc,0xd1fab25b63fabb2f,0x4b71fab1ab71f31f,0x2b0db939bb54b361,0x939bb639bb24b131,0xfbb3b2609c0f3410,0x3b312db2013939c0,0x01410c70dfa0a3a0,0x3a0a303ba03b303b,0xf3030306a0df5302,0xf394b02f14b0150d,0x39460fccfe4f3169,0x0df30318b2179f39,0xfd369f9134b59189,0x6f64b9f60c83f90f,0x3050454683fa0f41,0x3c34b54b90fa0f5b,0x380df034e9f1b3c5,0xfb8f6b56b31013c1,0x8f3980df5bb03bb0,0x3a94f01216f14b06,0x121a430a3f401212,0xfa12f0fb0750f9af,0x02f15150f1ff2f84,0x483f3f1f22f05b6b,0xeb163b2926343b0f,0x090972103b9bb03b,0x103b9bb6343939bb,0x94fa4393fa01012c,0x0909011b10a011b1,0x22fa0f3b3034343a,0x05b71f3b305b3b34,0x3b6b3b03b123b71f,0x381df2b1f40403b0,0x4f05b04d881df13f,0x22fb8f90f12fa3f9,0x4b37b4b0d05b071f,0xb39c4b3b303bbb3b,0x332f60626d47f654,0xb3069054b32f3034,0xe8f1b048fa040a02,0x92f48f0a40a7c09d,0x537c1a00bb70dfa0,0x537c38b33b430343,0x0f60df43c2f1b054,0xf1b0771dfa2137c1,0x17c17c11ccda34b3,0xdf6b59b519b9a8f5,0x4040b3010b2b0281,0x346b3d2f2137c10b,0xf0b02121a4f36f5b,0x91f3c8f9b435b38c,0xf3b181dff0f3aa4f,0x33b0b5b71fbd981d,0x6f03b30b308cfd2f,0x71f05b0c8f71f0b3,0x4f012b8b59f26b0b,0xaa70df2b1212b8bb,0x350505fb2b025b4f,0xb239b588f588f507,0x50df88f588f39b39,0xcaddb9b036a0df31,0x191b1981b171b011,0x513121831570f868,0xdf10741df8373151,0x537f7dcf4bdaf641,0xb5157fe3f8af4063,0x4b310363805659c4,0xf31361dfe3f57f9c,0x1361df9c8af10146,0x2a046f143439b6b5,0x1589f0846f102010,0x78fd8f56f8bf8fa4,0xf9d66f0a3c0ac010,0x00b3a0dfa0ad8f78,0x1b9b48f434346b5a,0xc71df6b84343b59d,0x72f3b10aa1df6b0b,0x85ba81dfb71df06b,0xf55b0b5b08081f2b,0x162f11b161f2b15a,0xf1b80989085bf9f6,0xdf715beaf601aa0d,0xaf1630f6e5f74e61,0xdfa0741dffb085bf,0x551df4c0b094b251,0x1f61df30f5142f5b,0x610b1084eaf87f86,0x1610b10faf87f821,0x841df1851f2bf66b,0x6546468e5f905daf,0x30f8462b4c5af5dd,0x1dff61df2b1b6061,0xf581df61b60947e6,0xdf8012101e2f1824,0x2b1540cf391df291,0xb1b091df012b742f,0x10b1081b8b581b18,0x7f2faaf7278b45f0,0xf88b4c141085bcf1,0x840175d4f174651d,0xe4f7b3830f195c79,0xf3152b8b17f58b10,0x315d8f8b58b2b5c3,0x6b137b96f375733b,0xa5908719172db801,0xb67f092a6f131df1,0x2f8961f8710161f7,0x4f86af54f1751797,0x517254f854f1b6f5,0x0000098460f73878]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jj,Je,Jo,Jb,Ja,Jd,Jf],[Jj,Je,KC,Jb,Ja,Jd,Jf],[Jj,Je,KC,Jb,Ja,Jd,Jf,JA],[Jj,Je,Jc,Jb,Kr,Ja,Jd,Jf],[Jj,Je,Jc,Jb,Qv,Ja,Jd,Jf],[Jj,Je,Jc,Jb,0xff00f300ff00f300,Ja,Jd,Jf],[Jj,Je,Jc,Jb,Jq,Ja,Jd,Jf],[Jj,Je,Jc,Jb,KE,Ja,Jd,Jf],[Jj,Je,Jc,Jb,Ja,KQ,Jd,Jf],[Jj,Je,Jc,Jb,Ja,JJ,Jd,Jf],[Jj,Je,Jc,Jb,Ja,VO,Jd,Jf],[Jj,Je,Jc,Jb,Ja,Jd,Jf,V5],[Jj,Je,Jc,Jb,Ja,Jd,Jf,Xd],[Jj,Je,Jc,Jb,Ja,Jd,Jf,0xffffffffff0cff0c],[Jj,Je,Jc,Jb,Ja,Jd,JS],[Jj,Je,Jc,Jb,Ja,Jd,JG,JA],[Jj,Je,Jc,Jb,Ja,KG,Jf],[Jj,Je,Jc,Jb,Ja,Jy,Jf],[Jj,Je,Jc,JF,Ja,Jd,Jf],[Jj,Je,Jc,J6,Ja,Jd,Jf],[Jj,Je,Jc,Jp,Ja,Jd,Jf,Ji],[Jj,Je,Jc,JM,Ja,Jd,Jf],[Jj,Je,Jc,Ja,JK,Jd,Jf,Ji],[Jj,Je,Jc,Ja,Jd,Jl,Jf,Ji],[Jj,Je,Jc,Ja,Jd,JG,Ji],[Jj,Je,Jb,Jp,Ja,Jd,Jf,JP],[Jj,Je,Jb,Jq,Ja,Jd,Jf],[Jj,Je,Jb,K6,Ja,Jd,Jf],[Jj,Je,Jb,Ja,JK,Jd,Jf,JP],[Jj,Je,Jb,Ja,Jd,Jf,KH],[Jj,Je,Jb,Ja,Jd,Jf,JN],[Jj,Kx,Jc,Jb,Ja,Jd,Jf],[Jj,Kz,Jc,Jb,Ja,Jd,Jf],[Jj,Jh,JE,Jb,Ja,Jd,Jf],[Jj,Jh,Jb,Ja,Jd,Jg,Jf],[Jj,Jc,JE,Jb,Ja,Jd,Jf],[Jj,Jc,Jb,Jp,Ja,Jd,Jg,Jf],[Jj,Jc,Jb,K4,Ja,Jd,Jg,Jf],[Jj,Jc,Jb,Ks,Ja,Jd,Jg,Jf],[Jj,Jc,Jb,Ja,JK,Jd,Jg,Jf],[Jj,Jc,Jb,Ja,Jd,Jg,Jf,JA],[Jj,Jc,Jb,Ja,Jg,Jl,Jf],[Jj,Jc,Jb,Ja,Jg,Jf,Ka],[Jj,Jc,Ja,Jd,Jg,Jf,Ji],[Ko,Je,Jc,Jb,Ja,Jd,Jf],[0x0f000a000f000a00,Jc,Jb,Ja,Jd,Jg,Jf],[0x0f000c000f000c00,Je,Jc,Jb,Ja,Jd,Jf],[Q6,Je,Jc,Jb,Ja,Jd,Jf],[0x0f000f000c000c00,Je,Jc,Jb,Ja,Jd,Jf],[Jn,Kp,Je,Jc,Jb,Ja,Jd,Jf],[Jn,J2,Jc,Ja,Jd,Jg,Jf],[Jn,KL,Je,Jb,Ja,Jd,Jf],[Jn,Je,Jh,Jc,Jb,Jd,Jl,Jf],[Jn,Je,Jo,Jc,Jb,Ja,Jd,Jf],[Jn,Je,Jo,Jb,Ja,Jd,Jf],[Jn,Je,JW,Jc,Jb,Ja,Jd,Jf],[Jn,Je,Jc,Jb,Ja,Jd,Jf,J8],[Jn,Je,Jc,Jb,Ja,Jd,JS],[Jn,Je,Jc,Jb,Ja,KG,Jf],[Jn,Je,Jc,Jb,Ja,Jy,Jf],[Jn,Je,Jc,J5,Ja,Jd,Jf],[Jn,Je,Jc,KD,Ja,Jd,Jf],[Jn,Je,Jc,JM,Ja,Jd,Jf],[Jn,Je,Jc,Ja,Jd,Jl,Jf,Ji],[Jn,Je,Jc,Ja,Jd,J9,Ji],[Jn,Kz,Jc,Jb,Ja,Jd,Jf],[Jn,Jh,Jc,Jb,Ja,Jd,Jg,Jf],[Jn,KM,Jc,Jb,Ja,Jd,Jg,Jf],[Jn,Jc,JE,Jb,Ja,Jd,Jf],[Jn,Jc,Jb,Qu,Ja,Jd,Jg,Jf],[Jn,Jc,Jb,Ja,V1,Jg,Jf],[Jn,Jc,Jb,Ja,Jg,Jl,Jf],[Jn,Jc,Jb,Ja,Jg,Jf,Ka],[Jn,Jc,Ja,Jd,Jg,Jf,Ji],[Q7,Je,Jc,Jb,Ja,Jd,Jf],[Kp,Je,Jc,Jb,Ja,Jd,Jf],[KK,Je,Jh,Jb,Ja,Jd,Jf],[KK,Je,Jc,Ja,Jd,Jf,Ji],[J2,Jh,Jc,Jb,Ja,Jd,Jg,Jf],[Qi,Je,Jc,Ja,Jd,Jf,Ji],[J3,Je,Jh,Jc,Jb,Ja,Jd,Jf],[J3,Je,Jc,Ja,Jd,Jf,Ji],[J3,Jc,Jb,Ja,Jg,Jf],[0x0f0f0f0f00000f00,Je,Jc,Jb,Ja,Jd,Jf],[0x0f0f0f0f000c000c,Je,Jc,Jb,Ja,Jd,Jf],[0x0f0f0f0f03000300,Je,Jc,Jb,Ja,Jd,Jf],[0x0f0f0f0f0c000c00,Je,Jc,Jb,Ja,Jd,Jf],[Va,Je,Jh,Jb,Ja,Jd,Jf],[KY,Jc,Jb,Ja,Jd,Jg,Jf],[Vb,Jc,Jb,Ja,Jg,Jf],[0x30fc30fc30fc30fc,Je,Jh,Jb,Ja,Jd,Jf],[Js,Je,JV,Jb,Ja,Jd,Jf],[Js,Je,JW,Jb,Ja,Jd,Jf],[Js,Je,Jb,JF,Ja,Jd,Jf],[Js,Je,Jb,J6,Ja,Jd,Jf],[Js,Je,Jb,Ja,Jd,Jf,J8],[Js,Je,Jb,Ja,Jd,Jf,JG],[0x330033003300ff00,Je,Jc,Jb,Ja,Jd,Jf],[0x33003f0033003f00,Je,Jc,Jb,Ja,Jd,Jf],[KL,Je,Jb,Ja,Jd,Jf,Ji],[Kq,Je,Jh,Jb,Ja,Jd,Jf],[Kq,Je,Jb,Ja,Jd,Jf],[J4,Je,Jh,Jc,Jb,Ja,Jf,Ji],[J4,Je,Jc,Jb,JM,Ja,Jf],[J4,Je,Jc,Jb,Ja,Jf,JN],[J4,Jh,Jc,JE,Jb,Ja,Jf],[J4,Jc,JE,Jb,Ja,Jf],[Ju,Jh,Jc,Jb,Ja,Jd,Jg,Jf],[Ju,Jh,Jc,Jb,Ja,Jd,Jf],[Ju,Jc,Jb,Ja,Jd,Jg,Jf],[Ju,Jc,Jb,Ja,Jd,Jf],[0x33ff33ff00cc00cc,Je,Jh,Jb,Ja,Jd,Jf],[Je,Vn,Jc,Jb,Ja,Jd,Jf],[Je,0xc0c0c0c0c0ccc0cc,Jc,Jb,Ja,Jd,Jf],[Je,0xc0c0c0c0ccc0ccc0,Jc,Jb,Ja,Jd,Jf],[Je,Vo,Jc,Jb,Ja,Jd,Jf],[Je,0xc0c0ccc0c0c0ccc0,Jc,Jb,Ja,Jd,Jf],[Je,JV,Jh,Jb,Ja,Jd,Jf],[Je,JV,Jc,Jb,Ja,Jd,Jl,Jf],[Je,JV,Jc,Jb,Ja,Jd,Jf,J9],[Je,JV,Jc,Jb,Ja,Jd,Jf,JA],[Je,JV,Jc,Ja,Jd,Jf,Ji],[Je,Jh,K0,Jb,Ja,Jd,Jf],[Je,Jh,Jo,Jb,Ja,Jy,Jf],[Je,Jh,JW,Jb,Ja,Jd,Jf],[Je,Jh,K1,Jb,Ja,Jd,Jf],[Je,Jh,Jc,Jb,Jp,Jd,Jf],[Je,Jh,Jc,Jb,Jq,Jd,Jf],[Je,Jh,Jc,Jb,Ja,Jd,Jf,Qc],[Je,Jh,Jc,Jb,Ja,Jd,JS],[Je,Jh,Jc,Jb,Ja,KF,Jf],[Je,Jh,Jc,Jb,Ja,KG,Jf],[Je,Jh,Jc,Jb,Ja,Jy,Jf,Ji],[Je,Jh,Jc,Jb,JJ,Jd,Jf],[Je,Jh,Jc,Jb,JK,Jd,Jf],[Je,Jh,Jc,Jb,Jd,Jl,Jf,Ji],[Je,Jh,Jc,JQ,Ja,Jd,Jf],[Je,Jh,Jb,JF,Ja,Jd,Jf],[Je,Jh,Jb,J6,Ja,Jd,Jf],[Je,Jh,Jb,JM,Ja,Jd,Jf,JP],[Je,Jh,Jb,Jv,Ja,Jd,Jf,JN],[Je,Jh,Jb,Jv,Ja,Jd,Jf,JA],[Je,Jh,Jb,Jv,Ja,Jy,Jf],[Je,Jh,Jb,Ja,JR,Jd,Jf,Ji],[Je,Jh,Jb,Ja,Jz,Jd,Jf,JP],[Je,Jh,Jb,Ja,Jd,Jf,J8],[Je,Jh,Jb,Ja,Jd,Jf,JG],[Je,Jh,Jb,Ja,Jy,Jf,JP],[Je,Vr,Jc,Jb,Ja,Jd,Jf],[Je,Vs,Jc,Jb,Ja,Jd,Jf],[Je,KB,Jb,Ja,Jd,Jf,JP],[Je,Vv,Jc,Jb,Ja,Jd,Jf,Ji],[Je,Jo,Jc,Jb,Ja,Jd,Jf,Ji],[Je,Jo,Jb,Km,Ja,Jd,Jf],[Je,Jo,Jb,Ja,Jd,Jf,Kn],[Je,Jo,Jb,Ja,Jd,Jf,Ji],[Je,Vw,Jc,Jb,Ja,Jd,Jf],[Je,Vx,Jc,Jb,Ja,Jd,Jf],[Je,0xcccccccc0000cc00,Jc,Jb,Ja,Jd,Jf],[Je,0xcccccccc000c000c,Jc,Jb,Ja,Jd,Jf],[Je,JW,Jc,Jb,J5,Ja,Jd,Jf],[Je,JW,Jc,Jb,Ja,Jz,Jd,Jf],[Je,JW,Jc,Jb,Ja,Jd,Jl,Jf],[Je,JW,Jc,Jb,Ja,Jd,Ji],[Je,0xcccccccc0c000c00,Jc,Jb,Ja,Jd,Jf],[Je,0xccccccccc0ccc0cc,Jc,Jb,Ja,Jd,Jf],[Je,KC,Jb,Jv,Ja,Jd,Jf],[Je,0xccccccccccc0ccc0,Jc,Jb,Ja,Jd,Jf],[Je,Jc,0xf000f000f000ff00,Jb,Ja,Jd,Jf],[Je,Jc,0xf000f000f300f300,Jb,Ja,Jd,Jf],[Je,Jc,0xf000f000fc00fc00,Jb,Ja,Jd,Jf],[Je,Jc,0xf000f300f000f300,Jb,Ja,Jd,Jf],[Je,Jc,Jb,0xf0f0f0f0f0fcf0fc,Ja,Jd,Jf],[Je,Jc,Jb,JQ,Ja,Jd,Jf],[Je,Jc,Jb,JF,Jq,Ja,Jd,Jf],[Je,Jc,Jb,JF,Ja,JJ,Jd,Jf],[Je,Jc,Jb,JF,Ja,Jd,Jl,Jf],[Je,Jc,Jb,J5,Ja,Jd,Jl,Jf],[Je,Jc,Jb,VD,Ja,Jd,Jf],[Je,Jc,Jb,0xf0f0f0f0fffffcfc,Ja,Jd,Jf],[Je,Jc,Jb,VF,Ja,Jd,Jf],[Je,Jc,Jb,J6,Ja,Jd,Jf,J8],[Je,Jc,Jb,0xf0ffc0ccf0ffc0cc,Ja,Jd,Jf],[Je,Jc,Jb,0xf0fff0fcf0fff0fc,Ja,Jd,Jf],[Je,Jc,Jb,0xf0fff0ffc0ccc0cc,Ja,Jd,Jf],[Je,Jc,Jb,0xf0fff0fff0fcf0fc,Ja,Jd,Jf],[Je,Jc,Jb,VH,Ja,Jd,Jf],[Je,Jc,Jb,Jp,Ja,JK,Jd,Jf],[Je,Jc,Jb,Jp,Ja,Jd,V0,Jf],[Je,Jc,Jb,Jp,Ja,Jd,V3,Jf],[Je,Jc,Jb,Jp,Ja,Jd,Jl,Jf],[Je,Jc,Jb,Jp,Ja,Jd,Jf,JG],[Je,Jc,Jb,Jp,Ja,Jd,Jf,Ka],[Je,Jc,Jb,KD,Ja,Jd,Jf,JA],[Je,Jc,Jb,Kr,Ja,Jd,Jf],[Je,Jc,Jb,Qv,Ja,Jd,Jf],[Je,Jc,Jb,0xf3f3f3f3f3f0f3f0,Ja,Jd,Jf,JA],[Je,Jc,Jb,KO,Ja,0xfffffc00fffffc00,Jf],[Je,Jc,Jb,JM,Ja,Jd,Jl,Jf],[Je,Jc,Jb,JM,Ja,Jd,Jf,JN],[Je,Jc,Jb,JM,Ja,Jd,Jf,JA],[Je,Jc,Jb,JM,Ja,Jy,Jf],[Je,Jc,Jb,0xfcfcf0fcfcfcf0fc,Ja,Jd,Jf],[Je,Jc,Jb,Km,Ja,Jd,Jf],[Je,Jc,Jb,0xfcfcfcfc00fc00fc,Ja,Jd,Jf],[Je,Jc,Jb,0xfcfcfcfcf0fcf0fc,Ja,Jd,Jf],[Je,Jc,Jb,0xfcfcfcfcfc00fc00,Ja,Jd,Jf],[Je,Jc,Jb,0xfcfcfcfcfcf0fcf0,Ja,Jd,Jf],[Je,Jc,Jb,VL,Ja,Jd,Jf],[Je,Jc,Jb,KP,Ja,Jd,Jf,Ji],[Je,Jc,Jb,0xff00ff0000000f00,Ja,Jd,Jf],[Je,Jc,Jb,0xff00ff0000003300,Ja,Jd,Jf],[Je,Jc,Jb,0xff00ff0003000300,Ja,Jd,Jf],[Je,Jc,Jb,0xff00ff000c000c00,Ja,Jd,Jf],[Je,Jc,Jb,Jq,Ja,JJ,Jd,Jf],[Je,Jc,Jb,Jq,Ja,Jd,VX,Jf],[Je,Jc,Jb,Jq,Ja,Jd,J7,Jf],[Je,Jc,Jb,Jq,Ja,Jd,V4,Jf],[Je,Jc,Jb,Jq,Ja,Jd,Jl,Jf],[Je,Jc,Jb,Jq,Ja,Jd,Ji],[Je,Jc,Jb,K6,Ja,0xffffff00ffffcc00,Jf],[Je,Jc,Jb,KE,Ja,Jd,Jf],[Je,Jc,Jb,Ja,JK,Jd,Jf,JG],[Je,Jc,Jb,Ja,QB,Jd,Jf],[Je,Jc,Jb,Ja,0xfff0fff0ccc0ccc0,Jd,Jf],[Je,Jc,Jb,Ja,VV,Jd,Jf],[Je,Jc,Jb,Ja,0xfff0fff0fcf0fcf0,Jd,Jf],[Je,Jc,Jb,Ja,Jz,Jd,Jf,KH],[Je,Jc,Jb,Ja,Jz,Jd,Jf,0xffffffff33303330],[Je,Jc,Jb,Ja,Jz,Jd,Jf,JN],[Je,Jc,Jb,Ja,Jd,0xffffcccc00ff00cc,Jf],[Je,Jc,Jb,Ja,Jd,Kv,Jf],[Je,Jc,Jb,Ja,Jd,Jl,Jf,JG],[Je,Jc,Jb,Ja,Jd,Jl,Jf,J9],[Je,Jc,Jb,Ja,Jd,Jl,Jf,JN],[Je,Jc,Jb,Ja,Jd,Jf,0xffffffff000c000c]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 265) (nx := stop_x_6) (decHints stop_P 1761 [0x6f172745f018b4cf,0x123c233b9801472c,0x17b2c64b90672f4b,0x77f6dc1214c4b76f,0xa06054b0bf90514b,0xdb7b06363632159f,0x9860db47986251df,0x7512ba7f48986017,0x3f77bb7f7512b010,0xf7b74b6798910c32,0x38d6f5b561df5380,0x5374584b7f53410f,0x7b0a0dfe6f94b2c9,0x3b76825c8723b86f,0x96f3b7b4b7b3b37b,0xb5bf0db93b7cf839,0x0103f2b986017512,0xf821014871b03f71,0xfa6f8c3f1824971d,0x08971b60db871bb6,0x1b8b1070dfb4f4c1,0x18b18febfa14518b,0x143038b210a4c18b,0x42f26b8b21191df0,0x3fd4f8b18be81df0,0xb6fa6f240f7a1df1,0x6fe0f8b11f2c6f8b,0x1df02b4d2f8b18bd,0x2b8b5b1428f88bf8,0x8f58b88b48b2b284,0x3434d6f21f384343,0xf4b3084b94b890df,0x9fccf4b93890df79,0x01410a052b05a056,0x606545062bdbcb08,0xa050b507f6830f52,0xc35fbcba02b0502b,0x125ac9f01b5f5057,0x3c0121a9d9fcb012,0xcf0fb050f041df70,0x4ff6f01a014fa9fe,0xcbdcf8373b9f14b1,0x121062b3ccb62bdb,0x2b7b502b43690609,0x6f05f5b6b62b0c16,0xccb9545a4f483f5f,0x9fa0451014c162b3,0x011b10a011b1c9f9,0x6b50545a0690603c,0xf242f502be0f52b0,0xd8a1df5b6b06b0d7,0x0f06becfd9f0c9f4,0x2b83836f90f005fe,0x45040402b5b2b040,0x2b4a0f2b05f50545,0x4bb80df4b054b0cb,0x0df611df4b1014b6,0x09fcf4b07f564bb8,0x50c15f9096d531df,0x53c14b34b15f3054,0x1dfa0540671dfa21,0x9b39b45641cc3f81,0xb53c27fcb0212138,0x0b0f91f525f9b456,0xb6be0f09bfd4f56b,0x5027fe0fbd1cf2b0,0x0f0b506bd1f52b0b,0x6cbccb8f02b025fe,0x3b0cb3573b0cb62b,0x7a2761830f57bcb6,0xf5b4a4a02ba05828,0x0b40b50843b0508b,0x5121db631df21404,0xb57b156393136251,0x0563063950530357,0x60cb390307b3cb37,0xdf368fb5f5b5f9b5,0x090fb06090303980,0xdf60c4ff11df9062,0xf9b0637f9000f021,0x7390df316590dfd3,0x33b732b062bdb121,0x91b616162fa1c63b,0x1cac1a11b0206d3f,0x3af11b17ac1bac07,0x1af1ac98f1b018ac,0x43862f1b151382af,0x1b0811df1c11b01b,0x11bb3f081b062fac,0x862fac1bacf721df,0xc99f01ac82f821df,0x1dfac8921df14afa,0xf98f93f08e21dfc2,0x178272331df7d21d,0x8763b40153b608bf,0x17509bf172b89c0f,0x7f8981b141757a57,0x601519c4b5154c0d,0x15e7f0116f7659c5,0x80172abf17a1f080,0x183f7f0181b16017,0x162c1084c94c1080,0x41375f6bb08f12c6,0xbb1730f581df7217,0x01a1f0861f9f2bf8,0x962101a1f0809621,0xf75f136180df9b80,0x0181f7301217490d,0xf720121383bbf015,0x51df8bb17c0f681d,0xc35f151db8610afe,0x57f198af09011b05,0xb1df7275c7fcb3cf,0xb81f1213861dfbb3,0x7f12db29861df21d,0x3086d72f32f615f3,0x5c73db87057fe3f7,0x08262c7f878067f8,0xbfb15b0b71df175d,0x72f17a0c71df6b75,0xcbf49b143856e5f8,0x2121e50df74319b5,0xa9f4bf15e71df1db,0x7f71df8765f12017,0x82084f765f1734bf,0x0df9b7dbf180df9b,0x2ff6f470df65f1e5,0xb9b50f0f1f470dff,0x281df1730181df1d,0xc4b2b93013861730,0x132c0381df901319,0x0f17b17b9f193143,0x05bba13151301733,0x40605b9133c3fb5c,0x0f14db0db3b94b3b,0x064c94c063b2609c,0x3b95db2bfb305fb6,0x585f4b517bf4f2b0,0xdf51781df50157b1,0x49af881df5012170,0xcb2b03b47f5cb095,0x3b981df5cb17c015,0x015cb317361df2b0,0xc64572b4c2b01fb8,0x5fb2b29c05fb8409,0x0195bfb5bfba81df,0x04ca70dfd81df101,0x4f731045fe81df4c,0x80f81df7343b7f67,0x1df4cb5f8b5c9680,0x561dfb5ff5f6af13,0x1df990df8348b64c,0x0db7b361017b3b19,0xdf16261f611b0bdb,0x6513730201515491,0xf1986c7f1db7b631,0x91df1db2ba5db675,0x941db2b012b15105,0x5c1db30151db309c,0x5691df1db3063db3,0x0319b6bb9b3012b1,0x4062c92c066b9131,0x2609847072b94b2b,0x0a91df10101630f9,0x02c570dfb91df101,0x91df1055fc91df2c,0x7b186f76f9290df9,0xf82982870b707416,0x109704bf91df970d,0xfc80df64b3733b7b,0x895738017b2b0a1d,0x962b7b65cb2b95cb,0xf2cab010395c955c,0x168f7ca31df7af49,0x2cab12c68f1bf515,0x3732270df37a1df8,0x1f363041df8a1df0,0x323620239a1df719,11120]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Je,Jc,Jb,Ja,Jd,Jf,0xffffffff00fc00fc],[Je,Jc,Jb,Ja,Jd,Jf,0xffffffff00ff00cc],[Je,Jc,Jb,Ja,Jd,Jf,V6],[Je,Jc,Jb,Ja,Jd,Jf,JS],[Je,Jc,Jb,Ja,Jd,Jf,V7],[Je,Jc,Jb,Ja,Jd,Jf,0xffffffff0f0f0c0c],[Je,Jc,Jb,Ja,Jd,Jf,V9],[Je,Jc,Jb,Ja,Jd,Jf,0xffffffffc0ccc0cc],[Je,Jc,Jb,Ja,Jd,Jf,0xffffffffccc0ccc0],[Je,Jc,Jb,Ja,Jd,Jf,0xffffffffcccc00cc],[Je,Jc,Jb,Ja,Jd,Jf,Xc],[Je,Jc,Jb,Ja,Jd,Jf,Kn],[Je,Jc,Jb,Ja,Jd,Jf,QG],[Je,Jc,Jb,Ja,Jd,Jf,Xd],[Je,Jc,Jb,Ja,Jd,Jf,0xfffffffff3f0f3f0],[Je,Jc,Jb,Ja,Jd,Jf,0xfffffffffc00fc00],[Je,Jc,Jb,Ja,Jd,Jf,Qc],[Je,Jc,Jb,Ja,Jd,J8,Ji],[Je,Jc,Jb,Ja,Jd,JS],[Je,Jc,Jb,Ja,Jd,JG,JA],[Je,Jc,Jb,Ja,Jd,JG,Ka],[Je,Jc,Jb,Ja,Jd,J9,JP],[Je,Jc,Jb,Ja,Jd,KH,Ji],[Je,Jc,Jb,Ja,Jy,Jf,JN],[Je,Jc,Jb,Ja,Jy,Jf,Ji],[Je,Jc,JQ,Ja,Jd,Jf],[Je,Jc,JF,Ja,Jz,Jd,Jf],[Je,Jc,JF,Ja,Jd,J7,Jf],[Je,Jc,J5,Jv,Ja,Jd,Jf],[Je,Jc,J6,Ja,Jd,Jf,Ji],[Je,Jc,Jp,Ja,Jd,Jf,Ji],[Je,Jc,KD,Ja,Jd,Jf,Ji],[Je,Jb,Jp,Ja,Jd,Jf,JP],[Je,Jb,JM,Ja,Jd,Jf,JP],[Je,Jb,Jv,Jq,Ja,Jd,Jf],[Je,Jb,Jv,Ja,Jd,Jf,JN],[Ky,Jh,Jc,Jb,Ja,Jd,Jf],[0xaaaaeeaaaaaaeeaa,Jh,Jc,Jb,Ja,Jd,Jf],[Kz,Jh,Jc,Jb,Ja,Jd,Jf],[0xc0c0c4c4c0c0c4c4,Jc,Jb,Ja,Jd,Jg,Jf],[JV,Jc,Jb,Ja,Jd,Jg,Jf],[0xcc008800cc008800,Jc,Jb,Ja,Jd,Jg,Jf],[Jh,KM,Jb,Ja,Jd,Jg,Jf],[Jh,Jc,JE,Jb,Ja,Jd,Jf,Ji],[Jh,Jc,JE,Jb,Ja,Jy,Jf],[Jh,Jc,Jb,Ja,Jd,Jg,Jf,Ji],[Jh,Jc,Jb,Ja,Jd,QF,Jf],[Jh,Jc,Jb,Ja,Jg,Jy,Jf],[Jh,Jc,Jb,Ja,Jg,J7,Jf],[Jh,Jc,Jb,Ja,Jg,Jl,Jf],[Jh,Jc,Jb,Ja,Jg,Jf,Ka],[Jh,Jc,Jb,Ja,Jy,QF,Jf],[Jh,Jc,Jb,Jg,Jl,Jf],[Jh,JE,Jb,Jv,Ja,Jd,Jf],[Jh,JE,Jb,Ja,Jd,Jf,JP],[0xcc00cc44cc00cc44,Jc,Jb,Ja,Jd,Jg,Jf],[KB,Jc,Jb,Ja,Jd,Jg,Jf],[KM,Jc,Jb,Ja,Jd,Jg,Jf,Ji],[K0,Jc,Jb,Ja,Jg,Jf],[Jo,Jc,Jb,Ja,Jg,Jf],[Jo,Jb,Ja,Jg,Jf],[0xcccccccc00004444,Jc,Jb,Ja,Jd,Jg,Jf],[JW,Jc,Jb,Ja,Jd,Jg,Jf],[KC,Jc,Jb,Ja,Jd,Jg,Jf],[K1,Jc,Jb,Ja,Jg,Jf],[Jc,JE,Jb,JM,Ja,Jd,Jf],[Jc,JE,Jb,Ja,Jd,Jf,JN],[Jc,JE,Jb,Ja,Jd,Jf,Ji],[Jc,Qq,Jb,Ja,Jd,Jg,Jf],[Jc,Jb,JF,Ja,Jd,Jg,Jf],[Jc,Jb,J5,Ja,Jd,Jg,Jf],[Jc,Jb,VE,Ja,Jd,Jg,Jf],[Jc,Jb,J6,Ja,Jd,Jg,Jf],[Jc,Jb,Qu,Ja,Jd,Jg,Jf],[Jc,Jb,0xf0fff0faf0fff0fa,Ja,Jd,Jg,Jf],[Jc,Jb,Jp,Ja,Jd,Jg,Jf],[Jc,Jb,K4,Ja,Jd,Jg,Jf],[Jc,Jb,KO,0xfeaafeaafeaafeaa,Ja,Jd,Jf],[Jc,Jb,JM,Ja,Jd,Jg,Jf],[Jc,Jb,Ks,Ja,Jd,Jg,Jf,Ji],[Jc,Jb,Qz,Ja,Jd,Jg,Jf],[Jc,Jb,Jq,Ja,Jd,Jg,Jf],[Jc,Jb,K6,Ja,0xffaaffaaeeaaeeaa,Jd,Jf],[Jc,Jb,Ja,Jd,QC,Jg,Jf],[Jc,Jb,Ja,Jd,Qa,Jg,Jf],[Jc,Jb,Ja,Jd,Jg,Jf,J8],[Jc,Jb,Ja,Jd,Jg,Jf,0xffffffff00ff00aa],[Jc,Jb,Ja,Jd,Jg,Jf,JG],[Jc,Jb,Ja,Jd,Jg,Jf,J9],[Jc,Jb,Ja,Jd,Jg,Jf,V8],[Jc,Jb,Ja,Jd,Jg,Jf,JN],[Jc,Jb,Ja,Jg,Jl,Jf,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 265) (nx := stop_x_6) (decHints stop_P 1062 [0xa1df03b809c304cf,0xfbb363bbb3fb6b3a,0xc8383cbb2b4b531d,0x4b57bb3091f31cf3,0x80dfa3b3737b9cb8,0x80df836375732cf6,0xb4680df373da1df6,0x304b57fcb3032373,0xc9630bb4bb363bbb,0x95e5f6bb363bbb35,0x047dcf9ce3fbb37b,0x67cf31310cf30f34,0x36467fbb361551df,0x3828f270df330f34,0xf394365283270df4,0x7837b957b696f530,0xb79b8675f18861df,0xb0609661f8621219,0xb93131fa1dfc0f99,0x35f54e5f16c51df2,0xdf170df2b15c0f56,0x953b5170df2510b1,0x9c8afcb2b63c0f2b,0x90df38f1002f9c05,0x3f3949443fa2f67c,0x4c677b4c94257b65,0x3b2c92c92c156565,0x81b961b017ad0913,0xad081b961b01a1f0,0x1b05011b0961b017,0x5010125013c13c58,0x11b0187d7f151518,0x1b11b011b01c18ac,0xd3f9b64101c11b21,0x0b71b17690df08f1,0xdf9b39b8706161b1,0xf121e50df8431921,0x11b18ac011b010bb,0x3af01011b01c11ba,0x10101c125d020182,0x0212143b16b14af0,0x91df6b0101012e7f,0xb2c21df1af0242f4,0x020a6f2b1f9a1df5,0x0827fc9f01e1f25d,0xdf080842b48cf94f,0x7f8030825b808d21,0x10183af011b1080f,0xaf1c10101c180abf,0xf21cb6f282e21df2,0xb1bdb1c8bbf11cb2,0x790df11b013b1dfd,0x18ac1b01081b63cf,0x151a18a0101c11ba,0x506b01b019b43450,0xb0b6be7f22cf6b0b,0x4f591df10b03b706,0xfda1df7d11df0b2d,0xf0b205dc6f234ff0,0xbf10bd9f0163f204,0x1df34f0ba3f0707c,0xfe11df0b25dbcfe7,0xcf034f64ff71df04,0x04f004fdbf34f0be,0x17c11b03010b12f0,0xdf1313010123017c,0x0131a18a01387381,0x7f20b30691df5b0a,0x0b5b05b0b2b015bf,0x1df808f19613cfdb,0xb1b11b18608f173b,0x31319b0609603f69,0xc4343ca03ca671df,0x250150b1df151a03,0x45454781df2b0101,0x81df2b03b2cb0545,0xcf60df4503b7c548,0x2b10a543be8f7c57,0xa78f50a313102b0a,0x2b78f5c2fa0432b0,0x070df73f4c502b0a,0xf4c0d81df138f17f,0xe81df43901df7ceb,0xf81dfe2ff8f18f4c,0xbf51b8b971df1b4c,0x8b4381b8b6f0df0e,0x64db1b81b8b56f1b,0x070df12b151b61b0,0xdb491df2b012cb01,0x1b9b03434660df2b,0xca771df31312a0df,0x7c047ca07ca7c157,0x2ca91df5151e6f2c,0xb91df1e60df991df,0x1df81f29f0fbf2c0,0x52f309f891df2cc9,0x80df91b926fe60df,0x1a031310a871b06d,0x1df48f3a0e9fa515,0xbab151511bab1ba7,0xb1b19fab9cf0fbf1,0xb30a03b3831b11ba,0x0387a1df3b380a03,0x2b30383403228f34,0x2b32b2303438a1df,0xb66f3c33c02b4303,0x9a1df3b33b3c4032,0x83823037e60df238,0xbcbf46fbbfd6fe0f,0x0f40f231f13fdbf9,0x9b5be0f25f9b05fe,0xc8f39b4d022f13f3,198262683]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 614 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[KR,Jk,Je,Jc,Jb,Ja,Jd,Jf],[65280,Jm,Je,Jc,Jb,Ja,Jd,Jf],[KS,Jk,Je,Jc,Jb,Ja,Jd,Jf],[KS,Je,Jc,Jb,Ja,Jd,Jf],[JO,Jk,Je,Jc,Jb,Ja,Jd,Jf],[JO,Jj,Je,Jc,Jb,Ja,Jd,Jf],[JO,Je,Jc,Jb,Ja,Jd,Jf],[Kb,Jm,Je,Jc,Jb,Ja,Jd,Jf],[Kb,Jn,Je,Jc,Jb,Ja,Jd,Jf],[Kb,Je,Jc,Jb,Ja,Jd,Jf],[QK,Jm,Je,Jc,Jb,Ja,Jd,Jf],[JB,Jk,Je,Jc,Jb,Ja,Jd,Jf],[JB,Jm,Je,Jc,Jb,Ja,Jd,Jf],[JB,Je,Jh,Jc,Jb,Ja,Jd,Jf],[JB,Je,Jc,Jb,Ja,Jd,Jf],[Jk,JC,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Jt,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Jj,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Jj,Je,Jb,Ja,Jd,Jf],[Jk,Jn,Je,Jc,Jb,Ja,Jd,Jf],[Jk,Js,Je,Jb,Ja,Jd,Jf],[Jk,Je,Jh,Jc,Jb,Ja,Jd,Jf],[Jk,Je,Jh,Jb,Ja,Jd,Jf],[Jk,Je,Jc,Jb,JF,Ja,Jd,Jf],[Jk,Je,Jc,Jb,Jq,Ja,Jd,Jf],[Jk,Je,Jc,Jb,Ja,JJ,Jd,Jf],[Jk,Je,Jc,Jb,Ja,Jz,Jd,Jf],[Jk,Je,Jc,Jb,Ja,Jd,VX,Jf],[Jk,Je,Jc,Jb,Ja,Jd,J7,Jf],[Jk,Je,Jc,Jb,Ja,Jd,Jl,Jf],[Jk,Je,Jc,Jb,Ja,Jd,Ji],[Jk,Je,Jb,Jv,Ja,Jd,Jf],[Jk,Jc,Jb,Ja,Jd,Jg,Jf],[QS,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Kj,Je,Jc,Jb,Ja,Jd,Jf],[Jm,JC,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Jt,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Jj,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Jn,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Js,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Je,Jh,Jc,Jb,Ja,Jd,Jf],[Jm,Je,JW,Jc,Jb,Ja,Jd,Jf],[Jm,Je,Jc,Vy,Jb,Ja,Jd,Jf],[Jm,Je,Jc,Jb,J5,Ja,Jd,Jf],[Jm,Je,Jc,Jb,Jv,Ja,Jd,Jf],[Jm,Je,Jc,Jb,Ja,JR,Jd,Jf],[Jm,Je,Jc,Jb,Ja,Jz,Jd,Jf],[Jm,Je,Jc,Jb,Ja,Jd,VY,Jf],[Jm,Je,Jc,Jb,Ja,Jd,Ku,Jf],[Jm,Je,Jc,Jb,Ja,Jd,J7,Jf],[Jm,Je,Jc,Jb,Ja,Jd,Jl,Jf],[Jm,Je,Jc,Jb,Ja,Jd,Ji],[Jm,Je,Jc,Jb,Ja,Jd,JA],[Jm,Jc,Jb,Ja,Jd,Jg,Jf],[KI,Je,Jc,Jb,Ja,Jd,Jf],[KU,Je,Jc,Jb,Ja,Jz,Jd,Jf],[KU,Je,Jc,Jb,Ja,Jd,Jf],[J0,Jc,Jb,Ja,Jd,Jg,Jf],[Qd,Je,Jc,Jb,Ja,Jd,Jf],[QU,Je,Jc,Jb,Ja,Jd,Jf],[J1,Je,Jc,Jb,Ja,Jd,Jf],[KV,Jj,Je,Jc,Jb,Ja,Jd,Jf],[0x00000f0000000f00,Jn,Je,Jc,Jb,Ja,Jd,Jf],[0x0000cc000000cc00,Je,Jh,Jc,Jb,Ja,Jd,Jf],[Kj,Jn,Je,Jc,Jb,Ja,Jd,Jf],[Kj,Je,Jc,Jb,Ja,Jd,Jf,Ji],[Kj,Jc,Jb,Ja,Jg,Jf],[JC,Jt,Je,Jc,Jb,Jd,Jf],[JC,Jj,Je,Jc,Jb,Ja,Jd,Jf],[JC,Jn,Je,Jc,Jb,Ja,Jd,Jf],[JC,Je,Jh,Jc,Jb,Ja,Jd,Jf],[JC,Je,Jh,Jc,Jb,Jd,Jf],[JC,Je,Jc,Jb,Ja,Jd,Jf,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 614) (nx := stop_x_7) (decHints stop_P 1778 [0xfd9fdb5bab2113df,0x8d172ab40f0db2c9,0x3bbba05b3bbb23b3,0xf3bc1eb7eb1630d0,0x06c314d50f80db17,0xfb106c04572df0eb,0xf1821df414b06c03,0xf0f8dd427f7dcfec,0xdf18e1df4143160f,0xf140d1df1d1dfbd1,0xc23f45170f482f92,0xb1f01064f6d1dd4c,0x0f4210101216a2df,0xd14bd51300f1c1f7,0x11f4bb75f34349dc,0x54cb2b4502df543b,0x2df32326d34510f4,0xf42303032311f4e6,0x380f6401f5621f10,0xbb2bf3eb3bbbeb36,0x21df70163b9f5f32,0x2f14f11df16c3b49,0x73f125f72d11df15,0xbb23b163b31f616f,0xc34d51df934f51df,0x1f3bfbb0db51df3e,0xbad9d2df793963ff,0xf60c152df542df1e,0xfa3f72b42df1842d,0xbb2f93f1bb17550d,0x94f550df1861a0fe,0x15c6c63f1550dfcc,0xf6dec2df672df84f,0xb8f12152f31f6406,0xdfa0feb283f1010b,0x313e1f02f112f550,0xabeb190f6b0feb19,0x1df880dfaba1a8cf,0xa9fab2ab26069d68,0x61a4f6d2f2c5fab1,0xeb16c2ab36fc5f1b,0x7191df091df10db0,0x7417217417f721eb,0xc1df2d1df1bd1df4,0x12827f4f6f07f14f,0xe1f119f9cf424212,0xf12723e1dfd8fe8f,0xf09f4f9f46ff8fb4,0xd514d2f56f166f29,0xf1412dfaf1dfbcf6,0x648f1df539f53f43,0xf1263b4f16450560,0x4f45642f41ab14c4,0x2dfc3fbb2bc3acfc,0xf2603076f37bbd62,0x1b61bbb1b7b2eb0a,0xfec2649f7bec26bb,0xeb03eb250dfec2f4,0x71842df61e42df01,0xf27ec1250dfc21df,0x1262121425f7e11d,0x52df1eb01eb250df,0x6f6010ccfb6f00f2,0x14af3af250df212a,0xeb96f69f12b4f1af,0xf6e6feb16c6f1d6f,0xdd434eb1a4f79f59,0x19f14772df872df1,0xf37f021df3bc3f14,0x2df7b52f41b39f15,0x1f61f92dfbc60f77,0xdf2c4d50f1f92df3,0xafe21df52f40f0a2,0x61a6f61ec37bd8f2,0xcb9f39f611df7b2c,0xdf4b5a0dfec1ab1e,0xdf016f73f1f0f872,0x81f0af92df52ff92,0xe8f721df5af5a0df,0x76f2bc76fccfb6f1,0xf6f0df15f4b81f4b,0xf021df438ab3bc05,0x015f22f91909fc2d,0xf45058a2df9fcf01,0x9f901df149fc6f47,0xc4fc4f45486f2138,0xb20a2df01ab41ab1,0xab3ab1ab131ab1ba,0xb11a2df0140d2df1,0x21331dfab26b1ab6,0xf91fab3bab1ab3b1,0xb3a2df090fcd972d,0x2df811dfc2fab12a,0xf59f56f27afab20b,0xb12ab25b299fab79,0xdab1ab2fde9fe4fa,0xfb9f05fb0f137f4f,0x66f9cf6af4244a2d,0xacf424f4f313e6f1,0x1df02fdb436fe9f1,0x4242427d2df2af72,0x1faf2df1424bd3f2,0x21df0105af12f14c,0x32f120b8d2603dfe,0x29f2903df131dfab,0xdf242f47f41b44af,0xf26affcd4f1b1331,0x2ffcc8f1bd21df7a,0x0102b35f1426ffc5,0x9af2bb242d92df2b,0xe80df53026230424,0x0df365f03a9033b0,0x0d09581df260a0f4,0x5b9060c5fafd9a30,0xfd81df1210bc0bc0,0x06c04651df060701,0xdf6d130706caaf03,0x3f35f1df7b1df841,0x1945b1df1baf67fe,0x4f3f18b147292e1f,0x493641df43036063,0xf46002df56f3fcaf,0x9251df364a05502d,0xfeaf69faf75f4930,0x22df32bb2eb3ecda,0x3039342bf39bb395,0x62651f23eb770df6,0xf6770dfa09542df7,0x1df09085f770dfa7,0x96a63943bf60d6c5,0xdff5f63f32bb61bf,0x04baf343bb39c962,0xc32f1fbb6c36c363,0x1df33b63bb34b536,0x2df594bc3bc30474,0x3933b43b11f43496,0x3b403be51df46baf,0x5f31d2df43202f34,0x343434592df32623,0x6c34b5bb43064349,0xb4b0bcc41df39030,0x090904a62df5903f,0x05b00d03b3030404,0xbb3ba5b03b3561df,0xdfbb55f060d0a8f5,0x095fe41df3430fa2,0x06b30d03b12103a8,0x3b03b03bc7f06b3b,0xdf91fb62df290f04,0xbf4bf05b0a80fa72,0xbf03551df451dfa1,0xd87ff41df04adaf0,0x62dfb0fbbfda5b0f,0xafb7f4043e51df4c,0x4387f9eaf4aaf39c,0xf3f340eb043bbb40,0xf2df323212f377f0,0xf0d421fbf2df3b43,0x1df045f30d0b561d,0x5f641df34803df36,0xf043097f65f0d308,0xfcd41df04c7f0dfa,0xdffc40404bf0db7f,0x2df3b4b2fb0fb041,0xb04b24b0bc433fb7,0xdf04bb61df2bc20f,0x0bc04b06bfbc2a61,0x402b7bf909042b59,0x0a4862df323222f3,0x907bf4309e61df4a,0x2f2df7c1b32f3b40,0x45f34d1fcf2df3b4,0xbf3404fc503df7c0,0xffc0bc60df30d7f8,0x0bc60df0b9bf0426,0xbc60df0b4f60dffc,0xc0b041dffcf61df0,0xa2fc72df1a8f20bf,0x20bc92df7c055f14,0xf20babf95f2e7f01,0xb0662df6b26b0b95,0xb4301f7f0bb92df2,0xdf3232c2f30b46b0,0xd474fd72df3b4562,0xdf33ba71df0bf2f0,0x771df03b30bbf671,0xbfd05b0971dffd0b,0x1df3d1df826b8b20,0xf1728bc71df0dbec,0xb2b6bacb22b2b71d,0xaadad2df062b3d0c,0x6201a1f9b758f621,0x0405050250250829,0x6cf505cbf07353c5,0xb49b23039b39b59b,0xdf6cf56cf3e71df9,0x20b2303e80df3f40,0xcbf088f20b20b20b,0x0150dfe71df88f0b,0x2020a0b65f0150df,0x18ba8b1df8b8dbf1,0x44d1df8b144f28ba,0x9d781df62606298b,0x1dfd2f2181df9292,0x4a506b3d28b44f28,0x6a09381df2606a5a,0x1f0629a2a6569060,0xc601c9620962090a,0xdf2621c10a1f1c21,0xdf39b808f1a4f181,0x3a880df9b344f062,0x281df880df9b49ba,0x44f69d236fdbf08f,0x00099b060941f9b6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[KW,Jj,Je,Jc,Jb,Ja,Jd,Jf],[KW,Je,Jc,Jb,Ja,Jd,Jf],[Jt,Jj,Je,Jc,Jb,Ja,Jd,Jf],[Jt,Jn,Je,Jc,Jb,Ja,Jd,Jf],[Jt,Js,Je,Jb,Ja,Jd,Jf],[Jt,Je,Jh,Jc,Jb,Ja,Jd,Jf],[Jt,Je,Jh,Jb,Ja,Jd,Jf],[Jt,Je,Jc,Jb,J6,Ja,Jd,Jf],[Jt,Je,Jc,Jb,Ja,Jd,Jf,J8],[Jt,Je,Jc,Jb,Ja,Jd,Jf,Ji],[Jt,Je,Jc,Jb,Jd,Jl,Jf],[Jt,Jc,Jb,Ja,Jd,Jg,Jf],[QY,Je,Jc,Jb,Ja,Jd,Jf],[JL,Jc,Jb,Ja,Jd,Jg,Jf],[KJ,Je,Jc,Jb,Ja,Jd,Jf],[QZ,Je,Jc,Jb,Ja,Jd,Jf],[0x00ff00ff00cc00cc,Je,Jc,Jb,Ja,Jd,Jf],[Q0,Je,Jc,Jb,Ja,Jd,Jf],[Q1,Jn,Je,Jc,Jb,Ja,Jd,Jf],[JD,Jj,Je,Jc,Jb,Ja,Jd,Jf],[JD,Jn,Je,Jc,Jb,Ja,Jd,Jf],[JD,Je,Jh,Jc,Jb,Ja,Jd,Jf],[JD,Je,Jc,Jb,Ja,Jd,Jf],[Jj,Js,Je,Jb,Ja,Jd,Jf],[Jj,Je,Jh,Jc,Jb,Ja,Jd,Jf],[Jj,Je,Jh,Jb,Ja,Jd,Jf],[Jj,Je,Jc,Jb,Jp,Ja,Jd,Jf],[Jj,Je,Jc,Jb,Ja,JK,Jd,Jf],[Jj,Je,Jc,Jb,Ja,Jd,V0,Jf],[Jj,Je,Jc,Jb,Ja,Jd,Jl,Jf],[Jj,Je,Jc,Jb,Ja,Jd,Jf,JG],[Jj,Je,Jc,Jb,Ja,Jd,Jf,JA],[Jj,Je,Jc,Jb,Ja,Jd,Jf,Ka],[Jj,Je,Jc,Ja,Jd,Jf,Ji],[Jj,Je,Jb,Ja,Jd,Jf,JP],[Jj,Jc,Jb,Ja,Jd,Jg,Jf],[Jn,Js,Je,Jc,Jb,Ja,Jd,Jf],[Jn,Je,JV,Jc,Jb,Ja,Jd,Jf],[Jn,Je,Jh,Jc,Jb,Ja,Jd,Jf],[Jn,Je,Jc,VA,Jb,Ja,Jd,Jf],[Jn,Je,Jc,Jb,Ja,JR,Jd,Jf],[Jn,Je,Jc,Jb,Ja,Jd,V1,Jf],[Jn,Je,Jc,Jb,Ja,Jd,Ku,Jf],[Jn,Je,Jc,Jb,Ja,Jd,Jl,Jf],[Jn,Je,Jc,Jb,Ja,Jd,Jf,J9],[Jn,Je,Jc,Jb,Ja,Jd,Jf,JP],[Jn,Je,Jc,Jb,Ja,Jd,Jf,JA],[Jn,Je,Jc,Jb,Ja,Jd,Jf,Ka],[Jn,Je,Jc,Ja,Jz,Jd,Jf],[Jn,Je,Jc,Ja,Jd,Jf,Ji],[Jn,Jc,Jb,Ja,Jd,Jg,Jf],[KK,Je,Jc,Jb,Ja,Jd,Jf],[J2,Jc,Jb,Ja,Jd,Jg,Jf],[Qi,Je,Jc,Jb,Ja,Jd,Jf],[J3,Je,Jc,Jb,Ja,Jd,Jf],[Va,Je,Jc,Jb,Ja,Jd,Jf],[KY,Je,Jc,Jb,Ja,Jd,Jf],[KY,Je,Jc,Jb,Ja,Jd,Jf,JA],[Vb,Je,Jc,Jb,Ja,Jd,Jf],[Js,Je,Jc,Jb,Ja,Jz,Jd,Jf],[Js,Je,Jc,Jb,Ja,Jd,Jf,Ji],[Js,Je,Jc,Jb,Ja,Jd,Jf,JA],[Ve,Je,Jc,Jb,Ja,Jz,Jd,Jf],[KL,Je,Jb,Ja,Jd,Jf],[Vf,Je,Jc,Jb,Ja,Jd,Jf,JA],[J4,Je,Jh,Jc,Jb,Ja,Jf],[Je,JV,Jc,Jb,Ja,Jd,Jf],[Je,Jh,Jc,Jb,JM,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 614) (nx := stop_x_7) (decHints stop_P 1632 [0xd1df10c70c1113df,0xdf881df2b0db8dcc,0x2df08c00c0751981,0x70c18c08c705044b,0xf101724cd1df15cf,0xdc08217f81dfe81d,0x012104102df08c60,0x105001f291df708c,0x0e22df208ca81df0,0x902fb2822df722df,0x2021fb081b106ebf,0x52df352df0278217,0x718f1fb7a0210fba,0xe72df08c0352df10,0x1fb691df1fb1fb2b,0x2dfa52df717391df,0x491df70306c03be7,0x18fb60df071391df,0xb32d2df691df8ceb,0xdf6c2df491df9c39,0x0df9c0301c2df391,0x121ebf318f7fbfb6,0x591df9c6ca81df9c,0x209c1001faaafdbf,0xf1a0202891df02fb,0x24df2df02a08591d,0xa02014a03df00bfb,0xc204a891df08fbf1,0x08c208c045b2df08,0xb204ff2dfce2df02,0x1df1b78f4b03df00,0xa0c8f1b48fac0a99,0x48fb91df78fa91df,0x082df02f61dfa00b,0x1df1fb2046b2df04,0x2df0e52df6b208c9,0x3b1fb6bd91df047b,0x4282df020406b72f,0x0206c26c020206c2,0x05b9b4382dfd52df,0xfb8fb81f2b8e91df,0x2b0c602dfcb0c55b,0x0162b7bf91df52cb,0xd1df18c2b49e1df7,0xd1df729d1df1e2fe,0xf6aa1df5a1dfdb47,0xa02dfcb22b982a1d,0x302df520f702df54,0xda1dfcb4202df63d,0xbd2df762b0c1a1df,0x742df6e32df10cad,0x7eba42df62c42df1,0xcf0c87650df0b1df,0x610a1df9a1df8cb1,0x0dfccfa1df650df8,0x61cf0c8c1a1df165,0x8a1df121e2f2a1df,0xdf65c23a1df1010b,0xf6d7c2df8b2df7a1,0x15138f650df44a1d,0xcf62cf0cb4f28f75,0xb1df52cb2dc28610,0x22dfbb1df529050a,0x6e1df20c2427bbd9,0x1bcb1b7b29cb1bcb,0xbcb1df92db1df20f,0x2df010c050c5cf27,0xce1df72742df61f4,0xdf27cb4ed1df15cf,0xc010c5cf82127ad1,0x0105c1df1c1df125,0xfb52df82120c1df9,0xcbe1dfae1df5cf00,0x1df4c1df827c1df0,0xc1df0ce1f7e1dffb,0x81df6c1df2c1df98,0xc4c9e2f83c1df911,0x2df2a1df61482dfd,0xf4c981df881df148,0xf882df6c71df582d,0x27b4c9de1dfe2f82,0xdf20f10c1df9120f,0xf88b1dd1df46f2e1,0x2f4b9a0dfe3f5d1d,0x2df0aa1df5a1df17,0xf4ba0a482dfe2f48,0xf1df9a0df92f7a2d,0xdf1c1df14b72f4b0,0xab1df2dcab1df5c1,0x1fd1dfdcf8f5e1df,0x18b861df6d1df88b,0xb218b828b2582df0,0x00cf26b8b88b18b2,0xdf4cf8b128b782df,0xd1b2df5bb82dfcc1,0x2c1df26b2f1df8bc,0x56f29c1df8b6c1df,0x428b18b20e1dfd0f,0xf7a2df2b4671df8b,0xdf747870f414882d,0xf4231e1df409fbb1,0x634e3f6d1df88d1d,0x8c2df8d1df430360,0xf0106d1df6b1df61,0x41f1dfc82df6dc1d,0x1df1cb1df3c1df43,0x4eb1df212ac1dfbc,0x02bf3f48b18b1f3f,0xb5b149c2df8982df,0x2842b3f1df8b5b88,0x1df2cf5488b88b48,0x1df43d2dfdd1dffd,0x38c1df74f1df421e,0x4266f9cf4db1df57,0x2caf4281df0e1df3,0xdf2e1df5e1df28f5,0x244e1df2424245d2,0xdf0100f1df38f124,0x0bb71df2003dfde1,0x03dfee1df1b3cf12,0x1df24c1fc03df841,0xf1df9b1df7d29fbe,0xdf1bfe1df2f1df24,0xf2641df1f1df4991,0x0c520f8bf1b43f1d,0xcb657b422df52cb2,0xcb656a56564602df,0xf58cf91df1a1df52,0x43f545045cb7042d,0x250c870df8c58c56,0x06109e32df16265c,0xb02df870dfd02df6,0x6402df064702df90,0xbdf1df616a65963d,0xb354b58c52da1dfc,0x531df5450dc65cb4,0xb4b358c50cbdc5dc,0xa61df040dc50565f,0xa5f02df02ba03d05,0xf1df063d0cb2b02b,0xd5f505083f72df57,0x0f32df20cfe7f040,0x80f2b2df5b6b0a6b,0xf1dfadf1df012df0,0xa6bcf1df05ff1dfe,0xf04adaf0802dfd0f,0x2b46042df364771d,0x643f56542b10f454,0x8fcb2b6406902df4,0xf1df5ac2df454522,0x645464182df52629,0x046142df36054505,0x8380404040460604,0xf05b2b05b2b3d02b,0x4cb2b042b02b112d,0xcfcb7bf0c4f5402b,0x40902df454242df2,0xacf4a81df56212df,0x8f540eaf45802df6,0xdf56b0dd2df52523,0xdf06f1df53d0bf02,0xd03df2b4ef2dfe02,0x3d50b02df7d5b21f,0x442f5450c02dfcbf,0xf3d212dfbf1df7d0,0xd340dffaf040012d,0xfb0fb9bf04112df3,0x9b2df2b4b24b0dc2,0x20fb04b2fbcb433f,0x0612dfdc04b512df,0x51b3cf2bc41df04b,0xf3c06f1df50cd2df,0x1fe03df2b47d9f2d,0x0712df9b1df7d5bd,0xf7dd4f540bd60df5,0x380df7d07d0bbf1d,0x04a91df0bd60df0b,0x120bd60df0bd41df,0x8f2472df3c07f1df,0x5f20b4a2fab2df8a,0xf0820b812dfd5f0d,0xdf52524cf50be41d,0xf2b91f06bd0f0c32,0xfb12df0b474fbb2d,0xbe4f52b50912dfd0,0x02b0a12dfd0f3d06,0xb9f1df5240bf41df,0x27242272df3b0503,0x526b1df5424022df,0x2df4a0a40a32df52,0xb3677f4040450612,0xb477f3b606060403,0xf5ba5b0932df5b25,0x45084222df0b172d,0xca2df50c905b0b5b,0xcb360949f5095fb4,0xc2df7b50c344d2df,0x1dfcb37b23c2df3b,0xec6bd32f4f3ebfdb,0xb364a82dfbb50395,0x03606060cb1df30e,0xf5fb904da2df50c9,0xdf0b5f0b20390986,0x068fc22dfb5f2cf1,0x4d82dfbb20bf068f,0x6060eb1df30eb3fb,0x232df62f258f2360,0xf032df16b1a332df,0x132df65b126b0a1d,0x96f2afb1df25bb2f,0xd2df860df6f22df9,0x18c058c0c1a1df1d,0xfcb2df79c2101012,0xdf515e32df18c453,0x32df8242df8c7422,0x251df142df381dff,0x10c1060df6f2dfdb,0x32df292df1cb41cf,0x127c1df12b092df0,0x42df196452df1910,361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Je,Jh,Jc,Jb,Ja,Jz,Jd,Jf],[Je,Jh,Jc,Jb,Ja,Jd,Jy,Jf],[Je,Jh,Jc,Jb,Ja,Jd,J7,Jf],[Je,Jh,Jc,Jb,Ja,Jd,Jl,Jf],[Je,Jh,Jc,Jb,Ja,Jd,Jf,JN],[Je,Jh,Jc,Jb,Ja,Jd,Jf,Ji],[Je,Jh,Jc,Jb,Ja,Jd,Jf,JA],[Je,Jh,Jc,Jb,Ja,Jd,Jf,Ka],[Je,Jh,Jc,Jb,Ja,Jy,Jf],[Je,Jh,Jc,Jb,Jd,Jl,Jf],[Je,Jh,Jb,Jv,Ja,Jd,Jf],[Je,Jh,Jb,Ja,JR,Jd,Jf],[Je,Jh,Jb,Ja,Jd,Jf,JP],[Je,KB,Jc,Jb,Ja,Jz,Jd,Jf],[Je,KB,Jc,Jb,Ja,Jd,Jf],[Je,Vv,Jc,Jb,Ja,Jd,Jf],[Je,K0,Jc,Jb,Ja,Jd,Jf],[Je,Jo,Jc,Jb,Ja,Jd,Jf],[Je,Jo,Jb,Ja,Jd,Jf],[Je,JW,Jc,Jb,Ja,Jd,Jf],[Je,KC,Jc,Jb,Ja,Jd,Jf],[Je,KC,Jc,Jb,Ja,Jd,Jf,JA],[Je,K1,Jc,Jb,Ja,Jd,Jf],[Je,Jc,Jb,JF,Ja,Jd,Jf],[Je,Jc,Jb,J5,Ja,Jd,Jf],[Je,Jc,Jb,VG,Ja,Jd,Jf],[Je,Jc,Jb,J6,Ja,Jd,Jf],[Je,Jc,Jb,Jp,Ja,Jd,Jf],[Je,Jc,Jb,KD,Ja,Jd,Jf],[Je,Jc,Jb,KO,Ja,Jd,Jf],[Je,Jc,Jb,JM,Ja,Jd,Jf],[Je,Jc,Jb,Jv,Ja,Jd,Jf,JA],[Je,Jc,Jb,KP,Ja,Jd,Jf],[Je,Jc,Jb,0xff00f000ff00f000,Ja,Jd,Jf],[Je,Jc,Jb,Jq,Ja,Jd,Jf],[Je,Jc,Jb,K6,Ja,Jd,Jf],[Je,Jc,Jb,0xff00ff00ff000000,Ja,Jd,Jf],[Je,Jc,Jb,Ja,JJ,Jd,Jf],[Je,Jc,Jb,Ja,JK,Jd,Jf],[Je,Jc,Jb,Ja,JR,Jd,Jf,Ji],[Je,Jc,Jb,Ja,Jz,Jd,Jf,JP],[Je,Jc,Jb,Ja,Jd,Ku,Jf,Ji],[Je,Jc,Jb,Ja,Jd,Jl,Jf,Ji],[Je,Jc,Jb,Ja,Jd,Jf,V5],[Je,Jc,Jb,Ja,Jd,Jf,J8],[Je,Jc,Jb,Ja,Jd,Jf,JG],[Je,Jc,Jb,Ja,Jd,Jf,J9],[Je,Jc,Jb,Ja,Jd,Jf,KH],[Je,Jc,Jb,Ja,Jd,Jf,JN],[Je,Jc,Jb,Ja,Jd,Jf,0xfffffffffff0fff0],[Je,Jc,Jb,Ja,Jy,Jf],[Jh,Jc,JE,Jb,Ja,Jd,Jf],[Jh,Jc,Jb,Ja,Jd,Jg,Jf],[KM,Jc,Jb,Ja,Jd,Jg,Jf],[Jc,JE,Jb,Ja,Jd,Jf],[Jc,Jb,Ks,Ja,Jd,Jg,Jf],[Jc,Jb,Ja,Jz,Jd,Jg,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 614) (nx := stop_x_7) (decHints stop_P 1589 [0x9a020f90fb0113df,0x52df0209594ea2df,0x2dfa1f090609c6f9,0x021ad3e2df058f4e,0x21c125d05d1b0182,0x6b62015e2dfa1f08,0x42df120c43b16b10,0x2df0fb010101c123,0xb2020cff82df6b6e,0x02c1df290f3b2df5,0x12df1df0159f25d2,0x621bf081c912dffb,0x8f50df7f2df7bbf0,0xcc2df8bb3b092df7,0x52df4a0f6eb132df,0x42df12072d6f8675,0xdf0e2df360df8689,0x60c6c18f2e2df8f2,0x2df9bd42df32cf0c,0xf5c1eb41ff22dfdc,0xd5c15c2df942dfb0,0xf852df38c1df0c76,0x2e6f5c1ebe50df18,0x2df60c600f5c125c,0xfb05c10a60908f05,0xfec6a0bb4192df60,0x06060303c1df652d,0x87e2dfa1f0eb0706,0x2825b805b820842b,0x8f801c8012642df8,0x8e2df58fcc1e2df5,0xf9a1df292df161f0,0xf93fcc2df651f261,0x2024c1df752df151,0x9fc52df75d442df1,0x1c8601c6d42df196,0xf2821c109e2dfa1f,0x11c21c79f25d6c1d,0x1a0df1c21c8052df,0xdf20c1a0df2ae2df,0xdf552df1752df322,0x2020c20c5c02f8d2,0x0fb025c652df99af,0x62e22dfd22df01b9,0xdf06852df9512df0,0xf72be2df790dfb61,0xf25c28f6d2df452d,0xdf5c832df2ebc52d,0x026022df2eb26952,0xf502b95402902eb2,0xfb90df090709901d,0xf75ca0a250c0de2d,0x7a0a900c422fdb2d,0xb890700c89ff52df,0x14eb2dfa4392dfa0,0x2df0ba7062df1a2a,0xb2dfb22df6ba6bfe,0x03b76b342df26b4f,0x2df114f0f2df0bcc,0xdf7f2f20b244cf49,0x9c1df214f4c2f0c2,0xf0199f2f2f5d205d,0xdf0707162df1ef1d,0xf14f1f2df0bcc451,0x5d0b25d3b1df262d,0xf014fb3f362dff2f,0x2f462df14f0bff1d,0x0df0b551df0f2f0f,0x19ceb63f13f2df56,0x6c039c5b1df692df,0x542df16c21010121,0xa62df16c522df313,0x2df1c62df6c002df,0xdf090df6c581dfb6,0xb1df892df15c04f2,0x62df1eba0a23eb46,0x601eba0a60ac1dff,0x323eb46340eb0eb1,0xdf0b3606060bc1df,0xbb05b4992df5b5f2,0xb015b642df2a22df,0xf1bd1dfaf2df45b2,0xfdd4622df515252d,0x5372df10d2dffc2d,0x21010128f1df5010,0x2df4681df972df14,0xf52b32df51d2dfbf,0x11f4d81df5925b1d,0xf9425050525502df,0x32dfa44f0b45a72d,0x4a2ba3da9f52ba2d,0xdf2df4a0df631dfa,0x2df18c0c1cd1df8c,0x09c151722dfcb035,0x0a8c02d2df8c0501,0xb0457f1c2df2b9ca,0x03dfe2f2b651df02,0xc742df620f4c20f0,0xdf4c6f81dfe81df4,0xd2df20ff9ff6f5d2,0x682df4c0c2a1df63,0x67f2c2df67b4c060,0xc982df64c782df64,0xcb1b91b451b4cb64,0x0f0af21bcb1b2b29,0xb20c54d2df602df2,0x924a31df3c2df2b7,0x03dff90df2ba82df,0xf2f90df2f90dfcc2,0x65c20be82df20cd3,0x60df262435f4c2df,0xc01ed1df0c303df0,0xc1af16d2df519150,0x0ce5f702df1cf0c5,0xdf2b5c2101012125,0xf91f82df948af5c2,0xf652df34342b192d,0x792df3064342f62d,0x20bcc381f3423010,0xb8a92df17f1df040,0x0206b0bcc55f0400,0xf06b06b0b6b4c3b1,0xf7d2df2c9603df52,0x6ec2c7b3e1dffc1d,0x91df091df2c842df,0x1df94aa2df97bec1,0x4a2dfec2c1a2df8f,0x0602a2df2ceb31f6,0xdfec2c3a2df6ec2c,0x2d80dfcc703dfd80,0xba2df95c4e1df2eb,0x5a2df2eb29f1df94,0xc2b90bcceb2eb20b,0x0b2b95b05b0205b2,0xd1df81f4b05b0b5b,0x0bc081fbce42df02,0x0bc0bc04b312df04,0x4b072fdcf42df0dc,0xbb5bf040dc07f72f,0xdf34b54b852dfbb3,0x034b34b36c5bc612,0x43033f30346bf345,0x542f52df952dfcb5,0x909a2df545059454,0x5f5d5f39bcb45052,0xdf39b595f812df3d,0x3a8f395fc91dfa92,0xa2fa8f9b4abf3450,0xf0e1dfd0f013df9b,0xdf41f9b591df052d,0x2df9b3462df9b162,0xdfd0fcd2e9f91fc2,0xf5bd0fa12df9b802,0xb80f087f91f39b41,0xf91f9bfd41f9bfd9,0x3b0b74f91f9b971d,0x762dfac5fa4d1df3,0xdf0c12dfa880dfa2,0x2df73737a03df190,0xb317f6c822df30a5,0x6c2df3b102df09ce,0x12df741c2df39c6c,0x0a0a6c06c06c070d,0xf373b52df7c03df4,0xdf1b2df327f4922d,0x3e92df78c2df4781,0x3239c2df40767f30,0x36d03df70f403230,0x62df34ac2df291df,0x432b2df64253f32d,0xb10f40323032375f,0xbb26bb1b61bbb1bb,0xf3b6e1df21b431b4,0x37bbc2dfec26ca2d,0xfec2e12df643c2df,0x3dff50df27beb32b,0x37e1df78d2df37f0,0x2df5c0325feb3736,0x2df35c7cfeb3b6ea,0xb33b2dff12df645c,0x323032351f233bfe,0x0404cc00b0a0feb0,0x1f0b0404fb2072df,0x1f0b2058fad1df26,0x402df061fe11df25,0x1f051fdc2df61f0b,0x103fad00bc51df05,0x11b03f0b1df6f2df,0xf232df1b0cc1e2df,0xa3f7f2df624f332d,0xbae1dfae2dfdb24f,0x3afbe2df8a0a1b01,0xf71df3e2df1baddb,0x108601c60e2df197,0xe2df2438f303df14,0x3e2df0ed2df120b4,0x2df532df432df00b,0xff03df841732df63,0xf25d1b0be1df2412,0xf2b02df014affd2d,0xe2df1712df015e2d,0x1b09e2df6e2df282,0xb87e2df2ad85f080,0x0ed2df3cf1b4d7f1,0xdf32f1b41b0b2d1b,0xb0bc02df0120bfd2,0x7f081b0b8ee2df11,0xdce1df1b03f1b0b9,0xccc21df1b24f1b0a,0xdf03fccd02df003f,0xcca7f024f024f8f2,0x2df0fe1df1b660df,0x21df1bc70df0a2ed,0x0dfa6f1df0660dfd,0x200bc70df403df66,0xe2df05a00b45f040,0x7da7d0447f540a2d,0x00ae61df040200b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jc,Jb,Ja,Jd,Jg,Jf,Ji],[Jc,Jb,Ja,Jd,Jg,Jf,JA],[Jc,Jb,Ja,Jg,J7,Jf],[Jc,Jb,Ja,Jg,Jl,Jf],[Jc,Jb,Ja,Jg,Jf,Ka]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 614) (nx := stop_x_7) (decHints stop_P 129 [0x2e2df4f1df4113df,0xe2dfe71df41ffbf3,0x2dfc1f426af459be,0x3df013df41f4fc21,0xf40b7f4b91df9b40,0x3d1f40441f0b4021,0x24f2df0fc0a1f1df,0x200ba04122df04a0,0xf0b205e2df7d0fc0,0x20b7d331df24fe2d,0xf0bc7f04d91df0b4,0x6e2df2f1df2e0ff7,0xdf0b2891df09e2df,0xf7af271f1f2df0f2,0xfb12df0b012df0e0,0x71f20b71f013dfe0,0xdf24a71df0b4bffb,0x0bfc0b207e2df3f1,0xfc0b112df045f2df,0xe91df0bfc222df0b,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 203 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jk,Je,Jc,Jb,Ja,Jd,Jf],[Jm,Je,Jc,Jb,Ja,Jd,Jf],[Kj,Je,Jc,Jb,Ja,Jd,Jf],[JC,Je,Jc,Jb,Ja,Jd,Jf],[Jt,Je,Jc,Jb,Ja,Jd,Jf],[Jj,Je,Jc,Jb,Ja,Jd,Jf],[Jn,Je,Jc,Jb,Ja,Jd,Jf],[Js,Je,Jc,Jb,Ja,Jd,Jf],[Je,Jh,Jc,Jb,Ja,Jd,Jf],[Je,Jc,Jb,Jv,Ja,Jd,Jf],[Je,Jc,Jb,Ja,JR,Jd,Jf],[Je,Jc,Jb,Ja,Jz,Jd,Jf],[Je,Jc,Jb,Ja,Jd,Ku,Jf],[Je,Jc,Jb,Ja,Jd,J7,Jf],[Je,Jc,Jb,Ja,Jd,Jl,Jf],[Je,Jc,Jb,Ja,Jd,Jf,JP],[Je,Jc,Jb,Ja,Jd,Jf,Ji],[Je,Jc,Jb,Ja,Jd,Jf,JA],[Je,Jc,Jb,Ja,Jd,Jf,Ka],[Jc,Jb,Ja,Jd,Jg,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 203) (nx := stop_x_8) (decHints stop_P 752 [0xdf21f4d40df671df,0xfd1fcd64fbd6df41,0x23bf33f4d50fd51d,0xb2fd40df28d0b74f,0x1f10fc1f23fe1f24,0xf01fa2f42480fdd1,0xd70f43f253f1d2f5,0xf293fcdf0f240df1,0xf77f16f4fafb8fb1,0xd40f0b94f0d60f00,0xf4c2f240dfb3f1d0,0x0f73ff1fb0f83f84,0xf02f41d06fa3f0da,0x2f0d32f1d0d12f90,0x0b2420bb3f1d31f2,0x6f0b40b2420b20b4,0xf8f6cf2e8f06cf25,0xb06f0f40df0f40df,0x0b240bf741df0b20,0xf19f244f0b4361df,0x0f2c5f209f039f29,0xc4f44f0b66f044f7,0x0b31f0c5f2d0bc5f,0xf8cadc3fe4fa50df,0xb028c42f0251df76,0x4d0b7f49f6c20b00,0x0df28c96fa50df6c,0xdd26cd4fc3fe4f6f,0x06cf4f8c20bcfa8c,0xf02073fa6c09f86f,0xfdcf89fccf24e40d,0x1bfb9f42facfe51d,0x1dfecf429cf0bc9f,0x2415fe40dfbd9d56,0x99f6f0df2f6fa9f4,0xfedc1f23f611df24,0x83f05f419fd9f2fc,0x89f79f340df4207f,0xd631dfe9f69f227f,0x46f0bd11df3dd3fe,0x0f82fc7f021df43d,0x5f17fed2af340df6,0xe11df3d811dfbcf2,0xfd3fed01f37f4e8f,0xf9f466ff11df3d1a,0xf242cc243d0af90f,0x0f244bf2ad24451d,0xb160df1b160df1b2,0x0df1bec21b160df1,0x0f80fd4f99f21b16,0x47f20f2811df5af2,0xad2a0f131dfec2ec,0xe4f6bfe61dfb61df,0x1df57f0ca50dfc3f,0xdf67f289f901df65,0xdf2d8fa61df0b041,0xf861df8afeb2d531,0xf6fa9faaf20ccd92,0xeb5d25dc3fe4fbaf,0xfe3f0c11f10ff3f2,0x2eb9af0c2a31df17,0x5feb39f29f65f35f,0x4cc242eb255fb0f4,0xe1faaf2ed421b41b,0x24a6f551df2ed2ed,0xfb0fb284f87f463f,0xbaf20fb0fb2cc240,0xdc721df2dc25f0dc,0xbc2a50df0bcf51df,0xa80df26f242f1ffb,0xfcaf5af0e3fed8bf,0xa0a26af42f02641d,0x0d3fd3feda2f85f4,0x04200b00b0202f04,0x20b0a04a4fd2f5bf,0x21df242e11df0d5f,0x75f20b95f97fd5f9,0xcf0b42a3f095fc6f,0xf0b20a31dfede7f8,0x0b42edf5f242841d,0xb12f0459f2bf0b2d,0x9f2d0fabfc8f0b40,0x2d0b286f065f35fd,0x331df0b2eafdaf0b,0xbf11df0d0f43f2fd,0x7fd0f3af0bd0f2d0,0xb22ffbfd20b2dfda,0xb41b42b4f0bfd2d0,0x4f3f611df2cc2421,0x1d4af24237f85f42,0x9bf421dd6fb51df2,0x7ff4ff51df9affcf,0x4253f4f8f97f41f4,0x4fa7f41f41d1afbd,0x41f0b60f5bf32f4c,0x05f87f4d7f580df4,0x1df1da0131dfa45f,0x27af4d020c41dfd4,0x1df45bf04a0f9fa4,0x020b3f1d0c21dfd2,0x7f0bb3f1d0b0200b,0xf0b1d2055f07f24f,0xf0b40b0af042e41d,0xfc51df0b1d2de21d,0xf6bf15f27d242de6,0x2fc20b7bf56f2d96,0xe7f2d2af8bf7db2f,0xfc9bf7d821df0b7d,0xcb6f0bf61dfabf2d,0xfcf7f2dadc2fd7ff,225035]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Jc,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 33 [0x60fed01f640df80f,0xf2d00f6db1f82f9d,0x4fed8d70f1d50ff0,0x2d1ddded2d92fbd6,0xdc1f40f23f1d4dcd,466]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17582039382569529760
def wit : Circuit := ⟨[⟨.or, [2,5]⟩,⟨.or, [0,4]⟩,⟨.and, [7,6]⟩,⟨.or, [3,4]⟩,⟨.and, [2,5]⟩,⟨.not, [7]⟩,⟨.or, [1,11]⟩,⟨.and, [12,9]⟩,⟨.or, [13,8]⟩,⟨.and, [1,3]⟩,⟨.not, [15]⟩,⟨.or, [16,10]⟩,⟨.and, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133825__k13

theorem PEqualNP.Outside.V_meta_133825__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039382569529760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039382569529760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133825__k13.upper, PEqualNP.Outside.V_meta_133825__k13.lower⟩
