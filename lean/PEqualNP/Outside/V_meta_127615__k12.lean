import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127615__k12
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

def w0 : Nat := 0xaa000000aa

def w1 : Nat := 0xa0a00000a0a

def w2 : Nat := 0xf0000000f00

def w3 : Nat := 0x220000002200

def w4 : Nat := 0x222200002222

def w5 : Nat := 0x330000003300

def w6 : Nat := 0x888800008888

def w7 : Nat := 0xa0aa0000a0aa

def w8 : Nat := 0xaa000000aa00

def w9 : Nat := 0xaaaa0000aaaa

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xf5000000f500

def w12 : Nat := 0xfaf00000faf0

def w13 : Nat := 0xff000000ff00

def w14 : Nat := 0xa0a0a000a0a0a

def w15 : Nat := 0x22222200222222

def w16 : Nat := 0x88008800880088

def w17 : Nat := 0x88aa880088aa88

def w18 : Nat := 0xa000a000a000a0

def w19 : Nat := 0xaa002200aa0022

def w20 : Nat := 0xaa00aa00aa00aa

def w21 : Nat := 0xaa0aaa00aa0aaa

def w22 : Nat := 0xaa88aa00aa88aa

def w23 : Nat := 0xaaaa0000aaaa00

def w24 : Nat := 0xaaaaaa00aaaaaa

def w25 : Nat := 0xaaccee00aaccee

def w26 : Nat := 0xcc00cc00cc00cc

def w27 : Nat := 0xfc00dc00fc00dc

def w28 : Nat := 0xfc00fe00fc00fe

def w29 : Nat := 0xfcaadc00fcaadc

def w30 : Nat := 0xfcaafe00fcaafe

def w31 : Nat := 0xff000000ff0000

def w32 : Nat := 0xffaa0000ffaa00

def w33 : Nat := 0xffaaaa00ffaaaa

def w34 : Nat := 0x202222202022222

def w35 : Nat := 0x300230003002300

def w36 : Nat := 0x303000003030000

def w37 : Nat := 0x303aaaa0303aaaa

def w38 : Nat := 0xa000a000a000a00

def w39 : Nat := 0xa00aaaa0a00aaaa

def w40 : Nat := 0xa00ff000a00ff00

def w41 : Nat := 0xa0a0a0a0a0a0a0a

def w42 : Nat := 0xa0aff0a0a0aff0a

def w43 : Nat := 0xaaa00aa0aaa00aa

def w44 : Nat := 0xf000f000f000f00

def w45 : Nat := 0xf00afaa0f00afaa

def w46 : Nat := 0xf0f00000f0f0000

def w47 : Nat := 0xf0faaaa0f0faaaa

def w48 : Nat := 0x1133000011330000

def w49 : Nat := 0x2000303020003030

def w50 : Nat := 0x2020222220202222

def w51 : Nat := 0x2022202220222022

def w52 : Nat := 0x2200220022002200

def w53 : Nat := 0x2200222222002222

def w54 : Nat := 0x2222002222220022

def w55 : Nat := 0x2222202022222020

def w56 : Nat := 0x2222222222222222

def w57 : Nat := 0x22aa22aa22aa22aa

def w58 : Nat := 0x3010321030103210

def w59 : Nat := 0x3030103030301030

def w60 : Nat := 0x3030303030303030

def w61 : Nat := 0x3030323030303230

def w62 : Nat := 0x3030323230303232

def w63 : Nat := 0x3032323230323232

def w64 : Nat := 0x30ba32ba30ba32ba

def w65 : Nat := 0x3133303031333030

def w66 : Nat := 0x3300330033003300

def w67 : Nat := 0x3333000033330000

def w68 : Nat := 0x3333020233330202

def w69 : Nat := 0x3333220033332200

def w70 : Nat := 0x3333303033333030

def w71 : Nat := 0x4444444444444444

def w72 : Nat := 0x44cc44cc44cc44cc

def w73 : Nat := 0x4c4c4c4c4c4c4c4c

def w74 : Nat := 0x5050505050505050

def w75 : Nat := 0x55005f0055005f00

def w76 : Nat := 0x5500ff005500ff00

def w77 : Nat := 0x55ff000055ff0000

def w78 : Nat := 0x55ff50f055ff50f0

def w79 : Nat := 0x55ffaa0055ffaa00

def w80 : Nat := 0x55ffaaaa55ffaaaa

def w81 : Nat := 0x5f0055005f005500

def w82 : Nat := 0x5f005f005f005f00

def w83 : Nat := 0x75ff303075ff3030

def w84 : Nat := 0x8080808080808080

def w85 : Nat := 0x80cc80cc80cc80cc

def w86 : Nat := 0x8800cccc8800cccc

def w87 : Nat := 0x8888888888888888

def w88 : Nat := 0x8a8a8a8a8a8a8a8a

def w89 : Nat := 0x8c8c8c8c8c8c8c8c

def w90 : Nat := 0xa000a000a000a000

def w91 : Nat := 0xa000aa00a000aa00

def w92 : Nat := 0xa000f0f0a000f0f0

def w93 : Nat := 0xa0a0a0a0a0a0a0a0

def w94 : Nat := 0xa0a0aaa0a0a0aaa0

def w95 : Nat := 0xa0a0aaaaa0a0aaaa

def w96 : Nat := 0xa0aaa0aaa0aaa0aa

def w97 : Nat := 0xa800aa00a800aa00

def w98 : Nat := 0xa8a88888a8a88888

def w99 : Nat := 0xaa000000aa000000

def w100 : Nat := 0xaa002200aa002200

def w101 : Nat := 0xaa00a000aa00a000

def w102 : Nat := 0xaa00aa00aa00aa00

def w103 : Nat := 0xaa00aa88aa00aa88

def w104 : Nat := 0xaa00aaaaaa00aaaa

def w105 : Nat := 0xaa02aa00aa02aa00

def w106 : Nat := 0xaa22aa22aa22aa22

def w107 : Nat := 0xaaaa0000aaaa0000

def w108 : Nat := 0xaaaa00aaaaaa00aa

def w109 : Nat := 0xaaaa0a00aaaa0a00

def w110 : Nat := 0xaaaaa0a0aaaaa0a0

def w111 : Nat := 0xaaaaaaaaaaaaaaaa

def w112 : Nat := 0xab03aa00ab03aa00

def w113 : Nat := 0xaf0faa00af0faa00

def w114 : Nat := 0xafaa0f00afaa0f00

def w115 : Nat := 0xbb33aa00bb33aa00

def w116 : Nat := 0xcc00cc00cc00cc00

def w117 : Nat := 0xcc44cc44cc44cc44

def w118 : Nat := 0xcc4ccc4ccc4ccc4c

def w119 : Nat := 0xcccc0000cccc0000

def w120 : Nat := 0xcccc4444cccc4444

def w121 : Nat := 0xcccc44cccccc44cc

def w122 : Nat := 0xcccccccccccccccc

def w123 : Nat := 0xcccceecccccceecc

def w124 : Nat := 0xcccceeeecccceeee

def w125 : Nat := 0xccccffccccccffcc

def w126 : Nat := 0xcceecceecceeccee

def w127 : Nat := 0xcceeeeeecceeeeee

def w128 : Nat := 0xcfcfcccccfcfcccc

def w129 : Nat := 0xddffccccddffcccc

def w130 : Nat := 0xddffeeccddffeecc

def w131 : Nat := 0xeccceecceccceecc

def w132 : Nat := 0xececeeeeececeeee

def w133 : Nat := 0xeceeeceeeceeecee

def w134 : Nat := 0xeecceecceecceecc

def w135 : Nat := 0xeeeecceeeeeeccee

def w136 : Nat := 0xeeeeececeeeeecec

def w137 : Nat := 0xeeeeeeeeeeeeeeee

def w138 : Nat := 0xf000fa00f000fa00

def w139 : Nat := 0xf000ff00f000ff00

def w140 : Nat := 0xf0505050f0505050

def w141 : Nat := 0xf0f03232f0f03232

def w142 : Nat := 0xf0f05050f0f05050

def w143 : Nat := 0xf0f050f0f0f050f0

def w144 : Nat := 0xf0f07272f0f07272

def w145 : Nat := 0xf0f0d8d8f0f0d8d8

def w146 : Nat := 0xf0f0f0f0f0f0f0f0

def w147 : Nat := 0xf0f0faf0f0f0faf0

def w148 : Nat := 0xf0f0fafaf0f0fafa

def w149 : Nat := 0xf0f0fff0f0f0fff0

def w150 : Nat := 0xf0fafafaf0fafafa

def w151 : Nat := 0xf0ff0000f0ff0000

def w152 : Nat := 0xf2f2f2f2f2f2f2f2

def w153 : Nat := 0xf500f500f500f500

def w154 : Nat := 0xf5f50000f5f50000

def w155 : Nat := 0xf5ff0000f5ff0000

def w156 : Nat := 0xf5fff0f0f5fff0f0

def w157 : Nat := 0xfa50fa50fa50fa50

def w158 : Nat := 0xfaf00000faf00000

def w159 : Nat := 0xfaf0faf0faf0faf0

def w160 : Nat := 0xfafaf0f0fafaf0f0

def w161 : Nat := 0xfc00aa00fc00aa00

def w162 : Nat := 0xfc00dc00fc00dc00

def w163 : Nat := 0xfc00dcdcfc00dcdc

def w164 : Nat := 0xfc00fe00fc00fe00

def w165 : Nat := 0xfc00feaafc00feaa

def w166 : Nat := 0xfc00ff00fc00ff00

def w167 : Nat := 0xfc545454fc545454

def w168 : Nat := 0xfc54fe54fc54fe54

def w169 : Nat := 0xfc54fedcfc54fedc

def w170 : Nat := 0xfcccfeccfcccfecc

def w171 : Nat := 0xfcdcdcdcfcdcdcdc

def w172 : Nat := 0xfcdcfedcfcdcfedc

def w173 : Nat := 0xfcfc0000fcfc0000

def w174 : Nat := 0xfcfc5454fcfc5454

def w175 : Nat := 0xfcfcaaaafcfcaaaa

def w176 : Nat := 0xfcfcdcdcfcfcdcdc

def w177 : Nat := 0xfcfcfcfcfcfcfcfc

def w178 : Nat := 0xfcfcfedcfcfcfedc

def w179 : Nat := 0xfcfcfefcfcfcfefc

def w180 : Nat := 0xfcfcfefefcfcfefe

def w181 : Nat := 0xfcfefefefcfefefe

def w182 : Nat := 0xfcffccccfcffcccc

def w183 : Nat := 0xfcffdcdcfcffdcdc

def w184 : Nat := 0xfdfdccccfdfdcccc

def w185 : Nat := 0xfdff5454fdff5454

def w186 : Nat := 0xfdffccccfdffcccc

def w187 : Nat := 0xfdffdcdcfdffdcdc

def w188 : Nat := 0xfdfffcfcfdfffcfc

def w189 : Nat := 0xff000000ff000000

def w190 : Nat := 0xff000a00ff000a00

def w191 : Nat := 0xff005500ff005500

def w192 : Nat := 0xff00aaaaff00aaaa

def w193 : Nat := 0xff00f000ff00f000

def w194 : Nat := 0xff00f500ff00f500

def w195 : Nat := 0xff00ff00ff00ff00

def w196 : Nat := 0xff00ffaaff00ffaa

def w197 : Nat := 0xff030000ff030000

def w198 : Nat := 0xff03ff00ff03ff00

def w199 : Nat := 0xff0a0a0aff0a0a0a

def w200 : Nat := 0xff550000ff550000

def w201 : Nat := 0xff88ff88ff88ff88

def w202 : Nat := 0xffa0ffa0ffa0ffa0

def w203 : Nat := 0xffaaaaaaffaaaaaa

def w204 : Nat := 0xffaafaaaffaafaaa

def w205 : Nat := 0xffccffccffccffcc

def w206 : Nat := 0xffdcffdcffdcffdc

def w207 : Nat := 0xfff0f0f0fff0f0f0

def w208 : Nat := 0xfffc5554fffc5554

def w209 : Nat := 0xfffcffdcfffcffdc

def w210 : Nat := 0xffff0000ffff0000

def w211 : Nat := 0xffff00aaffff00aa

def w212 : Nat := 0xffff0a00ffff0a00

def w213 : Nat := 0xffff0a0affff0a0a

def w214 : Nat := 0xffff0f00ffff0f00

def w215 : Nat := 0xffff2200ffff2200

def w216 : Nat := 0xffff5050ffff5050

def w217 : Nat := 0xffffa0aaffffa0aa

def w218 : Nat := 0xffffaa00ffffaa00

def w219 : Nat := 0xffffaaaaffffaaaa

def w220 : Nat := 0xffffccccffffcccc

def w221 : Nat := 0xffffceceffffcece

def w222 : Nat := 0xffffdcdcffffdcdc

def w223 : Nat := 0xffffeeccffffeecc

def w224 : Nat := 0xfffff0f0fffff0f0

def w225 : Nat := 0xfffff500fffff500

def w226 : Nat := 0xffffff00ffffff00

def w227 : Nat := 0xffffffff00000000

def n8_T : Nat := 0x8080808080808080
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
theorem n8_L : LowN true n8_R n8_T 2 := lowCount n8_B (by decide)

def n26_T : Nat := 0x7c7c7c7c7c7c7c7c
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,16,32,64]
def n26_QM : List Nat := [1,2,0x80]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 7 5 3 8 0x1249 0x7fff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d1_0 : List (List Nat) := [[w89,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l1_0 : LevelN true n26_T 1 n26_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 0) rfl rfl (by decide +kernel)
def n26_d1 : List (List Nat) := n26_d1_0
theorem n26_l1 : LevelN true n26_T 1 n26_d1 := n26_l1_0
def n26_x1 := toC16 n26_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len1 : 1 = n26_d1.length := by decide +kernel
def n26_d2_0 : List (List Nat) := [[w87,w122,w146],[w71,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2_0 : LevelN true n26_T 2 n26_d2_0 :=
  levelStep_fast (nl := 1) (nx := n26_x1) (hintWords 2 64 [1]) n26_cfg n26_l1 n26_len1 rfl (by decide +kernel)
def n26_d2 : List (List Nat) := n26_d2_0
theorem n26_l2 : LevelN true n26_T 2 n26_d2 := n26_l2_0
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 2 = n26_d2.length := by decide +kernel
def n26_d3_0 : List (List Nat) := [[w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 2) (nx := n26_x2) (hintWords 4 32 [0xe4]) n26_cfg n26_l2 n26_len2 rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0x7e7e7e7e7e7e7e7e
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,16,32,64]
def n27_QM : List Nat := [1,0x80]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 3 6 2 4 0x555 0xfff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d2_0 : List (List Nat) := [[w87,w137,w146],[w111,w122,w152],[w88,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 1) rfl rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 3 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w87,w111,w122,w146],[w111,w122,w137,w146],[w41,w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 3) (nx := n27_x2) (hintWords 16 16 [0xb400]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 3 = n27_d3.length := by decide +kernel
def n27_d4_0 : List (List Nat) := [[w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 3) (nx := n27_x3) (hintWords 32 12 [0x8a1497088359420]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0x3e3e3e3e3e3e3e3e
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,16,32]
def n28_QM : List Nat := [1,64,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 7 5 3 8 0x1249 0x7fff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d1_0 : List (List Nat) := [[w122,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l1_0 : LevelN true n28_T 1 n28_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 0) rfl rfl (by decide +kernel)
def n28_d1 : List (List Nat) := n28_d1_0
theorem n28_l1 : LevelN true n28_T 1 n28_d1 := n28_l1_0
def n28_x1 := toC16 n28_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len1 : 1 = n28_d1.length := by decide +kernel
def n28_d2_0 : List (List Nat) := [[w122,w137,w146],[w41,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 1) (nx := n28_x1) (hintWords 2 64 [1]) n28_cfg n28_l1 n28_len1 rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 2 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 2) (nx := n28_x2) (hintWords 4 32 [0x6c]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0x1ffa1ffa1ffa1ffa
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n29_B n27_B n27_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,5,[0,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def n29_QM : List Nat := [1,4,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 13 13 31 11 5 32 0x4210842108421 0x7fffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d5_0 : List (List Nat) := [[w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87654321000000,0xcba90000000000]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n32_T : Nat := 0xe4e4e4e4e4e4e4e4
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,32,64,0x80]
def n32_QM : List Nat := [1,2,8,16]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 15 4 4 16 0x1111 0xffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 1 = n32_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 3 :=
  lowSearch n32_B n32_l2 (by decide +kernel)

def n33_T : Nat := 0x8282828282828282
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,0x80]
def n33_QM : List Nat := [1,4,8,16,32,64]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 63 2 6 64 65 0xfff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d1_0 : List (List Nat) := [[w41,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l1_0 : LevelN true n33_T 1 n33_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 0) rfl rfl (by decide +kernel)
def n33_d1 : List (List Nat) := n33_d1_0
theorem n33_l1 : LevelN true n33_T 1 n33_d1 := n33_l1_0
def n33_x1 := toC16 n33_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len1 : 1 = n33_d1.length := by decide +kernel
def n33_d2_0 : List (List Nat) := [[w87,w111,w146],[w41,w111,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 1) (nx := n33_x1) (hintWords 2 64 [0]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 2 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 2) (nx := n33_x2) (hintWords 4 32 [0x6c]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)

def n40_T : Nat := 0x7fe47fe47fe47fe4
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],true) :=
  mkSlice (w := 2) n40_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xf0f0,5,[0,1,3],false) :=
  mkSlice (w := 4) n40_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n40_B n32_B n32_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],true),(0xf0f0,5,[0,1,3],false),(0xff,3,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(0,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(1,[]),(0,[]),(3,[]),(2,[(2,0,2),(2,1,3)]),(1,[(0,0,1)]),(2,[(3,1,2),(2,0,3)]),(1,[(2,0,2)]),(2,[(3,0,2),(2,1,3)]),(0,[(0,0,1)]),(0,[(3,0,1),(2,2,3)]),(1,[(2,0,2),(0,0,1)]),(2,[(3,0,1),(1,2,3)]),(1,[(0,0,1),(2,0,2)]),(0,[(0,0,2)]),(2,[(3,0,1),(2,2,3)]),(1,[(0,0,2)]),(2,[(2,0,2),(1,1,3)]),(2,[(2,1,2),(2,0,3)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[2,5,6,7,8,9,10,11,12,13,14],[0,1,3,4,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n40_QM : List Nat := [1,2,8,16,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 30 30 31 11 5 32 0x4210842108421 0x7fffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d2_0 : List (List Nat) := [[w93,w117,w202],[w82,w93,w117]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [21]) n40_cfg (LevelN_nil true n40_T 1) rfl rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 2 = n40_d2.length := by decide +kernel
def n40_d3_0 : List (List Nat) := [[w93,w122,w195,w201],[w16,w93,w122,w195],[w73,w87,w93,w195],[w26,w87,w93,w195],[w90,w111,w122,w202],[w20,w93,w122,w202],[w93,w111,w118,w195],[w85,w93,w111,w195],[w20,w82,w93,w122],[w20,w93,w126,w195],[w20,w93,w117,w195],[w93,w117,w122,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 2) (nx := n40_x2) (hintWords 32 12 [0x62efb7fcf]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3_1 : List (List Nat) := [[w93,w117,w195],[w57,w93,w122,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_1 : LevelN true n40_T 3 n40_d3_1 :=
  levelStep_fast (nl := 2) (nx := n40_x2) (hintWords 32 12 [0xfc67fe]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := (n40_d3_0 ++ n40_d3_1)
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := (LevelN_append n40_l3_0 n40_l3_1)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 14 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w111,w122,w146,w195,w201],[w16,w111,w122,w146,w195],[w87,w93,w122,w195],[w20,w87,w122,w146,w195],[w26,w87,w111,w146,w195],[w84,w93,w111,w122,w195],[w73,w93,w111,w122,w195],[w90,w93,w111,w122,w195],[w93,w111,w122,w195,w202],[w18,w93,w111,w122,w195],[w82,w93,w111,w122,w195],[w20,w93,w122,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 14) (nx := n40_x3) (hintWords 64 10 [0x41f78334001f3de,0x140a14d2461420,0x4040058e2886803,0x9df0009a5400164,0x165a68c536aa68]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4_1 : List (List Nat) := [[w93,w111,w116,w122,w195],[w26,w93,w111,w122,w195],[w72,w111,w122,w146,w195],[w20,w111,w126,w146,w195],[w20,w111,w117,w146,w195],[w111,w117,w122,w146,w195],[w111,w117,w146,w195],[w57,w111,w122,w146,w195],[w106,w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_1 : LevelN true n40_T 4 n40_d4_1 :=
  levelStep_fast (nl := 14) (nx := n40_x3) (hintWords 64 10 [0x7273da84d7d9acd,0x64f3ea3d9497a68,0x76b3d2]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := (n40_d4_0 ++ n40_d4_1)
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := (LevelN_append n40_l4_0 n40_l4_1)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 21 = n40_d4.length := by decide +kernel
def n40_d5_0 : List (List Nat) := [[w87,w111,w122,w146,w195],[w93,w111,w122,w195],[w102,w111,w122,w146,w195],[w20,w111,w122,w146,w195],[w111,w116,w122,w146,w195],[w26,w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 21) (nx := n40_x4) (hintWords 64 10 [0x78e0400010cd08c,0x6004d34c34d39f,0x423000022321341,0x34d80da279a5910,0x42a36934d34d34d,0x4b0c30e18e42b,0x34e34d10d1cd100,0xb8c30cb5f10e6db,0x36114d180006c2f,0x48d34d3861a918d,0x388a9964dc4d392,0x38c30b30800020a,0x2883b234d7cc,0x38a28aacc88930a,0xc30c]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 6 = n40_d5.length := by decide +kernel
def n40_d6_0 : List (List Nat) := [[w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_0 : LevelN true n40_T 6 n40_d6_0 :=
  levelStep_fast (nl := 6) (nx := n40_x5) (hintWords 64 10 [0x7c034c35e,0x322000000361360,0x323]) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_d6 : List (List Nat) := n40_d6_0
theorem n40_l6 : LevelN true n40_T 6 n40_d6 := n40_l6_0
def n40_x6 := toC16 n40_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len6 : 1 = n40_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 7 :=
  lowSearch n40_B n40_l6 (by decide +kernel)

def n48_T : Nat := 0x7fec7fec7fec7fec
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n48_B n27_B n27_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[2,3,5,6,7,8,9,10,11,12,13,14],[0,1,4,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n48_QM : List Nat := [1,2,16,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 13 13 15 12 4 16 0x111111111111 0xffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d5_0 : List (List Nat) := [[w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba9876543210]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n56_T : Nat := 0xa002a002a002a002
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n56_B n28_B n28_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[1,13,15],[0,2,3,4,5,6,7,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,0x2000,0x8000]
def n56_QM : List Nat := [1,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)

def n65_T : Nat := 0x57fe57fe57fe57fe
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n65_B n27_B n27_L (by decide +kernel)
def n65_Z : List SliceD := [(0x3333,5,[0,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n65_s0
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[1,2,3,4,5,6,7,8,9,10,12,14],[0,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x4000]
def n65_QM : List Nat := [1,0x800,0x2000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 13 13 15 12 4 16 0x111111111111 0xffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d5_0 : List (List Nat) := [[w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x876543210000,0xcba9000000000]) n65_cfg (LevelN_nil true n65_T 4) rfl rfl (by decide +kernel)
def n65_d5 : List (List Nat) := n65_d5_0
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := n65_l5_0
def n65_x5 := toC16 n65_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len5 : 1 = n65_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 6 :=
  lowSearch n65_B n65_l5 (by decide +kernel)

def n70_T : Nat := 0xfedcfedcfedcfedc
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
def n70_Z : List SliceD := []
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by simp [n70_Z]
def n70_C : List (Nat × List (Nat × Nat × Nat)) := []
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[2,3,4,6,7,9,10,11,12,13,14,15],[0,1,5,8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [4,8,16,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n70_QM : List Nat := [1,2,32,0x100]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w111,w122,w146,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 2) rfl rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 1 = n70_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 4 :=
  lowSearch n70_B n70_l3 (by decide +kernel)

def n71_T : Nat := 0xa800a800a800a800
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
theorem n71_L : LowN true n71_R n71_T 3 := lowCount n71_B (by decide)

def n72_T : Nat := 0x57fffedc57fffedc
def n72_R : List Nat := [0,1,2,3,4]
def n72_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n72_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s1 : SliceProp true n72_R n72_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n72_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s2 : SliceProp true n72_R n72_T (0xc0c0c0c,2,[0,3,4],true) :=
  mkSlice (w := 2) n72_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s3 : SliceProp true n72_R n72_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n72_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s4 : SliceProp true n72_R n72_T (0xf0f0f0f0,5,[0,1,3,4],true) :=
  mkSlice (w := 4) n72_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s5 : SliceProp true n72_R n72_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n72_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s6 : SliceProp true n72_R n72_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n72_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s7 : SliceProp true n72_R n72_T (0xffff0000,3,[0,1,2,3],true) :=
  mkSlice (w := 16) n72_B n71_B n71_L (by decide +kernel)
def n72_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xc0c0c0c,2,[0,3,4],true),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],true),(0xff00ff00,6,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,3,[0,1,2,3],true)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n72_s0
  · exact n72_s1
  · exact n72_s2
  · exact n72_s3
  · exact n72_s4
  · exact n72_s5
  · exact n72_s6
  · exact n72_s7
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(3,[]),(0,[]),(4,[]),(5,[(2,0,2)]),(5,[]),(1,[(2,0,1),(2,2,4)]),(3,[(3,0,2)]),(0,[(0,1,2)]),(1,[(0,0,1),(0,2,4)]),(1,[(0,1,2),(2,0,4)]),(3,[(2,0,3)]),(1,[(3,0,2),(1,1,4)]),(1,[(3,0,2),(3,1,4)]),(1,[(0,0,2),(3,1,4)]),(6,[]),(1,[(2,0,1),(1,3,4)]),(3,[(1,0,3)]),(0,[(2,1,3)]),(5,[(2,0,2),(1,3,4)]),(3,[(1,0,3),(2,0,2)]),(4,[(2,0,2)]),(3,[(2,0,2),(1,0,3)]),(4,[(2,0,2),(1,1,3)]),(0,[(1,1,3)]),(7,[]),(4,[(2,0,3)]),(3,[(1,0,3),(2,0,3)]),(1,[(1,0,3),(2,0,3)]),(3,[(2,0,3),(1,0,3)]),(1,[(2,1,3),(2,0,4)]),(1,[(0,0,1),(3,3,4)]),(1,[(1,0,3),(1,1,4)]),(1,[(1,0,3),(3,1,4)]),(1,[(0,2,3),(1,0,4)]),(1,[(2,0,1),(3,3,4)]),(1,[(2,0,1),(2,3,4)]),(0,[(0,1,3)]),(1,[(0,0,1),(0,3,4)]),(1,[(0,1,3),(2,0,4)]),(3,[(3,0,3)]),(0,[(0,1,3),(1,0,4)]),(2,[]),(4,[(1,1,3)]),(3,[(3,0,3),(1,1,4)]),(1,[(3,0,3),(1,1,4)]),(1,[(3,0,3),(3,1,4)]),(1,[(0,0,3),(3,1,4)]),(3,[(2,0,2)]),(1,[(2,0,1),(2,0,2)]),(1,[(2,0,2),(2,0,1)]),(1,[(2,0,2),(1,0,1)]),(1,[(2,0,3),(3,1,4)]),(1,[(2,0,3),(0,1,4)]),(1,[(2,0,1),(2,0,3)]),(1,[(2,0,1),(1,0,3)]),(1,[(2,0,3),(2,0,1)]),(1,[(2,0,3),(1,0,1)]),(5,[(2,0,3)]),(3,[(0,0,2)]),(5,[(1,0,2)]),(1,[(0,0,2),(2,1,4)]),(1,[(0,0,2),(3,0,1)]),(4,[(0,0,2)]),(1,[(0,0,2),(1,1,2)]),(1,[(0,0,2),(2,1,2)]),(5,[(0,0,2)]),(0,[(3,1,2)]),(1,[(0,0,2),(3,3,4)]),(0,[(2,2,3)]),(5,[(1,0,3),(2,0,3)]),(5,[(0,0,3),(1,0,3)]),(5,[(0,0,3)]),(1,[(0,2,3),(2,0,4)]),(1,[(0,0,2),(0,3,4)]),(1,[(0,0,3),(2,2,4)]),(1,[(0,0,2),(2,3,4)]),(0,[(0,2,3)]),(5,[(1,0,3)]),(5,[(1,0,3),(0,0,3)]),(0,[(1,2,3),(0,2,3)]),(5,[(2,0,3),(1,0,3)]),(0,[(3,2,3)]),(1,[(0,0,2),(1,0,3)]),(1,[(0,0,2),(1,2,3)]),(1,[(0,0,2),(3,2,3)]),(1,[(0,0,2),(1,3,4)]),(3,[(0,0,2),(1,3,4)]),(0,[(1,2,3)]),(1,[(1,2,3),(0,0,4)]),(1,[(2,0,2),(3,3,4)]),(0,[(0,2,3),(1,2,3)]),(2,[(0,1,2)]),(1,[(1,0,3),(0,2,4)]),(1,[(3,0,2),(3,3,4)]),(5,[(2,0,3),(1,1,4)]),(5,[(2,0,3),(1,2,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(2,2,3),(1,1,4)]),(1,[(2,2,3),(2,0,4)]),(1,[(2,0,3),(0,2,4)]),(0,[(2,2,3),(2,1,4)]),(5,[(2,0,3),(2,2,4)]),(1,[(2,0,3),(2,2,4)]),(3,[(0,0,2),(3,3,4)]),(5,[(3,0,3),(1,1,4)]),(5,[(3,0,3),(1,2,4)]),(5,[(3,0,3)]),(1,[(0,0,3),(3,2,4)]),(1,[(3,2,3),(2,0,4)]),(0,[(3,2,3),(1,0,4)]),(1,[(3,0,2),(0,3,4)]),(1,[(3,0,3),(2,2,4)]),(1,[(2,0,3),(3,2,4)]),(1,[(0,0,2),(2,0,3)]),(3,[(3,2,3),(2,0,4)]),(7,[(1,1,2)]),(1,[(2,0,3),(0,0,2)]),(3,[(2,0,3),(0,0,2)]),(1,[(2,0,3),(3,0,2)]),(0,[(3,2,3),(1,1,4)]),(4,[(2,0,3),(0,0,2)]),(3,[(0,0,2),(0,2,3)]),(3,[(2,2,3),(0,0,2)]),(1,[(3,0,1),(2,2,4)]),(1,[(0,0,2),(0,1,4)]),(1,[(2,0,2),(0,0,2)]),(4,[(2,0,1),(0,0,2)]),(1,[(0,0,2),(0,0,1)]),(3,[(2,0,2),(0,0,2)]),(1,[(0,0,2),(3,1,2)]),(0,[(3,1,2),(2,3,4)]),(4,[(1,1,3),(2,0,2)]),(1,[(3,1,2),(2,0,2)]),(1,[(3,1,2),(0,0,2)]),(3,[(0,2,3),(2,0,4)]),(5,[(1,2,3)]),(3,[(1,2,3),(0,0,4)]),(1,[(3,1,3),(1,0,4)]),(5,[(3,2,3),(1,0,4)]),(0,[(3,1,3),(2,2,4)]),(5,[(3,2,3),(2,0,4)]),(0,[(3,1,3)]),(5,[(3,2,3)]),(1,[(0,2,3),(2,0,2)]),(1,[(0,2,3),(0,0,2)]),(1,[(0,0,2),(0,2,3)]),(0,[(3,1,2),(0,3,4)]),(0,[(0,1,2),(0,3,4)]),(1,[(0,0,2),(2,2,3)]),(1,[(2,2,3),(2,0,2)]),(1,[(2,2,3),(0,0,2)]),(0,[(1,1,2)]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2),(1,0,1)]),(3,[(0,0,2),(0,3,4)]),(5,[(1,0,2),(3,3,4)]),(1,[(0,0,2),(3,0,3)]),(0,[(3,2,3),(2,1,4)]),(3,[(0,0,2),(2,3,4)]),(4,[(0,0,2),(2,0,3)]),(3,[(0,0,2),(2,0,3)]),(0,[(3,0,1),(0,3,4)]),(0,[(1,0,1),(0,3,4)]),(3,[(0,0,2),(1,0,3)]),(1,[(1,1,3),(2,0,2)]),(1,[(0,0,2),(1,1,3)]),(3,[(0,0,2),(0,0,3)]),(1,[(0,0,2),(3,1,3)]),(1,[(0,0,2),(2,1,3)]),(1,[(0,0,2),(0,1,3)]),(1,[(3,1,3),(2,0,2)]),(1,[(3,1,3),(0,0,2)]),(1,[(2,0,2),(2,0,3)]),(3,[(2,0,2),(2,0,3)]),(0,[(1,0,1),(2,3,4)]),(0,[(3,0,1),(2,3,4)]),(4,[(2,0,2),(3,1,4)]),(4,[(2,0,2),(0,1,4)]),(4,[(2,1,3),(2,0,2)]),(3,[(2,0,3),(2,0,2)]),(1,[(2,0,2),(1,0,3)]),(1,[(2,0,3),(2,0,2)]),(1,[(1,1,3),(0,0,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(3,1,3)]),(1,[(2,0,2),(2,1,3)]),(0,[(1,0,3),(3,1,4)]),(4,[(2,0,2),(2,0,1)]),(1,[(2,0,2),(0,1,3)]),(1,[(0,0,3),(2,0,3)]),(1,[(2,0,3),(1,1,4)]),(1,[(2,0,3),(2,1,4)]),(1,[(0,0,3),(1,0,3)]),(1,[(2,0,3),(0,0,3)]),(1,[(2,0,3),(3,0,3)]),(5,[(2,0,3),(0,0,3)]),(3,[(0,0,3)]),(1,[(0,0,3),(2,1,4)]),(4,[(0,0,3)]),(1,[(0,0,3),(1,1,3)]),(1,[(0,0,3),(1,2,4)]),(1,[(0,0,3),(1,2,3)]),(1,[(3,0,2),(2,3,4)]),(1,[(3,1,2),(2,0,3)]),(1,[(1,1,3),(2,0,3)]),(1,[(0,0,3),(3,1,3)]),(1,[(3,0,1),(2,3,4)]),(1,[(3,1,3),(2,0,3)]),(1,[(3,1,3),(0,0,3)]),(1,[(2,2,3),(2,0,3)]),(1,[(1,0,3),(3,1,2)]),(1,[(1,0,3),(1,1,2)]),(1,[(1,0,3),(0,1,2)]),(4,[(1,0,3)]),(1,[(3,1,2),(1,0,3)]),(1,[(1,0,3),(1,1,3)]),(1,[(1,1,3),(1,0,3)]),(1,[(1,0,3),(3,1,3)]),(5,[(2,0,2),(3,3,4)]),(1,[(1,0,3),(2,1,3)]),(1,[(1,0,3),(2,1,4)]),(1,[(1,0,3),(0,1,3)]),(1,[(3,1,3),(1,0,3)]),(1,[(0,2,3),(1,0,3)]),(1,[(1,0,3),(0,2,3)]),(1,[(1,0,3),(2,2,3)]),(1,[(1,0,3),(3,2,3)]),(1,[(0,2,3),(2,0,3)]),(1,[(1,0,3),(1,2,3)]),(1,[(1,0,3),(1,2,4)]),(1,[(1,0,3),(2,2,4)]),(1,[(2,2,3),(1,0,3)]),(1,[(2,0,3),(3,0,1)]),(1,[(2,0,3),(3,1,3)]),(4,[(2,0,1),(3,3,4)]),(3,[(3,1,3),(2,0,4)]),(3,[(0,1,3),(2,0,4)]),(1,[(2,0,3),(1,2,4)]),(1,[(2,0,3),(1,0,2)]),(1,[(2,0,3),(3,2,3)]),(3,[(2,0,3),(2,2,4)]),(1,[(3,0,2),(1,3,4)]),(0,[(1,2,3),(3,1,4)]),(4,[(2,0,3),(1,1,3)]),(1,[(3,0,1),(1,3,4)]),(1,[(1,1,3),(0,0,3)]),(1,[(2,0,3),(1,1,3)]),(3,[(0,2,3)]),(1,[(1,0,2),(3,3,4)]),(3,[(2,2,3)]),(1,[(2,0,3),(1,2,3)]),(1,[(2,0,3),(0,1,3)]),(7,[(1,1,2),(0,3,4)]),(4,[(2,0,1),(1,3,4)]),(1,[(2,0,3),(0,2,3)]),(1,[(2,0,3),(3,1,2)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(0,1,2)]),(1,[(2,0,3),(2,1,3)]),(1,[(2,0,3),(1,0,3)]),(1,[(2,0,3),(2,2,3)]),(1,[(3,1,2),(2,0,4)]),(1,[(2,0,2),(1,1,4)]),(1,[(2,0,1),(3,2,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(1,0,3),(3,2,4)]),(1,[(3,1,2),(1,3,4)]),(5,[(2,2,3)]),(5,[(2,2,3),(2,0,4)]),(3,[(1,2,3)]),(1,[(1,2,3),(1,1,4)]),(1,[(1,2,3),(3,1,4)]),(1,[(2,1,3),(2,2,4)]),(1,[(0,1,2),(3,3,4)]),(1,[(3,1,2),(3,3,4)]),(1,[(3,1,2),(2,3,4)]),(5,[(0,2,3),(2,0,4)]),(5,[(0,2,3)]),(3,[(3,2,3),(1,1,4)]),(5,[(0,2,3),(1,1,4)]),(1,[(3,2,3),(1,1,4)]),(3,[(3,2,3)]),(1,[(3,1,3),(3,2,4)]),(1,[(0,1,2),(0,3,4)]),(1,[(0,1,3),(2,2,4)]),(1,[(3,1,2),(0,3,4)]),(1,[(1,1,3),(0,0,4)]),(1,[(0,0,3),(1,1,4)]),(1,[(0,0,1),(1,3,4)]),(1,[(2,1,2),(1,3,4)]),(1,[(1,1,3),(0,2,4)]),(1,[(2,0,2),(2,1,4)]),(1,[(0,2,3),(1,1,4)]),(1,[(0,1,2),(1,3,4)]),(1,[(3,1,3),(2,0,4)]),(1,[(0,0,1),(2,3,4)]),(1,[(3,1,3),(2,2,4)]),(1,[(2,2,3),(1,1,4)]),(1,[(0,1,2),(2,3,4)]),(3,[(0,2,3),(1,0,4)]),(1,[(2,0,2),(2,3,4)]),(3,[(1,0,3),(0,2,4)]),(1,[(0,2,3),(2,1,4)]),(1,[(0,2,3),(2,2,3)]),(1,[(0,2,3),(1,2,3)]),(1,[(2,2,3),(0,2,3)]),(1,[(2,2,3),(3,2,3)]),(1,[(2,2,3),(1,0,4)]),(1,[(2,0,2),(1,3,4)]),(1,[(2,2,3),(2,1,4)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[[]],[2,3,4,7,9,10,11,12,13,15,16,17,19,21,23,25],[0,1,5,8,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [4,8,16,0x80,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x2000000]
def n72_QM : List Nat := [1,2,32,0x100,0x8000000,0x20000000,0x80000000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 335 335 127 16 7 128 0x204081020408102040810204081 0xffffffffffffffffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d1_0 : List (List Nat) := [[w169,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l1_0 : LevelN true n72_T 1 n72_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n72_cfg (LevelN_nil true n72_T 0) rfl rfl (by decide +kernel)
def n72_d1 : List (List Nat) := n72_d1_0
theorem n72_l1 : LevelN true n72_T 1 n72_d1 := n72_l1_0
def n72_x1 := toC16 n72_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len1 : 1 = n72_d1.length := by decide +kernel
def n72_d2_0 : List (List Nat) := [[w171,w189,w218],[w24,w171,w218],[w122,w167,w218],[w123,w168,w210],[w9,w102,w183],[w102,w178,w210],[w102,w183,w210],[w102,w182,w216],[w134,w167,w210],[w102,w167,w220],[w102,w187,w210],[w102,w186,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l2_0 : LevelN true n72_T 2 n72_d2_0 :=
  levelStep_fast (nl := 1) (nx := n72_x1) (hintWords 2 64 []) n72_cfg n72_l1 n72_len1 rfl (by decide +kernel)
def n72_d2_1 : List (List Nat) := [[w99,w171,w218],[w99,w176,w218],[w102,w174,w223],[w9,w102,w187],[w102,w129,w185],[w102,w129,w174],[w102,w174,w220],[w100,w176,w210],[w103,w176,w210],[w97,w176,w210],[w102,w174,w222],[w9,w112,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l2_1 : LevelN true n72_T 2 n72_d2_1 :=
  levelStep_fast (nl := 1) (nx := n72_x1) (hintWords 2 64 []) n72_cfg n72_l1 n72_len1 rfl (by decide +kernel)
def n72_d2_2 : List (List Nat) := [[w131,w157,w210],[w102,w172,w210],[w102,w131,w216],[w19,w180,w210],[w6,w168,w210],[w20,w178,w210],[w168,w176,w210],[w105,w176,w210],[w29,w176,w210],[w8,w176,w197],[w27,w164,w210],[w161,w176,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l2_2 : LevelN true n72_T 2 n72_d2_2 :=
  levelStep_fast (nl := 1) (nx := n72_x1) (hintWords 512 7 [0x8a9d29f4f]) n72_cfg n72_l1 n72_len1 rfl (by decide +kernel)
def n72_d2_3 : List (List Nat) := [[w172,w189,w210],[w24,w172,w210],[w17,w171,w210],[w23,w171,w210],[w123,w167,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l2_3 : LevelN true n72_T 2 n72_d2_3 :=
  levelStep_fast (nl := 1) (nx := n72_x1) (hintWords 2 64 []) n72_cfg n72_l1 n72_len1 rfl (by decide +kernel)
def n72_d2 : List (List Nat) := ((n72_d2_0 ++ n72_d2_1) ++ (n72_d2_2 ++ n72_d2_3))
theorem n72_l2 : LevelN true n72_T 2 n72_d2 := (LevelN_append (LevelN_append n72_l2_0 n72_l2_1) (LevelN_append n72_l2_2 n72_l2_3))
def n72_x2 := toC16 n72_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len2 : 41 = n72_d2.length := by decide +kernel
def n72_d3_0 : List (List Nat) := [[w122,w174,w195,w218],[w56,w177,w189,w218],[w122,w140,w189,w218],[w24,w122,w150,w218],[w24,w122,w140,w218],[w24,w122,w177,w218],[w24,w60,w122,w218],[w111,w177,w189,w223],[w20,w123,w147,w210],[w20,w123,w143,w210],[w20,w123,w179,w210],[w20,w59,w123,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_0 : LevelN true n72_T 3 n72_d3_0 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0xa9546a14f]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_1 : List (List Nat) := [[w20,w121,w147,w210],[w24,w102,w129,w146],[w102,w108,w129,w146],[w102,w176,w191,w210],[w102,w176,w196,w210],[w0,w102,w176,w210],[w9,w31,w102,w176],[w102,w123,w142,w210],[w9,w102,w146,w182],[w74,w102,w182,w210],[w20,w131,w146,w210],[w15,w102,w177,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_1 : LevelN true n72_T 3 n72_d3_1 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x14ead554e552a68c]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_2 : List (List Nat) := [[w24,w102,w171,w210],[w24,w134,w177,w210],[w24,w122,w146,w215],[w102,w122,w167,w210],[w24,w102,w177,w220],[w24,w115,w122,w146],[w54,w102,w177,w210],[w102,w108,w177,w220],[w9,w102,w146,w186],[w74,w102,w186,w210],[w99,w122,w140,w218],[w99,w122,w142,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_2 : LevelN true n72_T 3 n72_d3_2 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x562b053a8d5eaf50,0x15cadd6ab29c]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_3 : List (List Nat) := [[w99,w111,w130,w146],[w56,w99,w177,w218],[w56,w99,w146,w223],[w99,w111,w177,w223],[w9,w102,w176,w218],[w102,w122,w174,w218],[w9,w102,w177,w223],[w54,w102,w179,w210],[w9,w102,w129,w156],[w9,w92,w102,w129],[w80,w102,w129,w146],[w53,w102,w188,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_3 : LevelN true n72_T 3 n72_d3_3 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0xaed74835c]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_4 : List (List Nat) := [[w102,w129,w142,w210],[w9,w102,w129,w148],[w9,w102,w129,w142],[w9,w102,w129,w188],[w9,w49,w102,w129],[w9,w86,w102,w156],[w9,w65,w102,w122],[w9,w77,w102,w176],[w9,w102,w129,w177],[w9,w60,w102,w129],[w77,w102,w122,w174],[w9,w83,w102,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_4 : LevelN true n72_T 3 n72_d3_4 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x2e2c160af57ebd59]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_5 : List (List Nat) := [[w102,w104,w176,w210],[w62,w102,w124,w210],[w102,w122,w145,w210],[w4,w102,w180,w210],[w9,w102,w180,w220],[w100,w122,w142,w210],[w6,w102,w176,w210],[w102,w124,w176,w210],[w4,w102,w176,w210],[w102,w120,w176,w210],[w102,w120,w142,w220],[w9,w102,w176,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_5 : LevelN true n72_T 3 n72_d3_5 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x106c563b15848241,0x106c361]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_6 : List (List Nat) := [[w9,w67,w102,w176],[w102,w176,w180,w210],[w102,w174,w176,w210],[w9,w102,w176,w222],[w9,w36,w102,w176],[w74,w102,w131,w210],[w22,w122,w148,w210],[w20,w122,w144,w210],[w6,w20,w180,w210],[w20,w62,w124,w210],[w4,w20,w180,w210],[w9,w122,w168,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_6 : LevelN true n72_T 3 n72_d3_6 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x59ecc41b2d948364,0x16bb5daad368]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_7 : List (List Nat) := [[w20,w64,w122,w210],[w20,w58,w122,w210],[w20,w62,w126,w210],[w20,w62,w117,w210],[w25,w122,w148,w210],[w20,w122,w141,w210],[w20,w124,w176,w210],[w4,w20,w176,w210],[w20,w24,w176,w210],[w8,w20,w176,w210],[w20,w176,w180,w210],[w9,w20,w176,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_7 : LevelN true n72_T 3 n72_d3_7 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0xb6db194c9]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_8 : List (List Nat) := [[w9,w20,w176,w200],[w20,w123,w148,w210],[w20,w123,w142,w210],[w111,w178,w195,w210],[w111,w176,w191,w226],[w111,w164,w176,w210],[w28,w111,w176,w210],[w9,w98,w195,w222],[w111,w174,w195,w222],[w9,w111,w183,w195],[w146,w170,w196,w210],[w148,w170,w196,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_8 : LevelN true n72_T 3 n72_d3_8 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x54ecb6eb25b2a96c]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_9 : List (List Nat) := [[w178,w195,w210],[w8,w162,w176,w210],[w8,w27,w176,w210],[w176,w191,w205,w210],[w66,w176,w191,w210],[w176,w191,w209,w210],[w35,w176,w191,w210],[w9,w164,w176,w210],[w9,w28,w176,w210],[w27,w180,w195,w210],[w164,w176,w195,w210],[w164,w176,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_9 : LevelN true n72_T 3 n72_d3_9 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x5bc8503462308442,0x5c51971465bee042,0x8b40ee242]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_10 : List (List Nat) := [[w165,w176,w195,w210],[w176,w195,w208,w210],[w30,w176,w195,w210],[w9,w176,w195,w197],[w175,w176,w195,w210],[w37,w176,w195,w210],[w9,w176,w198,w210],[w9,w166,w176,w210],[w176,w192,w195,w210],[w33,w176,w195,w210],[w9,w183,w195,w210],[w9,w163,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_10 : LevelN true n72_T 3 n72_d3_10 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x11520dcae103]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_11 : List (List Nat) := [[w123,w174,w195,w210],[w20,w24,w171,w210],[w123,w140,w189,w210],[w8,w171,w189,w210],[w13,w24,w171,w210],[w24,w125,w177,w210],[w24,w146,w170,w210],[w24,w123,w150,w210],[w24,w181,w205,w210],[w22,w122,w150,w210],[w24,w150,w170,w210],[w24,w123,w140,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_11 : LevelN true n72_T 3 n72_d3_11 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x2e94fa35cee68c]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_12 : List (List Nat) := [[w8,w24,w171,w210],[w24,w171,w205,w210],[w24,w66,w171,w210],[w24,w171,w206,w210],[w24,w35,w171,w210],[w24,w171,w210,w226],[w24,w123,w147,w210],[w24,w123,w143,w210],[w24,w123,w146,w218],[w24,w123,w177,w210],[w24,w60,w123,w210],[w24,w123,w179,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_12 : LevelN true n72_T 3 n72_d3_12 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x5deef76badd6a174]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3_13 : List (List Nat) := [[w24,w59,w123,w210],[w24,w121,w146,w218],[w24,w122,w147,w218],[w24,w122,w143,w218],[w8,w122,w167,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_13 : LevelN true n72_T 3 n72_d3_13 :=
  levelStep_fast (nl := 41) (nx := n72_x2) (hintWords 512 7 [0x5445b77]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3 : List (List Nat) := (((n72_d3_0 ++ (n72_d3_1 ++ n72_d3_2)) ++ ((n72_d3_3 ++ n72_d3_4) ++ (n72_d3_5 ++ n72_d3_6))) ++ ((n72_d3_7 ++ (n72_d3_8 ++ n72_d3_9)) ++ ((n72_d3_10 ++ n72_d3_11) ++ (n72_d3_12 ++ n72_d3_13))))
theorem n72_l3 : LevelN true n72_T 3 n72_d3 := (LevelN_append (LevelN_append (LevelN_append n72_l3_0 (LevelN_append n72_l3_1 n72_l3_2)) (LevelN_append (LevelN_append n72_l3_3 n72_l3_4) (LevelN_append n72_l3_5 n72_l3_6))) (LevelN_append (LevelN_append n72_l3_7 (LevelN_append n72_l3_8 n72_l3_9)) (LevelN_append (LevelN_append n72_l3_10 n72_l3_11) (LevelN_append n72_l3_12 n72_l3_13))))
def n72_x3 := toC16 n72_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len3 : 161 = n72_d3.length := by decide +kernel
def n72_d4_0 : List (List Nat) := [[w20,w122,w146,w210,w221],[w20,w68,w122,w146,w210],[w79,w111,w122,w146,w195],[w24,w102,w122,w146,w218],[w102,w108,w122,w146,w218],[w9,w122,w177,w195,w218],[w9,w60,w122,w195,w218],[w24,w122,w146,w210,w218],[w56,w122,w146,w189,w218],[w93,w122,w146,w189,w218],[w24,w122,w146,w189,w218],[w24,w122,w146,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x54ea5513a5429e2f,0x2ab54]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_1 : List (List Nat) := [[w111,w122,w177,w189,w218],[w60,w111,w122,w189,w218],[w111,w122,w146,w189,w223],[w69,w111,w122,w146,w189],[w32,w111,w122,w146,w218],[w8,w111,w129,w146,w195],[w108,w123,w146,w195,w210],[w108,w122,w147,w195,w210],[w111,w123,w147,w195,w210],[w111,w123,w143,w195,w210],[w111,w123,w146,w191,w210],[w111,w123,w179,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_1 : LevelN true n72_T 4 n72_d4_1 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x19eac74aad5aa950,0x5648477ac55cf479]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_2 : List (List Nat) := [[w59,w111,w123,w195,w210],[w111,w123,w146,w189,w210],[w111,w121,w147,w195,w210],[w111,w121,w143,w195,w210],[w9,w102,w129,w146,w195],[w102,w111,w129,w146,w189],[w13,w102,w111,w129,w146],[w9,w102,w122,w156,w195],[w24,w77,w102,w122,w146],[w77,w102,w108,w122,w146],[w111,w129,w188,w195,w210],[w49,w111,w129,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_2 : LevelN true n72_T 4 n72_d4_2 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x570e75dae56cef5a,0x855d]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_3 : List (List Nat) := [[w102,w122,w142,w191,w210],[w9,w102,w176,w195,w210],[w9,w102,w123,w146,w210],[w9,w102,w122,w147,w210],[w45,w102,w122,w146,w210],[w7,w102,w122,w146,w210],[w9,w102,w122,w146,w151],[w9,w113,w122,w146,w195],[w102,w122,w133,w146,w210],[w51,w102,w122,w146,w210],[w102,w122,w146,w210,w217],[w39,w102,w122,w146,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_3 : LevelN true n72_T 4 n72_d4_3 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x582be8045a02bc31,0xf47b623bd85195e,0x3d4ba42c63d]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_4 : List (List Nat) := [[w102,w111,w146,w182,w210],[w21,w102,w122,w146,w210],[w111,w131,w146,w195,w210],[w43,w102,w122,w146,w210],[w102,w122,w127,w146,w210],[w15,w102,w122,w146,w210],[w24,w102,w122,w150,w210],[w24,w102,w122,w140,w210],[w24,w122,w134,w146,w210],[w24,w52,w122,w146,w210],[w24,w102,w122,w177,w210],[w24,w60,w102,w122,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_4 : LevelN true n72_T 4 n72_d4_4 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x14c416521082c764,0x59ea752562aecc53,0x5aea968b559ad368,0x2aa53]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_5 : List (List Nat) := [[w24,w102,w122,w146,w220],[w24,w67,w102,w122,w146],[w102,w122,w135,w146,w210],[w54,w102,w122,w146,w210],[w102,w108,w122,w177,w210],[w60,w102,w108,w122,w210],[w102,w108,w122,w146,w220],[w67,w102,w108,w122,w146],[w9,w102,w122,w146,w212],[w9,w102,w122,w146,w155],[w102,w111,w146,w186,w210],[w99,w111,w123,w146,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_5 : LevelN true n72_T 4 n72_d4_5 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x5bedd6eb6db6d96b,0x3bdbee090]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_6 : List (List Nat) := [[w24,w99,w122,w146,w218],[w99,w102,w111,w129,w146],[w79,w102,w111,w122,w146],[w79,w111,w122,w146,w210],[w9,w99,w122,w146,w218],[w79,w99,w111,w122,w146],[w79,w111,w122,w146,w218],[w56,w99,w122,w146,w218],[w93,w99,w122,w146,w218],[w99,w111,w122,w177,w218],[w60,w99,w111,w122,w218],[w99,w111,w122,w146,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_6 : LevelN true n72_T 4 n72_d4_6 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x5d6e867b9dcab971,0x2ed75aaddae954]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_7 : List (List Nat) := [[w69,w99,w111,w122,w146],[w9,w77,w122,w146,w218],[w9,w104,w122,w146,w218],[w9,w102,w122,w148,w218],[w9,w102,w122,w142,w218],[w9,w102,w122,w177,w218],[w9,w60,w102,w122,w218],[w9,w102,w122,w146,w223],[w9,w69,w102,w122,w146],[w102,w108,w123,w146,w210],[w102,w108,w121,w146,w210],[w102,w108,w122,w147,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_7 : LevelN true n72_T 4 n72_d4_7 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x5e6f378bb8f6e468,0xf479]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_8 : List (List Nat) := [[w102,w108,w122,w143,w210],[w102,w111,w123,w147,w210],[w102,w111,w123,w143,w210],[w77,w111,w123,w146,w210],[w54,w102,w123,w146,w210],[w93,w102,w123,w146,w210],[w102,w111,w123,w179,w210],[w59,w102,w111,w123,w210],[w102,w111,w121,w147,w210],[w56,w102,w122,w147,w210],[w61,w102,w111,w122,w210],[w102,w111,w121,w143,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_8 : LevelN true n72_T 4 n72_d4_8 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x56af559bd1deb157,0xb52f5b]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_9 : List (List Nat) := [[w8,w102,w111,w129,w146],[w102,w104,w129,w146,w210],[w86,w102,w104,w146,w210],[w102,w104,w122,w156,w210],[w92,w102,w104,w122,w210],[w102,w111,w129,w156,w210],[w92,w102,w111,w129,w210],[w9,w77,w102,w129,w146],[w53,w102,w129,w146,w210],[w93,w102,w129,w146,w210],[w9,w102,w129,w146,w210],[w9,w102,w129,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_9 : LevelN true n72_T 4 n72_d4_9 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x5eefb7cbda410d5d,0x60f0581c05fefd7c]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_10 : List (List Nat) := [[w102,w111,w129,w188,w210],[w49,w102,w111,w129,w210],[w86,w102,w111,w156,w210],[w9,w77,w102,w122,w156],[w56,w102,w122,w156,w210],[w9,w102,w122,w156,w210],[w9,w102,w122,w156],[w65,w102,w111,w122,w210],[w86,w92,w102,w111,w210],[w9,w77,w92,w102,w122],[w77,w80,w102,w122,w146],[w9,w77,w102,w122,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_10 : LevelN true n72_T 4 n72_d4_10 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x25f097bc260f057e,0x2430b8548a6d569b,0xabc05f4e77c]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_11 : List (List Nat) := [[w9,w77,w102,w122,w142],[w9,w102,w122,w129,w146],[w9,w48,w102,w122,w146],[w9,w77,w86,w102,w146],[w9,w77,w102,w122,w177],[w9,w60,w77,w102,w122],[w102,w104,w122,w148,w210],[w102,w104,w122,w142,w210],[w102,w122,w124,w148,w210],[w4,w102,w122,w148,w210],[w9,w102,w122,w180,w210],[w9,w62,w102,w122,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_11 : LevelN true n72_T 4 n72_d4_11 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x2192388c3e193781,0x6292387c4e110c91,0x63b1d8d5d6331788,0xc62eb1ebb]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_12 : List (List Nat) := [[w9,w102,w122,w148,w220],[w9,w67,w102,w122,w148],[w6,w102,w122,w142,w210],[w102,w122,w124,w142,w210],[w4,w102,w122,w142,w210],[w102,w120,w122,w142,w210],[w9,w102,w122,w176,w210],[w9,w102,w176,w210],[w9,w102,w122,w142,w220],[w9,w67,w102,w122,w142],[w9,w78,w102,w122,w146],[w9,w70,w102,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_12 : LevelN true n72_T 4 n72_d4_12 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x2eb2591c6e40fd8f,0x6472b941eae97793,0x2032f965de532792,0x6672798c8acec18b,0x657379ac35dc8241,0x914865f2c3d]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_13 : List (List Nat) := [[w9,w102,w113,w122,w146],[w9,w102,w122,w128,w146],[w102,w122,w136,w146,w210],[w55,w102,w122,w146,w210],[w102,w111,w131,w146,w210],[w102,w122,w132,w146,w210],[w50,w102,w122,w146,w210],[w6,w20,w122,w148,w210],[w20,w122,w124,w148,w210],[w4,w20,w122,w148,w210],[w20,w120,w122,w148,w210],[w9,w20,w122,w180,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_13 : LevelN true n72_T 4 n72_d4_13 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x1e33a97ce5952e91,0x3218fa163e833f9e,0x68b439f]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_14 : List (List Nat) := [[w9,w20,w62,w122,w210],[w20,w62,w122,w210],[w20,w119,w122,w148,w210],[w20,w122,w148,w210,w220],[w10,w20,w122,w148,w210],[w20,w67,w122,w148,w210],[w20,w122,w124,w142,w210],[w4,w20,w122,w142,w210],[w9,w20,w122,w176,w210],[w9,w20,w176,w210],[w20,w122,w132,w146,w210],[w20,w50,w122,w146,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_14 : LevelN true n72_T 4 n72_d4_14 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0xb74da5d268f40c8,0x298f1a717b218ec7,0x6a7559e63ea597a8,0x10755add66ad8faa,0x1a8d363ebf5c41]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_15 : List (List Nat) := [[w9,w107,w176,w195,w210],[w108,w122,w148,w195,w210],[w111,w123,w148,w195,w210],[w111,w123,w142,w195,w210],[w8,w111,w176,w195,w210],[w111,w176,w191,w195,w210],[w111,w176,w180,w195,w210],[w111,w176,w195,w196,w210],[w0,w111,w176,w195,w210],[w9,w98,w176,w195,w210],[w9,w34,w176,w195,w210],[w9,w20,w176,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_15 : LevelN true n72_T 4 n72_d4_15 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x6cb65b1b16c14cd8,0x106bc414feb100d8,0x6d35b9820c1207b3,0x412c0a120a2ebfb5,0x23207056c6d9b0d8,0x466b1009f]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_16 : List (List Nat) := [[w9,w111,w176,w195,w222],[w9,w36,w111,w176,w195],[w9,w111,w176,w195,w226],[w9,w31,w111,w176,w195],[w9,w111,w146,w182,w195],[w9,w146,w170,w195,w210],[w9,w148,w170,w195,w210],[w122,w148,w192,w195,w210],[w123,w142,w195,w210],[w8,w122,w176,w195,w210],[w8,w176,w195,w210],[w9,w176,w191,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_16 : LevelN true n72_T 4 n72_d4_16 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x6cf3641cd6d883b7,0x10ac70cb0ee08241,0x10b7642216e885b9,0x230848c210c46242,0x232128c462337642,0x1188c466f7786f]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_17 : List (List Nat) := [[w122,w176,w191,w195,w210],[w176,w191,w195,w210],[w66,w122,w142,w191,w210],[w9,w176,w180,w195,w210],[w176,w180,w195,w210],[w9,w176,w195,w196,w210],[w9,w162,w176,w195,w210],[w9,w176,w195,w209,w210],[w9,w27,w176,w195,w210],[w9,w35,w176,w195,w210],[w9,w173,w176,w195,w210],[w9,w36,w176,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_17 : LevelN true n72_T 4 n72_d4_17 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x7020642dfef88442,0x231184120a0119c1,0x109aed8e1f09afbf,0x40f8dc581c5a07c4,0x3638f09461048303,0x36393c84670085bc,0x706068ce52337bc4,0x1cee6f3119cb]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_18 : List (List Nat) := [[w9,w176,w189,w195,w210],[w9,w31,w176,w195,w210],[w122,w142,w192,w195,w210],[w9,w123,w179,w195,w210],[w9,w59,w123,w195,w210],[w122,w124,w147,w195,w210],[w9,w61,w122,w195,w210],[w13,w21,w122,w146,w210],[w21,w66,w122,w146,w210],[w95,w131,w146,w195,w210],[w24,w108,w122,w146,w210],[w24,w111,w171,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_18 : LevelN true n72_T 4 n72_d4_18 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x73fa5d14674119cf,0x59c90422174d183d,0x1d4]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_19 : List (List Nat) := [[w24,w111,w123,w146,w210],[w13,w24,w122,w150,w210],[w8,w122,w140,w189,w210],[w24,w171,w189,w195,w210],[w13,w24,w122,w140,w210],[w24,w123,w146,w189,w210],[w24,w122,w125,w146,w210],[w5,w24,w122,w146,w210],[w13,w24,w122,w177,w210],[w13,w24,w60,w122,w210],[w24,w122,w138,w146,w210],[w122,w127,w150,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_19 : LevelN true n72_T 4 n72_d4_19 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x513ad51561e3aaab,0x767b1d8eaf5fafd6,0x15642]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_20 : List (List Nat) := [[w15,w122,w150,w195,w210],[w8,w24,w122,w150,w210],[w24,w122,w181,w195,w210],[w24,w63,w122,w195,w210],[w24,w66,w122,w150,w210],[w24,w122,w138,w150,w210],[w8,w24,w122,w140,w210],[w24,w122,w171,w195,w210],[w24,w171,w195,w210],[w24,w66,w122,w140,w210],[w8,w24,w123,w146,w210],[w24,w122,w123,w146,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_20 : LevelN true n72_T 4 n72_d4_20 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0xb485523f7695642,0x77bbaabee0b485db,0x787c0422177ea678,0xa613d44077c8442,0x1e7c3d7f278fc423,0x1e9f479fcde5]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4_21 : List (List Nat) := [[w24,w123,w146,w210],[w3,w24,w122,w146,w210],[w8,w24,w121,w146,w210],[w8,w24,w122,w147,w210],[w8,w24,w122,w143,w210],[w8,w24,w122,w146,w218],[w8,w24,w122,w177,w210],[w8,w24,w60,w122,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_21 : LevelN true n72_T 4 n72_d4_21 :=
  levelStep_fast (nl := 161) (nx := n72_x3) (hintWords 512 7 [0x1ded277f5fabbdda,0x79fdde6f6f94f5ec,0x7a7df54f47bbdbec,0x155]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4 : List (List Nat) := ((((n72_d4_0 ++ n72_d4_1) ++ (n72_d4_2 ++ (n72_d4_3 ++ n72_d4_4))) ++ ((n72_d4_5 ++ (n72_d4_6 ++ n72_d4_7)) ++ (n72_d4_8 ++ (n72_d4_9 ++ n72_d4_10)))) ++ (((n72_d4_11 ++ n72_d4_12) ++ (n72_d4_13 ++ (n72_d4_14 ++ n72_d4_15))) ++ ((n72_d4_16 ++ (n72_d4_17 ++ n72_d4_18)) ++ (n72_d4_19 ++ (n72_d4_20 ++ n72_d4_21)))))
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n72_l4_0 n72_l4_1) (LevelN_append n72_l4_2 (LevelN_append n72_l4_3 n72_l4_4))) (LevelN_append (LevelN_append n72_l4_5 (LevelN_append n72_l4_6 n72_l4_7)) (LevelN_append n72_l4_8 (LevelN_append n72_l4_9 n72_l4_10)))) (LevelN_append (LevelN_append (LevelN_append n72_l4_11 n72_l4_12) (LevelN_append n72_l4_13 (LevelN_append n72_l4_14 n72_l4_15))) (LevelN_append (LevelN_append n72_l4_16 (LevelN_append n72_l4_17 n72_l4_18)) (LevelN_append n72_l4_19 (LevelN_append n72_l4_20 n72_l4_21)))))
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 260 = n72_d4.length := by decide +kernel
def n72_d5_0 : List (List Nat) := [[w9,w122,w146,w153,w195,w210],[w111,w122,w146,w195,w210,w225],[w11,w111,w122,w146,w195,w210],[w20,w122,w146,w210,w213],[w9,w122,w146,w195,w213],[w111,w122,w146,w190,w195,w210],[w111,w146,w184,w195,w210],[w40,w111,w122,w146,w195,w210],[w111,w122,w146,w195,w199,w210],[w24,w41,w122,w146,w195,w210],[w42,w111,w122,w146,w195,w210],[w41,w108,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_0 : LevelN true n72_T 5 n72_d5_0 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0xac582c158644623,0x685c2ea853c5c2d,0x106833190b4601a,0x1048241158e86a32,0x9c8241209048242,0x64742b2210c8843,0x248643249]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_1 : List (List Nat) := [[w99,w111,w122,w146,w195,w218],[w8,w111,w122,w146,w195,w218],[w9,w102,w122,w146,w195,w218],[w102,w111,w122,w146,w189,w218],[w13,w102,w111,w122,w146,w218],[w9,w122,w146,w195,w218],[w111,w122,w146,w189,w210,w218],[w111,w122,w146,w189,w218],[w102,w111,w123,w146,w195,w210],[w102,w111,w122,w147,w195,w210],[w8,w77,w111,w122,w146,w195],[w8,w108,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_1 : LevelN true n72_T 5 n72_d5_1 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x1a400683397ea25e,0x54cd052a91a0cc6a,0xd0625e188c4cc01,0x1ceac6938556a804,0x1a0e758ab9cca431,0x56ccc73ad564d068,0x1dcef5f2957abb5c,0x58ac200b0544f078,0xba5f]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_2 : List (List Nat) := [[w8,w111,w123,w146,w195,w210],[w111,w123,w146,w195,w210],[w8,w111,w122,w147,w195,w210],[w8,w111,w122,w143,w195,w210],[w8,w111,w122,w146,w191,w210],[w8,w111,w122,w146,w189,w210],[w102,w111,w129,w146,w195,w210],[w102,w111,w122,w156,w195,w210],[w9,w77,w102,w122,w146,w195],[w77,w102,w111,w122,w146,w189],[w13,w77,w102,w111,w122,w146],[w111,w129,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_2 : LevelN true n72_T 5 n72_d5_2 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x170ef65b258c0161,0x1dcf2792e1e48442,0x1ded167b31f0f277,0x5aac8783eda6c762,0x5a0a47300594fc7a,0x5ad036013948e675,0x5bad670b720adb6c,0x5b6e16f00db0e66a,0x2190c86431908486,0x8140dcae227]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_3 : List (List Nat) := [[w9,w102,w122,w148,w195,w210],[w9,w102,w122,w142,w195,w210],[w8,w9,w102,w122,w146,w210],[w9,w102,w122,w146,w191,w210],[w9,w44,w102,w122,w146,w210],[w9,w102,w122,w146,w195,w224],[w9,w46,w102,w122,w146,w195],[w9,w102,w122,w146,w189,w210],[w9,w13,w102,w122,w146,w210],[w96,w102,w122,w146,w210],[w102,w111,w122,w146,w210,w214],[w102,w111,w122,w146,w151,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_3 : LevelN true n72_T 5 n72_d5_3 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x200f0313c0f4f078,0x5d063733f1f9008b,0x1c11d7646dd4e07e,0x5dcd431025cd0052,0x8c3491bc868a778,0x248a57a29949228e,0x24c3a70350c4346a,0x16d317cbda58021a,0x15d3257bc5f4ac5b,0x6937780d264ae99,0x9000dfef37e]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_4 : List (List Nat) := [[w101,w111,w122,w146,w195,w210],[w78,w111,w122,w146,w195,w210],[w102,w110,w122,w146,w195,w210],[w102,w111,w122,w146,w193,w210],[w111,w113,w122,w146,w195,w210],[w91,w111,w122,w146,w195,w210],[w95,w102,w122,w146,w195,w210],[w102,w111,w122,w139,w146,w210],[w24,w102,w122,w146,w189,w210],[w24,w102,w122,w146,w210],[w13,w102,w108,w122,w146,w210],[w102,w108,w122,w146,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_4 : LevelN true n72_T 5 n72_d5_4 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x600341d50869209f,0x1e801810d5e946a2,0x68461b0ea2d4aa4,0x564a4650d2494982,0x613069632804a452,0x228d65329e1b0a53,0x5bca55aab54b1187,0x54d2c01c662f1589,0x1c0ba5329e3b1b70,0xc9647218f]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_5 : List (List Nat) := [[w9,w102,w122,w146,w159,w210],[w102,w111,w122,w146,w158,w210],[w12,w102,w111,w122,w146,w210],[w102,w111,w122,w146,w210,w212],[w102,w111,w122,w146,w155,w210],[w9,w38,w102,w122,w146,w210],[w8,w99,w111,w122,w146,w210],[w24,w99,w102,w122,w146,w210],[w77,w99,w102,w111,w122,w146],[w99,w102,w111,w122,w146,w218],[w99,w111,w122,w146,w210,w218],[w99,w111,w122,w146,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_5 : LevelN true n72_T 5 n72_d5_5 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x69229148acd0053,0xad00b43d0690052,0x652fc6b4dde0d793,0x64ca778bf2400395,0x4a473cb0052394,0x660e601cbdbca4b3,0x1cf35562fe66a56f,0x1cf3b9cad1a32f9b,0x687405f399cf3f9e,0x347a2]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_6 : List (List Nat) := [[w9,w99,w102,w122,w146,w210],[w8,w102,w111,w122,w146,w218],[w77,w111,w122,w146,w210,w218],[w9,w102,w122,w146,w210,w218],[w9,w102,w122,w146,w218],[w8,w102,w108,w122,w146,w210],[w8,w102,w111,w123,w146,w210],[w102,w111,w123,w146,w210],[w8,w102,w111,w122,w147,w210],[w102,w111,w122,w147,w210],[w8,w102,w111,w122,w143,w210],[w8,w77,w102,w111,w122,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_6 : LevelN true n72_T 5 n72_d5_6 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x6a668cd9a9666a,0x1bccda4009a0cc69,0x69b37a5d266ce01a,0x6a751a43522835a7,0x6b7580148a4757aa,0x759962ed4f5fae,0x658ee793b9df63b0,0x5d4f279da6ccb9b2,0x1e0fbb7d86bb6db5,0x1e8afb83d1e0f478,0x6eb63afdc95eec7a,0x1bbb8664fc7a]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_7 : List (List Nat) := [[w8,w77,w111,w122,w146,w210],[w77,w102,w104,w122,w146,w210],[w77,w102,w111,w129,w146,w210],[w102,w111,w129,w146,w210],[w77,w102,w111,w122,w156,w210],[w102,w111,w122,w156,w210],[w77,w92,w102,w111,w122,w210],[w9,w77,w102,w122,w146,w210],[w9,w77,w102,w122,w146],[w9,w102,w104,w122,w146,w210],[w9,w102,w122,w146,w148,w210],[w9,w102,w122,w148,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_7 : LevelN true n72_T 5 n72_d5_7 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x6f7781a3314b659a,0x70003bc431ab7fbe,0x6ef308640f0b31c1,0x2190c86437138686,0x7037c90e471f8dc5,0x72d2090417296dc9,0x7379890482412057,0x73f83bf5b2439c57,0x23b988de2adccbd0,0x1c349d3e9744cba4,0x24795d6eaf1ba9c2,0x74a5d8ebf4123cd,0xf5726a0d697b5d9,0x76cf1d9530694c91,0x6994ca61eae47bdc,0x2994de0eff7bbbd2]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_8 : List (List Nat) := [[w1,w9,w102,w122,w146,w210],[w9,w102,w122,w142,w210],[w9,w102,w122,w146,w210,w224],[w9,w102,w122,w146,w224],[w9,w46,w102,w122,w146,w210],[w9,w46,w102,w122,w146],[w101,w102,w111,w122,w146,w210],[w78,w102,w111,w122,w146,w210],[w102,w110,w122,w146,w210],[w102,w111,w113,w122,w146,w210],[w91,w102,w111,w122,w146,w210],[w95,w102,w122,w146,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_8 : LevelN true n72_T 5 n72_d5_8 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 512 7 [0x1fbb480470a94c2a,0x2e54de4f1f8bc2b3,0x7991de5e9e9c7a3d,0x14d1c3df479d1c8e,0x2e5705348a38342a,0x23834300d068a653,0x7a9228e48fa52291,0x2f07a91298f522a6,0x247d65329ae54c53,0x2451c911824523ec,0x7a56e900d077008e,0xc0ac98f77b43a1d,0x7ac3a1a51afcae2a,0x7548a53d007df82,0x1594ca64c7c7e01d,0x15d1c574715d146b,0x8e]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_9 : List (List Nat) := [[w9,w20,w122,w146,w148,w210],[w9,w20,w122,w148,w210],[w20,w122,w148,w210],[w1,w9,w20,w122,w146,w210],[w9,w20,w122,w142,w210],[w9,w20,w122,w146,w210,w224],[w9,w20,w46,w122,w146,w210],[w20,w95,w122,w146,w210],[w9,w107,w122,w148,w195,w210],[w9,w107,w122,w142,w195,w210],[w9,w76,w122,w146,w195,w210],[w9,w107,w122,w146,w195,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_9 : LevelN true n72_T 5 n72_d5_9 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x1e0781e0c60b4c6,0xf5f57d1f37c878,0x1e0781e0a6298c6,0x1e0781e1f77d878,0x1e0781e0781e078,0xb4781e0781e078,0x7e5f80b42d0b42d,0x298a6319fc7edfa,0x1f87e0b42a298a6,0xf4a6318a67f9fd,0x7fc7e1f8cc1f83d,0x682d330cc800cc,0x294a52983d33030,0x298a680a01330a5,0xb4c5334a60c0a6,0x360a635cc60b4c6,0x2306a03]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_10 : List (List Nat) := [[w111,w114,w122,w146,w195,w210],[w107,w111,w122,w146,w195,w214],[w122,w146,w193,w195,w210,w219],[w122,w139,w146,w195,w210,w219],[w8,w111,w122,w148,w195,w210],[w111,w122,w148,w191,w195,w210],[w9,w95,w122,w148,w195,w210],[w111,w122,w148,w189,w195,w210],[w13,w111,w122,w148,w195,w210],[w9,w110,w122,w146,w195,w210],[w8,w111,w122,w142,w195,w210],[w111,w122,w142,w191,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_10 : LevelN true n72_T 5 n72_d5_10 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x1f8d7816043cc1a,0x1e0a61e07829878,0x1e078298a629823,0x8183000078810a6,0x27e071f8801e0d8,0x7e0f6085cc3d]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_11 : List (List Nat) := [[w9,w111,w176,w195,w210],[w9,w108,w122,w146,w195,w210],[w9,w111,w123,w146,w195,w210],[w9,w111,w122,w147,w195,w210],[w13,w111,w122,w146,w191,w210],[w45,w111,w122,w146,w195,w210],[w7,w111,w122,w146,w195,w210],[w9,w96,w122,w146,w195,w210],[w9,w111,w122,w146,w195,w214],[w9,w111,w122,w146,w151,w195],[w9,w122,w138,w146,w195,w210],[w9,w122,w148,w191,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_11 : LevelN true n72_T 5 n72_d5_11 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x360d8824d810603,0x104418220b82a07,0x5d0411060d1060c,0x1060083841105e6,0x104411044110603,0x8100084a118420f,0x1de06814dc174ce,0x35c771e4775d565,0x1cc001e8785d8d8,0x42d7726cd822c52,0x3385b06c9f5e0d8,0x689b06c1a0c831,0x1e08008c9084d79,0x1e0784247801214]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_12 : List (List Nat) := [[w9,w122,w138,w148,w195,w210],[w9,w122,w148,w189,w195,w210],[w9,w122,w146,w194,w195,w210],[w8,w122,w142,w195,w210],[w9,w122,w142,w191,w195,w210],[w122,w142,w191,w195,w210],[w9,w176,w195,w210],[w9,w122,w142,w189,w195,w210],[w9,w123,w146,w195,w210],[w9,w122,w147,w195,w210],[w9,w45,w122,w146,w195,w210],[w9,w122,w146,w189,w195,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_12 : LevelN true n72_T 5 n72_d5_12 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x35e151e0801e023,0x85c420c4231e216,0xc478200780c431,0x864808606f0c509,0x868311f83120080,0x109094261c4261b,0x425094261d1f842,0x1f83d0f4800c509,0x360d887e1e36031,0x8688c88219230d8,0x88a21104411061c,0x8988c2322589223,0xc6298a08c23227,0xc4310c4771f227,0xc4771dc7785c42,0x1dc318ae2a1e479,0x200d835c780c62c,0x8b4321e87a1e078,0x2336032]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_13 : List (List Nat) := [[w9,w122,w146,w193,w195,w210],[w9,w47,w122,w146,w195,w210],[w9,w122,w139,w146,w195,w210],[w9,w13,w46,w122,w146,w195],[w9,w122,w146,w192,w195,w210],[w111,w122,w146,w195,w210,w217],[w109,w111,w122,w146,w195,w210],[w39,w111,w122,w146,w195,w210],[w39,w122,w146,w195,w210],[w111,w146,w182,w195,w210],[w75,w111,w122,w146,w195,w210],[w24,w122,w146,w195,w210,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_13 : LevelN true n72_T 5 n72_d5_13 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x470d80f43208c6a,0x4701a198318a616,0x36125488030c57d,0x108424b57e26c9b,0x22c320100322c32,0x108424bc4322c32,0x9e1309c274c17f,0x4b12c4bc434bc43,0xe34c130]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_14 : List (List Nat) := [[w13,w111,w122,w146,w193,w210],[w122,w146,w193,w195,w204,w210],[w21,w111,w122,w146,w195,w210],[w21,w122,w146,w193,w195,w210],[w21,w122,w146,w195,w210],[w81,w111,w122,w146,w195,w210],[w91,w95,w122,w146,w195,w210],[w81,w95,w122,w146,w195,w210],[w13,w95,w122,w146,w195,w210],[w43,w111,w122,w146,w195,w210],[w122,w146,w195,w203,w207,w210],[w111,w122,w150,w189,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_14 : LevelN true n72_T 5 n72_d5_14 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x93c2ac9f8b800,0x108420b41a3cd80,0x8c293cc2d27c2d,0x27c9f8bcf327c2d,0x8c0ab4289f8b8f3,0x4f0ab2902306d3f,0x1e0782ad8229002]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_15 : List (List Nat) := [[w13,w24,w111,w122,w146,w210],[w24,w111,w122,w150,w195,w210],[w24,w111,w122,w140,w195,w210],[w8,w24,w111,w122,w146,w210],[w24,w122,w150,w189,w195,w210],[w24,w122,w140,w189,w195,w210],[w8,w24,w122,w146,w189,w210],[w24,w122,w146,w195,w207,w210],[w13,w24,w122,w146,w210],[w24,w122,w146,w150,w195,w210],[w24,w122,w150,w195,w210],[w14,w24,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_15 : LevelN true n72_T 5 n72_d5_15 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x614ab2b23114802,0x8c87e618ac2ac78,0x1e0ab1ce338c402,0x8e2378da352b234,0x8e46514a3556465,0x8ee378d05214a3a,0x8f8658f47827e3c,0x1e0ab9009f27e3f,0x90a411e0ab1e078,0x8d0781e24490c78,0x3cc78]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5_16 : List (List Nat) := [[w24,w122,w140,w195,w210],[w8,w24,w122,w146,w210],[w108,w111,w122,w146,w189,w210],[w13,w111,w123,w146,w195,w210],[w13,w111,w122,w147,w195,w210],[w99,w108,w111,w122,w146,w210],[w13,w94,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_16 : LevelN true n72_T 5 n72_d5_16 :=
  levelStep_fast (nl := 260) (nx := n72_x4) (hintWords 1024 6 [0x2024527c7810842,0x27e4608cac4247e,0x27e481f89f27e47,0x92465176371f89f,0x93e4e9364c92e4a,0x946459015a55a50,0x5a1611e63100a52,0x8c4021e1621e877]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5 : List (List Nat) := ((((n72_d5_0 ++ n72_d5_1) ++ (n72_d5_2 ++ n72_d5_3)) ++ ((n72_d5_4 ++ n72_d5_5) ++ (n72_d5_6 ++ n72_d5_7))) ++ (((n72_d5_8 ++ n72_d5_9) ++ (n72_d5_10 ++ n72_d5_11)) ++ ((n72_d5_12 ++ n72_d5_13) ++ (n72_d5_14 ++ (n72_d5_15 ++ n72_d5_16)))))
theorem n72_l5 : LevelN true n72_T 5 n72_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n72_l5_0 n72_l5_1) (LevelN_append n72_l5_2 n72_l5_3)) (LevelN_append (LevelN_append n72_l5_4 n72_l5_5) (LevelN_append n72_l5_6 n72_l5_7))) (LevelN_append (LevelN_append (LevelN_append n72_l5_8 n72_l5_9) (LevelN_append n72_l5_10 n72_l5_11)) (LevelN_append (LevelN_append n72_l5_12 n72_l5_13) (LevelN_append n72_l5_14 (LevelN_append n72_l5_15 n72_l5_16)))))
def n72_x5 := toC16 n72_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len5 : 199 = n72_d5.length := by decide +kernel
def n72_d6_0 : List (List Nat) := [[w111,w122,w146,w153,w195,w210],[w111,w122,w146,w195,w210,w213],[w111,w122,w146,w154,w195,w210],[w20,w41,w122,w146,w210],[w9,w41,w122,w146,w195,w210],[w41,w111,w122,w146,w189,w195,w210],[w13,w41,w111,w122,w146,w195,w210],[w102,w111,w122,w146,w159,w195,w210],[w38,w102,w111,w122,w146,w195,w210],[w99,w102,w111,w122,w146,w195,w210],[w99,w111,w122,w146,w195,w210],[w102,w111,w122,w146,w195,w210,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_0 : LevelN true n72_T 6 n72_d6_0 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x8440201007c3c1e,0x8014220f8884009,0x783d4f100704020,0x3c480d0f0003c00,0x98361f0d87c3e25,0xa4502813d46a027,0xaaa42b150a8542a,0xa80636a98c4542a,0x5028060a46e03,0xe02229148a00028,0xec3b510ed507213,0xc7c3d1e8f0781b,0xf4183f200fc063d,0xf078271e8f47a3d,0x7800aa89c7800,0x10026451e914223c,0x744e402006c8046,0x12090482386eac1d,0x1249249248703848,0x709048240709048,0x128944a25070381c,0xb45a4b0d068944a,0x128944a168b45b52,0x128944a25128944a,0x64464c241209048,0x649c4e190649a3f,0x13c341c0e0644632,0xc8a21a02140a004,0x54c62321953ca452,0x140a0502809c644c,0x684e1bab86c4632,0x546b21b0c86c3958,0x6ca6540e568341b,0x15ca6542b14ca655,0x80b4210d164b01a,0x148b81c2d94c361c,0x1844e603009eb65d,0x6c3200311880061,0x188c8273189c321b,0x188c42732994c462,0x9cc06031188c462,0x574cc64ae56ccc60,0x68d81aafd783a6b,0x6d]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_1 : List (List Nat) := [[w111,w122,w146,w195,w210,w218],[w8,w102,w111,w122,w146,w195,w210],[w8,w111,w122,w146,w195,w210],[w77,w102,w111,w122,w146,w195,w210],[w77,w111,w122,w146,w195,w210],[w9,w102,w122,w146,w195,w210],[w44,w102,w111,w122,w146,w210],[w102,w111,w122,w146,w195,w210,w224],[w46,w102,w111,w122,w146,w195,w210],[w102,w111,w122,w146,w189,w210],[w13,w102,w111,w122,w146,w210],[w102,w111,w122,w146,w159,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_1 : LevelN true n72_T 6 n72_d6_1 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x1c0e06e381bcdc6e,0x5806270381c0cc66,0x30cc72019c00671,0x64dc0037000dc6e,0x19ac5613306c321b,0x60ec163a9c0ea66,0x6c66031570b866,0x14acb5c29194a764,0x5a0b967001eecc52,0x6ed21900000b85c,0x1fed6190cda8361b,0x170ba802e170dd5c,0x170f85d29148ba5d,0x148a452b6170b85c,0x14edc01b6874d66e,0x20eca270d1b4d81a,0xc066a425c6e16f,0x1904e0042a15060c,0x9c320000190c972,0x21c32191386c361b,0x9d1088350602c83,0x1a8d46a32190c862,0x20cc864321904e6a,0x2143a523e09d0683,0x5cca68a4509c3a89,0x1483a52ba94ca774,0x234086b0d5d83a1d,0x6846321908c088d,0x5bcf96018d744e8f,0x2351a8d46a351a27,0x5e2ee8e292391a8d,0x148a57b2914af579,0x6434940d16c4c52,0x15c341a0d16c4c95,0x74029a4d006f85b,0x2743b7e2bdf4ae58,0x14d3c9e0c94cae19,0x27aee5b2d96cb65b,0x6efe1b0c94cae9e,0x6b03785014f001b,0x6c3a570ee08ae53,0x74af850d6103783,0x5e54ea60c86f0c1d,0x194346254aa5501d,0x58ac35e0d5b0b875,0x188ca92552aae16c,0x6b118732868ca1a,0x55401552aaf465,0x15ca65729aa954aa,0x69101a2e970da1d,0x624341a2e970c427,0x14c02ad56807145d,0x2b83a6c0e94cae57,0x24d5eaf13dc6be27,0x2bd5eaf57decba5d,0x14cae53299516054,0x14ca6b058ac4a655,0x2c1645329ac160b0,0x2c5638b581596056,0x14cae26588056201,0x57c695f1857]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_2 : List (List Nat) := [[w38,w102,w111,w122,w146,w210],[w99,w102,w111,w122,w146,w210],[w102,w111,w122,w146,w210,w218],[w8,w102,w111,w122,w146,w210],[w77,w102,w111,w122,w146,w210],[w9,w102,w122,w146,w210],[w102,w111,w122,w146,w210,w224],[w46,w102,w111,w122,w146,w210],[w9,w20,w122,w146,w210],[w20,w111,w122,w146,w210,w224],[w20,w46,w111,w122,w146,w210],[w9,w107,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_2 : LevelN true n72_T 6 n72_d6_2 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x98037c2d95d2a53,0x15f1c575895c0226,0x14cae530e16c398f,0x16cb65b298984c53,0x14cae2613640b65b,0x188038832e48b991,0x64ca6572b94c0262,0x657286231194c064,0x19566623164f2396,0x198c4623118b2e65,0x6673196cae50cc70,0x1c0e06f371bb3264,0x1c0d670cde68e070,0x1b8dcb50e998e06b,0x14cae5337004dc01,0x1773862c8e60b857,0x170b99e2e674038a,0x15f4057cf94c0201,0x174a46ecc14ca7a1,0x170b9a3d16632252,0x170b85cba974ba80,0x1acd66a351bb325c,0x1934a010e9ab48b5,0x69ca60100990c9a6,0x64ca653d495f5057,0x6672664321a90662,0x1a8d4b73219347a2,0x5d4c864d5ea8d46a,0x22915970e9483bac,0x6b4a6b945229148a,0x68a653d82e75fae,0x2391a8d46a34d61a,0x5d7379acba3b218b,0x2351a8d46a3757aa,0x2351a8d46a351a8d,0x28369b3476cb628e,0x6d8ae57da95ca6bd,0xc06053298c17cbe,0x15c61b2d88c06030,0x2f834300d0c035b7,0x14ca6be00af802be,0x15ca6c12bb00ae53,0x6834a6536e4afb8,0x3018001dd298ae1a,0x30d4ec229af8ae01,0x2994c5362310a657,0x6d366a6532994ca6,0x148a6532b94d88c4,0x3158a5229148a452,0x6f376c662b158ac5,0x6b7ec616efb7a2d,0x3319cce673399a1a,0x148a45266148a452,0x3399cce29148a452,0x3399cce673399cce,0x2819ea0e0b3380cc,0x341a0a00ea803a48,0xc06030240c06030,0xb4601a1806861c0,0x9a00268340342d,0xb5a22d2412090d0,0x29d4e1d5387490d2,0x6834a6531214ec4,0x345a202e12985a1a,0x345a2d5243405a02,0x2994ca6242994ca6,0x1205a4868b4782a6,0x70dacd60002c0848,0x11b4da0236435c4,0x148a427118c86423,0x369b4da6d36c35c5,0x6e3704fc6]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_3 : List (List Nat) := [[w107,w111,w122,w146,w160,w195,w210],[w76,w107,w111,w122,w146,w195,w210],[w76,w111,w122,w146,w195,w210],[w44,w107,w111,w122,w146,w195,w210],[w107,w111,w122,w146,w195,w210,w224],[w107,w111,w122,w146,w195,w224],[w46,w107,w111,w122,w146,w195],[w13,w107,w111,w122,w146,w195,w210],[w44,w122,w146,w195,w210,w219],[w122,w146,w195,w210,w219,w224],[w46,w122,w146,w195,w210,w219],[w122,w146,w189,w195,w210,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_3 : LevelN true n72_T 6 n72_d6_3 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x69c0df6f06dba32,0x180c027e2869c4e1,0x18cc6003d828125c,0x1884e190d86c3200,0x38dc65d0b858c087,0x18f8a5d2e974c663,0x180c0601398cc663,0x3904fc81386f8e1b,0xa8361972b7c321b,0x375cbc66fb778c30,0x381c04015065be19,0x380341a180c06030,0x37dccdf6eb81c0e0,0x6434e70d298c060,0x37dcce66f86834a6,0x37c32e813980c0e0,0x2994ca674ba432dd,0x9dd4e2383a5d2a6,0x19806eb7580cc01d,0x9ddc31773b452ec,0x3bddeef2d868345b,0xa5dc291499852ef,0x3c0b6e42d96cb65b,0x3c006f001bc5e2f0,0xc1dc29148a5dc29,0x19b9230183b9e430,0xc052f418394ccee,0xde4f201bd46038,0xa79466333b9e0ee,0x3ddeef711a9846f6,0x2994c2914bb852f7,0xdf0f8533a14ca6,0x3e1f0f87c3e406f9,0x9ddc29770a5f0f8,0x198a465293ecccfa,0x3f0ca653309ccc66,0x65]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_4 : List (List Nat) := [[w13,w122,w146,w195,w210,w219],[w9,w111,w122,w146,w148,w195,w210],[w9,w111,w122,w148,w195,w210],[w111,w122,w148,w195,w210],[w1,w9,w111,w122,w146,w195,w210],[w9,w111,w122,w142,w195,w210],[w8,w9,w111,w122,w146,w195,w210],[w9,w111,w122,w146,w191,w195,w210],[w111,w122,w146,w191,w195,w210],[w9,w44,w111,w122,w146,w195,w210],[w9,w111,w122,w146,w195,w210,w224],[w9,w111,w122,w146,w195,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_4 : LevelN true n72_T 6 n72_d6_4 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x3b9dc2901be9f403,0x3f8bafd333e44e29,0x402010080400baff,0x174ba66331984f00,0x8db0230d88cbaea,0x404645111a9864a6,0x40834a61929b77ad,0x361aed76bb5d4dc3,0x29b98783c72db023,0x29b9ad76bb5daea6,0x2994daeb9a994c32,0x2994ca6e1a9b7878,0x299aed76bb5d4ca6,0x35daed76b9e0f0a6,0x2994ca60da99aed7,0x2994ca6532994ca6,0x35d4ca65329b7a78,0x35daed76bb5d4cd7,0x35daed76bb5daed7,0x8c36783c06daed7,0x1e39e78e72994ca6,0x6bc461b1535fa037,0x361b0d81ef1061be,0x1f8fdd16b88daed8,0x361b0d86c0f47bd2,0x6c2e83d1e88c7a23,0xf7883ddf9f87a3d,0x74c46d81e8f47a3d,0x1f8463d6c361b0d8,0x8fac04eaf50e47e,0x14aeb6b297479670,0x14ad706e9730a45d,0x194a5764794a0e27,0x196127f3f94a101a,0x28c252309941262,0x1fcfe6529194ca65,0x1fcfe7f001fc007f,0x5ac36190d864fe7f,0x148ed0a851942a5c,0x6ca5d729148a418,0x6864190d86fb3d8,0x5dcb65bee76fb41a,0xe06e190d8c8b652,0x71b81b11908e1a3b,0xc8461a2606ba030,0x643223190661dc6,0xc21f0f868c0341a,0x6caf030180c04623,0x43c601a0d0c86030,0xca043211c3e1f0f,0xa452]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_5 : List (List Nat) := [[w9,w46,w111,w122,w146,w195,w210],[w9,w46,w111,w122,w146,w195],[w9,w111,w122,w146,w189,w195,w210],[w9,w13,w111,w122,w146,w195,w210],[w9,w122,w146,w148,w195,w210],[w9,w122,w148,w195,w210],[w1,w9,w122,w146,w195,w210],[w9,w122,w142,w195,w210],[w8,w9,w122,w146,w195,w210],[w9,w122,w146,w191,w195,w210],[w9,w44,w122,w146,w195,w210],[w9,w122,w146,w195,w210,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_5 : LevelN true n72_T 6 n72_d6_5 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x8c341a190654c3d,0xc94c27e0ecd4ca6,0x29832e9138a47a23,0x68341a530643223,0x148a50f1940a0423,0x2994ca65308e0502,0x73a05025329b6979,0x14834270edb0d510,0x444b9083294af41a,0x1f3ae1d8973cec72,0x174a57b89f50341a,0x8c642311b5dae52,0x298f07811b604623,0x35c08d76bb5daea6,0x8cf02319131ae04,0x14bba32118c84632,0x35e041a0d4506452,0x36046d76bb5daed7,0x778f0783c1e06223,0x35daed76ba994ca6,0x35daed76bb5daed7,0xc8f078efb5daed7,0xc4f1e0190c54c23,0x10984c021344678,0x784a4521935dae32,0xc8464c2654c6232,0x130603079bcc4623,0x361b0d86c361b04c,0x1f8fde21888dae23,0x361b03d1e8f7c9e3,0x361b0d86c79446d8,0x361b0d86c361b0d8,0x8c46231188c46d8,0x148fc313f798463d,0x1f0f9e73e0c40889,0xcbd0321888c0804,0xc4627f1888c4631,0x2006231401f0f960,0x174ba3129148a5e2,0x424fe7f290c4f87c,0xc4a506f2427c7de,0x1fcfe6532948a452,0x8cfe7f3f810fe04,0x6a2e7c188c84632,0xc7d2321894a101a,0x3bcb62319391c832,0x8e3252024623004,0x4623027190c4651a,0x39446321188ca423,0x689af11808c64e5,0x121f0f87c3c344c,0x8c463211c3c090f,0xc7d432810c84623,0x471b290c8a5eb]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_6 : List (List Nat) := [[w9,w46,w122,w146,w195,w210],[w9,w122,w146,w189,w195,w210],[w9,w13,w122,w146,w195,w210],[w96,w111,w122,w146,w195,w210],[w111,w122,w146,w195,w210,w214],[w111,w122,w146,w151,w195,w210],[w110,w111,w122,w146,w195,w210],[w111,w122,w146,w189,w195,w210,w224],[w13,w111,w122,w146,w195,w210,w224],[w111,w122,w146,w193,w195,w210],[w95,w111,w122,w146,w195,w210],[w95,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_6 : LevelN true n72_T 6 n72_d6_6 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 512 7 [0x8c64e8740a453ec,0xc8090281011eea6,0x45047ed29148650f,0x8c64238140a0502,0x79bc0fc7e7b84e23,0x3e0ca5218998cdef,0x45e2e048b8122f17,0xc8463211c5e2f17,0x14a10528e89c4fea,0x69121a3e1484e52,0x1746252188c5d4ea,0xc846048ec740900,0x47626528b89c4632,0x1484fee18c763b1d,0x47a3c001306ca452,0x16e411f8f96c0a00,0x8045b048849008,0x47a3c27ecfc04f21,0x168b65b2416cb65b,0x47a3dda2d96cb77c,0x5f647232406c9048,0x6be231ed8c79124,0x2472391c8c35d9,0x49c23269348c0123,0x4a82d29924925013,0x26d372c9606e5618,0x7cc4ff20d09c3427,0x9fb82713cbafc1a,0x3e82796002592c,0x4c4232c964b0012c,0x6e65339904e632e,0x6e6a180b4d26532,0x4dc003b0dcba5d36,0x5fc10479c0140137,0x306f3905fd43a1d,0x6df02306e8c26f37,0xc26f37e80c06030,0x6d41320d867d5f6,0x7dc633a95c9e5419,0x6bf01abfcee761d,0x72541820d7eff5f9,0x4ec013b004ee77eb,0x4426c0f9e836773b,0x62553e0acac3710,0x4fe7e002386feea0,0x29876d76ba980a00,0xc7dfc0e8770808,0x8e7f3f9fcfe8004,0x2994ca611a994ca6,0x7094aa6536eb0aa6,0x4fe7ea611a984ea6,0x4fe7f3f9fcfc461b,0x2994c230d88c473f,0xd4c23ff2954bfd,0x4fe7f3f9f88c0823,0x4fe7f3f9fcfe7f3f,0x8c462311cfe7f3f,0x9e7e231186c4623,0x297fea5]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_7 : List (List Nat) := [[w111,w122,w139,w146,w195,w210],[w13,w46,w111,w122,w146,w195,w210],[w122,w146,w189,w195,w203,w210],[w24,w111,w122,w146,w189,w195,w210],[w24,w111,w122,w146,w195,w210],[w24,w122,w146,w189,w195,w210],[w24,w122,w146,w195,w210],[w111,w122,w146,w189,w195,w207,w210],[w13,w111,w122,w146,w189,w210],[w8,w13,w111,w122,w146,w195,w210],[w13,w108,w111,w122,w146,w195,w210],[w108,w111,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_7 : LevelN true n72_T 6 n72_d6_7 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 1024 6 [0x6a000698450541,0x7b5ca29d86290a4,0x505415040050400,0x3d2b5080d50541,0x50c17059344d81b,0x29c274481b44912,0xe83a7b9ff17526,0xe83a0e83a0e83a,0x805440e83a0e83a,0x194611742709d44,0x198651946a19861,0x808fc3e06609c66,0x194272a16c0e910,0x9c5280c5261c65,0x64001846100062,0x660506c1b06e04,0x8650245c81819,0x5140400c841fc02,0x1949f1846118461,0x195881486519558,0x194271945214865,0x184611846119452,0x14a031485218461,0xe8658220718461,0x184fc3e0528243a,0x184611846118461,0x27e0a27c6118461,0x1485282c5209c27,0x184611482714852,0x8309f1846118461,0x8405283c9f83a0d,0x194521485214865,0x184611480414803,0x184611846118461,0x184611846118461,0x1489f1489f18461,0x1486109c9f7d89f,0x82a0114a0b14852,0x522115b14706d10,0x5241d0001505d48,0x9e0309c275294a,0x5294a5282709e0b,0x5e121d94b0754a,0x5985d199d744a13,0x17566530521496c,0x599892b82718211,0x64001ec7b0005c,0x24628501906c1b,0x5340b18c020085d,0x5685d1ec7b03072,0x1745d1758a1805d,0x8447b1ec7b1edd4,0x6018060]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6_8 : List (List Nat) := [[w13,w111,w122,w146,w149,w195,w210],[w2,w13,w111,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_8 : LevelN true n72_T 6 n72_d6_8 :=
  levelStep_fast (nl := 199) (nx := n72_x5) (hintWords 1024 6 [0x4a85d8554e06d12,0x4481b491f7]) n72_cfg n72_l5 n72_len5 rfl (by decide +kernel)
def n72_d6 : List (List Nat) := (((n72_d6_0 ++ n72_d6_1) ++ (n72_d6_2 ++ n72_d6_3)) ++ ((n72_d6_4 ++ n72_d6_5) ++ (n72_d6_6 ++ (n72_d6_7 ++ n72_d6_8))))
theorem n72_l6 : LevelN true n72_T 6 n72_d6 := (LevelN_append (LevelN_append (LevelN_append n72_l6_0 n72_l6_1) (LevelN_append n72_l6_2 n72_l6_3)) (LevelN_append (LevelN_append n72_l6_4 n72_l6_5) (LevelN_append n72_l6_6 (LevelN_append n72_l6_7 n72_l6_8))))
def n72_x6 := toC16 n72_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len6 : 98 = n72_d6.length := by decide +kernel
def n72_d7_0 : List (List Nat) := [[w41,w111,w122,w146,w195,w210],[w102,w111,w122,w146,w195,w210],[w102,w111,w122,w146,w210],[w20,w111,w122,w146,w210],[w107,w111,w122,w146,w195,w210],[w122,w146,w195,w210,w219],[w9,w111,w122,w146,w195,w210],[w9,w122,w146,w195,w210],[w44,w111,w122,w146,w195,w210],[w111,w122,w146,w195,w210,w224],[w46,w111,w122,w146,w195,w210],[w111,w122,w146,w189,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l7_0 : LevelN true n72_T 7 n72_d7_0 :=
  levelStep_fast (nl := 98) (nx := n72_x6) (hintWords 512 7 [0x1c0e0003814321a,0x18341a0001c0e07,0x6c3a1c0e870361b,0x6c37500d86c374f,0x1c0e070381ea21b,0x68341a0d0643407,0x68341a0d068341a,0x68341a0d06aa41c,0x1c0e070381c3553,0x1c0e070381c0e07,0x6432190c8640e07,0x72a8190c8643619,0x2020e8683955,0x14c0001008040201,0x64a61bab86eac19,0x56eb559ac028341a,0x40201afd7abb5c,0x6834530d0040201,0x68341a0d068341a,0x68341a0d0683a1d,0x402010086ac01a,0x40201008040201,0x40201008040201,0x74a6530e874a653,0x5903b6329d88a761,0x683a1db28743a1d,0x14c020100804041d,0x5aed569b414ecf66,0x680201008040201,0x68341a0d0683453,0x402010d5b0341a,0x40201008040201,0x43a1ab714eda53,0x743a48010080402,0x743a1d0e874901d,0x680402010080402,0x68341aa9068341a,0x804020d5bc341a,0x80402010080402,0x12e41ab8922e048,0x2c160b058001604,0x9c37730cb74000b,0x74c15913865ba1b,0x30341abadd03a60,0x68160b0582c160b,0x68341a0d068341a,0x5c8341a0d068341a,0x2c160b0582c341a,0x2c160b0582c160b,0x374c0dd0582c160b,0x5e44eddbc5ddbb76,0xcc060bd180c027,0xc06030180c0603,0xc06030180c0603,0x19852030180c0603,0x6afa29be0a6f629,0x19afe66bf068341a,0x68341a0d068341a,0x80bb90683404,0x8c0004020100804,0x6f07820de070019,0x14abb850c8670823,0x683587c3074a41d,0x100804020100803,0x68341a118680804,0x5b2c01a0d0683553,0x6ade520d068341a,0x68341a0d5c8341a,0x10080402068341a,0x100804020100804,0x1484604020100804,0x62c478ac488f1023,0x148a58e2914b1b8c,0x8c0804020100804,0x14b279211e47218f,0x1008030d06b2852,0x100804020100804,0x1484604020100804,0x6632e23cb08f2a23,0x68b61b0d94b3252,0x400010cd06c345b,0x743200080402010,0x6c361b06864320e,0x40219c0d86c379b,0x16cb619080402010,0x74b7610e96cb619,0x657117b2ddd8b61d,0x40201008040205b,0x402010080402010,0x64321d0c8643210,0x6432190d8643219,0x4824120e8743a1d,0x6460190c8482412,0x5c14030b6d88601b,0x62b137c185e2ee30,0x6c3430ce86c6196,0x48241209068601b,0x482412090482412,0x482400090482412,0x643219090480012,0x6432190c86c3219,0x67836140c86c3219,0x7541a00da833ea0,0x6426190ea80361b,0x298341a0da98361b,0x29a2d086c361a,0x6400140a0502814,0x29c3aa70d86c241b,0x5022190ce8c361d,0x29832140a0502814,0x29add635329832a6,0x5f54d7913a9ae2a7,0x5028145365f198b,0x5028140a0502814,0x6432190a0502814,0x64321b0c8643219,0x542aa7d229c4e19,0x550cb100a8542a15,0x6b4a1a32d644e65,0x743465d4ea34fa6,0x1944e650e874cb64,0x542a1532e631b7e,0x542a000a8542a15,0x542a150a8540015,0x542a150a8542a15,0x44037aa0cc402a15,0x76201d8806c4e19,0x5f561d13c433d10,0x743a1d0e8603a1d,0x743bab]) n72_cfg n72_l6 n72_len6 rfl (by decide +kernel)
def n72_d7_1 : List (List Nat) := [[w13,w111,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l7_1 : LevelN true n72_T 7 n72_d7_1 :=
  levelStep_fast (nl := 98) (nx := n72_x6) (hintWords 512 7 [0x6b4345d0d176bbac,0x5c2e170b8002fae,0x6c037af0cc480017,0x742bab0e866241b,0x5c2e170b85c2c1d,0x5943a5daa9762417,0x5fcbb7a2e8743a5d,0x5c2e170b977338e,0x5c2e170b85c2e17,0x7624170b85c2e17,0x774912cfc483b12,0x3a1d0e8743bab]) n72_cfg n72_l6 n72_len6 rfl (by decide +kernel)
def n72_d7 : List (List Nat) := (n72_d7_0 ++ n72_d7_1)
theorem n72_l7 : LevelN true n72_T 7 n72_d7 := (LevelN_append n72_l7_0 n72_l7_1)
def n72_x7 := toC16 n72_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len7 : 13 = n72_d7.length := by decide +kernel
def n72_d8_0 : List (List Nat) := [[w111,w122,w146,w195,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l8_0 : LevelN true n72_T 8 n72_d8_0 :=
  levelStep_fast (nl := 13) (nx := n72_x7) (hintWords 512 7 [0x640000000000000,0x743551a806a9e1a,0x55aab540d54c3552,26,0,0x56033570c8743200,0x3b5b0ed6ab219]) n72_cfg n72_l7 n72_len7 rfl (by decide +kernel)
def n72_d8 : List (List Nat) := n72_d8_0
theorem n72_l8 : LevelN true n72_T 8 n72_d8 := n72_l8_0
def n72_x8 := toC16 n72_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len8 : 1 = n72_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 9 :=
  lowSearch n72_B n72_l8 (by decide +kernel)

def n76_T : Nat := 0x3ff57ffeeccfedc
def n76_R : List Nat := [0,1,2,3,4,5]
def n76_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,4,20),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0xffff0000ffff,9,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n76_B n72_B n72_L (by decide +kernel)
def n76_Z : List SliceD := [(0xffff0000ffff,9,[0,1,2,3,5],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n76_s0
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[],[2,4,9,12,13,25,26,29,30,32,37,41,42,44,46,56],[0,1,5,8,17,20,21,24,28,43,45,47,58,59,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [4,16,0x200,0x1000,0x2000,0x2000000,0x4000000,0x20000000,0x40000000,0x100000000,0x2000000000,0x20000000000,0x40000000000,0x100000000000,0x400000000000,0x100000000000000]
def n76_QM : List Nat := [1,2,32,0x100,0x20000,0x100000,0x200000,0x1000000,0x10000000,0x80000000000,0x200000000000,0x800000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d9_0 : List (List Nat) := [[w111,w122,w146,w195,w210,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l9_0 : LevelN true n76_T 9 n76_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x38d30b289207,0x8208208240104f,0x1045830d5513491,0x82082186605157,0x8281f79d71b699,0x820829238a1082,0x82082a279a5]) n76_cfg (LevelN_nil true n76_T 8) rfl rfl (by decide +kernel)
def n76_d9 : List (List Nat) := n76_d9_0
theorem n76_l9 : LevelN true n76_T 9 n76_d9 := n76_l9_0
def n76_x9 := toC16 n76_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len9 : 1 = n76_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 10 :=
  lowSearch n76_B n76_l9 (by decide +kernel)


def raw : Nat := 18158698415799861539
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 13]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n76_T) (V := 12) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7)
    (by decide +kernel) (by decide +kernel) n76_B n76_L h hlt

end PEqualNP.Outside.V_meta_127615__k12

theorem PEqualNP.Outside.V_meta_127615__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158698415799861539 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158698415799861539 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127615__k12.upper, PEqualNP.Outside.V_meta_127615__k12.lower⟩
