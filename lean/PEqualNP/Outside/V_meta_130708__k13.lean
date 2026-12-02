import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130708__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xdcdcdcdcdcdcdcdc
def w4 : Nat := 0xbabababababababa
def w5 : Nat := 0xfafafafafafafafa
def w6 : Nat := 0x5050505050505050
def w7 : Nat := 0xfcfcfcfcfcfcfcfc
def w8 : Nat := 0x3030303030303030
def w9 : Nat := 0x8c8c8c8c8c8c8c8c
def w10 : Nat := 0xeaeaeaeaeaeaeaea
def w11 : Nat := 0xc0c0c0c0c0c0c0c0
def w12 : Nat := 0xc0c0c0c0c0c0c0c
def w13 : Nat := 0xe0e0e0e0e0e0e0e
def w14 : Nat := 0x3232323232323232
def w15 : Nat := 0xeeeeeeeeeeeeeeee
def w16 : Nat := 0x2222222222222222
def w17 : Nat := 0xa0a0a0a0a0a0a0a
def w18 : Nat := 0xa0a0a0a0a0a0a0a0
def w19 : Nat := 0xf4f4f4f4f4f4f4f4
def w20 : Nat := 0xaeaeaeaeaeaeaeae
def w21 : Nat := 0x4444444444444444
def w22 : Nat := 0xf8f8f8f8f8f8f8f8
def w23 : Nat := 0xa2a2a2a2a2a2a2a2
def w24 : Nat := 0x8888888888888888
def w25 : Nat := 0xcc44cc44cc44cc44
def w26 : Nat := 0xfff0fff0fff0fff0
def w27 : Nat := 0xaa22aa22aa22aa22
def w28 : Nat := 0xfaf0faf0faf0faf0
def w29 : Nat := 0xff00ff00ff00ff00
def w30 : Nat := 0xaa00aa00aa00aa00
def w31 : Nat := 0xaa00aa00aa00aa
def w32 : Nat := 0xfcf0fcf0fcf0fcf0
def w33 : Nat := 0xcc00cc00cc00cc00
def w34 : Nat := 0xcc00cc00cc00cc
def w35 : Nat := 0xeecceecceecceecc
def w36 : Nat := 0xf3f0f3f0f3f0f3f0
def w37 : Nat := 0xc0f0c0f0c0f0c0f0
def w38 : Nat := 0xddccddccddccddcc
def w39 : Nat := 0xd1f0d1f0d1f0d1f0
def w40 : Nat := 0x5500550055005500
def w41 : Nat := 0x2200220022002200
def w42 : Nat := 0x1100110011001100
def w43 : Nat := 0x3300330033003300
def w44 : Nat := 0xffccffccffccffcc
def w45 : Nat := 0xf000f000f000f000
def w46 : Nat := 0xf000f000f000f00
def w47 : Nat := 0xccc0ccc0ccc0ccc0
def w48 : Nat := 0xccfcccfcccfcccfc
def w49 : Nat := 0xffa0ffa0ffa0ffa0
def w50 : Nat := 0xcc0ccc0ccc0ccc0c
def w51 : Nat := 0xff50ff50ff50ff50
def w52 : Nat := 0xcc5ccc5ccc5ccc5c
def w53 : Nat := 0xa000a000a000a0
def w54 : Nat := 0x50005000500050
def w55 : Nat := 0xf000f000f000f0
def w56 : Nat := 0xffff0000ffff0000
def w57 : Nat := 0xf0f00000f0f00000
def w58 : Nat := 0xf0f00000f0f0000
def w59 : Nat := 0xfff00000fff0
def w60 : Nat := 0xf0f0f000f0f0f00
def w61 : Nat := 0xcccc0000cccc
def w62 : Nat := 0xf0fa0000f0fa
def w63 : Nat := 0xcc440000cc44
def w64 : Nat := 0xffff00aaffff00aa
def w65 : Nat := 0xffffff00ffffff00
def w66 : Nat := 0xaaaa0000aaaa
def w67 : Nat := 0xf0fc0000f0fc
def w68 : Nat := 0xaa220000aa22
def w69 : Nat := 0xffff00ccffff00cc
def w70 : Nat := 0xcccccc44cccccc44
def w71 : Nat := 0xaaaaaa22aaaaaa22
def w72 : Nat := 0xf5f5f500f5f5f500
def w73 : Nat := 0xfaf00000faf0
def w74 : Nat := 0xf0f0a000f0f0a00
def w75 : Nat := 0xfffff0f0fffff0f0
def w76 : Nat := 0xf0f00000f0f0
def w77 : Nat := 0xf0faf0faf0faf0fa
def w78 : Nat := 0xfffff0fafffff0fa
def w79 : Nat := 0xf0f000a0f0f000a
def w80 : Nat := 0xaaccee00aaccee
def w81 : Nat := 0xaaf0fa00aaf0fa
def w82 : Nat := 0xccaaee00ccaaee
def w83 : Nat := 0xf0fcf0fcf0fcf0fc
def w84 : Nat := 0xf3f3f300f3f3f300
def w85 : Nat := 0xfcf00000fcf0
def w86 : Nat := 0xf0f0c000f0f0c00
def w87 : Nat := 0xfffff0fcfffff0fc
def w88 : Nat := 0xf0f000c0f0f000c
def w89 : Nat := 0xccf0fc00ccf0fc
def w90 : Nat := 0xff000000ff00
def w91 : Nat := 0xaaaaaa00aaaaaa00
def w92 : Nat := 0xf0f0f0faf0f0f0fa
def w93 : Nat := 0xaa000000aa
def w94 : Nat := 0xcccccc00cccccc00
def w95 : Nat := 0xf0f0f0fcf0f0f0fc
def w96 : Nat := 0xcc000000cc
def w97 : Nat := 0xffff0a0affff0a0a
def w98 : Nat := 0xffffaa00ffffaa00
def w99 : Nat := 0xffffaaaaffffaaaa
def w100 : Nat := 0xf0f0fafaf0f0fafa
def w101 : Nat := 0xffff0c0cffff0c0c
def w102 : Nat := 0xffffcc00ffffcc00
def w103 : Nat := 0xffffccccffffcccc
def w104 : Nat := 0xf0f0fcfcf0f0fcfc
def w105 : Nat := 0xfffffff0fffffff0
def w106 : Nat := 0xaa0aaa0aaa0aaa0a
def w107 : Nat := 0xffff0f00ffff0f00
def w108 : Nat := 0xff00fff0ff00fff0
def w109 : Nat := 0xf0f0fff0f0f0fff0
def w110 : Nat := 0xf0f000f0f0f000f0
def w111 : Nat := 0xff00ff00aa00aa
def w112 : Nat := 0xf0f0f00ffffff00
def w113 : Nat := 0xaaaa0000aaaa0000
def w114 : Nat := 0xf0f0f0f000000000
def w115 : Nat := 0xfff0fff00000000
def w116 : Nat := 0xcccc4444cccc4444
def w117 : Nat := 0xff0fff0f00000000
def w118 : Nat := 0xf000f000000000
def w119 : Nat := 0xffffffff00000000
def w120 : Nat := 0xff00ff00000000
def w121 : Nat := 0xff00ff00cc00cc
def w122 : Nat := 0xcccc0000cccc0000
def w123 : Nat := 0xaaaa2222aaaa2222
def w124 : Nat := 0xf0a0f00ffaaff00
def w125 : Nat := 0xfafaf0f0aaaa0000
def w126 : Nat := 0xfff0fff0ff00ff00
def w127 : Nat := 0xf000f00ff00ff00
def w128 : Nat := 0xff00f000ff0000
def w129 : Nat := 0xffffffffaaaaaaaa
def w130 : Nat := 0xfffff0f0ffff0000
def w131 : Nat := 0xf000f00000000000
def w132 : Nat := 0xf0fff0ff00aa00aa
def w133 : Nat := 0xff00ff0faa00aaaa
def w134 : Nat := 0xffff0000aaaa
def w135 : Nat := 0xaaaaa0a0aaaa0000
def w136 : Nat := 0xf0f0000aaaa
def w137 : Nat := 0xff00ff0fff00ffaa
def w138 : Nat := 0xf0c0f00ffccff00
def w139 : Nat := 0xfcfcf0f0cccc0000
def w140 : Nat := 0xffffffffcccccccc
def w141 : Nat := 0xf0fff0ff00cc00cc
def w142 : Nat := 0xff00ff0fcc00cccc
def w143 : Nat := 0xffff0000cccc
def w144 : Nat := 0xccccc0c0cccc0000
def w145 : Nat := 0xf0f0000cccc
def w146 : Nat := 0xff00ff0fff00ffcc
def w147 : Nat := 0xff00ff00ff0000
def w148 : Nat := 0xf0fff0ff00ff0000
def w149 : Nat := 0xf0f0f0fffff0000
def w150 : Nat := 0xccccc4c4cccc4444
def w151 : Nat := 0xaaaaa2a2aaaa2222
def w152 : Nat := 0xff55f050ff550000
def w153 : Nat := 0xffaaff00ffaaff00
def w154 : Nat := 0xfa00f000aa0000
def w155 : Nat := 0xaaff00ffaaaa0000
def w156 : Nat := 0x5555ff005555ff00
def w157 : Nat := 0x5555ffaa5555ffaa
def w158 : Nat := 0xf0f0f0f00000000
def w159 : Nat := 0xff00ff0000000000
def w160 : Nat := 0xffffff00ffff0000
def w161 : Nat := 0xf000f0aff00ffaa
def w162 : Nat := 0xff00ffaaff00ffaa
def w163 : Nat := 0xf0f0fafa0000aaaa
def w164 : Nat := 0xf000fa000000aa
def w165 : Nat := 0xa0a0a0aaaaaaaaa
def w166 : Nat := 0xc0c0c0ccccccccc
def w167 : Nat := 0xf0f0000ffff0000
def w168 : Nat := 0xff000000aa
def w169 : Nat := 0xffff00ffaaaa00aa
def w170 : Nat := 0xf000f00aa00aa
def w171 : Nat := 0xffff00ffffff00aa
def w172 : Nat := 0xddddddddcccccccc
def w173 : Nat := 0xffff5555ffff0000
def w174 : Nat := 0xff33f030ff330000
def w175 : Nat := 0xffccff00ffccff00
def w176 : Nat := 0xfc00f000cc0000
def w177 : Nat := 0xccff00ffcccc0000
def w178 : Nat := 0x3333ff003333ff00
def w179 : Nat := 0x3333ffcc3333ffcc
def w180 : Nat := 0xf000f0cff00ffcc
def w181 : Nat := 0xff00ffccff00ffcc
def w182 : Nat := 0xf0f0fcfc0000cccc
def w183 : Nat := 0xf000fc000000cc
def w184 : Nat := 0xff000000cc
def w185 : Nat := 0xffff00ffcccc00cc
def w186 : Nat := 0xf000f00cc00cc
def w187 : Nat := 0xffff00ffffff00cc
def w188 : Nat := 0xbbbbbbbbaaaaaaaa
def w189 : Nat := 0xffff3333ffff0000
def w190 : Nat := 0xffffffffffffff00
def w191 : Nat := 0xffffffffff00ff00
def w192 : Nat := 0xffffffffffff0000
def w193 : Nat := 0xffffffff00ff0000
def w194 : Nat := 0xff00ff0aff00ffaa
def w195 : Nat := 0xa0a0000aaaa
def w196 : Nat := 0xff00ff0cff00ffcc
def w197 : Nat := 0xc0c0000cccc
def w198 : Nat := 0xff0fff00ffffff00
def w199 : Nat := 0xffff00ffffff0000
def w200 : Nat := 0xaaaaffffaaaaaaaa
def w201 : Nat := 0xccccffffcccccccc
def w202 : Nat := 0xff00ffffff00ff00
def w203 : Nat := 0xf0f0f0fffffff00
def w204 : Nat := 0xaaaaaaffaaaaaaaa
def w205 : Nat := 0xccccccffcccccccc
def w206 : Nat := 0xff000000ff0000
def w207 : Nat := 0xf000f00ff0000
def w208 : Nat := 0xffffffff00
def w209 : Nat := 0xee00ee00ee00ee
def w210 : Nat := 0xeeee0000eeee
def w211 : Nat := 0xffaaffaaffaaffaa
def w212 : Nat := 0xffaa0000ffaa
def w213 : Nat := 0xf0faf0fa00aa00aa
def w214 : Nat := 0xffffffaaffffffaa
def w215 : Nat := 0xffaaff00aaaa0000
def w216 : Nat := 0x5555550055555500
def w217 : Nat := 0xf0f0f0f0a0a0a0a0
def w218 : Nat := 0xffffff00aaaaaa00
def w219 : Nat := 0xff55ff55ff00ff00
def w220 : Nat := 0x5555555500000000
def w221 : Nat := 0xffcc0000ffcc
def w222 : Nat := 0xf0fcf0fc00cc00cc
def w223 : Nat := 0xffffffccffffffcc
def w224 : Nat := 0xffccff00cccc0000
def w225 : Nat := 0x3333330033333300
def w226 : Nat := 0xf0f0f0f0c0c0c0c0
def w227 : Nat := 0xffffff00cccccc00
def w228 : Nat := 0xff33ff33ff00ff00
def w229 : Nat := 0x3333333300000000
def w230 : Nat := 0xfafafafaaaaaaaaa
def w231 : Nat := 0xff0aff0affaaffaa
def w232 : Nat := 0xfcfcfcfccccccccc
def w233 : Nat := 0xff0cff0cffccffcc
def w234 : Nat := 0xfffffff0ffffff00
def w235 : Nat := 0xffff0f00ffffff00
def w236 : Nat := 0xf000ff000000ff00
def w237 : Nat := 0xffff00000000
def w238 : Nat := 0xff00000000
def w239 : Nat := 0xaaaa00aaaaaa00aa
def w240 : Nat := 0xcccc00cccccc00cc
def w241 : Nat := 0xf0fff0f000ff0000
def w242 : Nat := 0xffff0000ff00
def w243 : Nat := 0xddddddccddddddcc
def w244 : Nat := 0xbbbbbbaabbbbbbaa
def w245 : Nat := 0xff0000ffffff00
def w246 : Nat := 0xf0f0f0f0f000f000
def w247 : Nat := 0xffffff00
def w248 : Nat := 0xf0f0f0f0f0f00000
def w249 : Nat := 0xffffff0000000000
def w250 : Nat := 0xf0f0f0f0f0f0f000
def w251 : Nat := 0xf0f0f0f0000000f0
def w252 : Nat := 0xff88ff88ff88ff88
def w253 : Nat := 0xff22ff22ff22ff22
def w254 : Nat := 0xff44ff44ff44ff44
def w255 : Nat := 0x88cc88cc88cc88cc
def w256 : Nat := 0xffff5500ffff5500
def w257 : Nat := 0xaaff0000aaff0000
def w258 : Nat := 0xcccceeeecccceeee
def w259 : Nat := 0xddddccccddddcccc
def w260 : Nat := 0x8888cccc8888cccc
def w261 : Nat := 0xff55ff00ff55ff00
def w262 : Nat := 0xf0f0f0f050505050
def w263 : Nat := 0xff00ff00ffaaffaa
def w264 : Nat := 0x88888888cccccccc
def w265 : Nat := 0xbbaabbaabbaabbaa
def w266 : Nat := 0x88aa88aa88aa88aa
def w267 : Nat := 0xffff3300ffff3300
def w268 : Nat := 0xccff0000ccff0000
def w269 : Nat := 0xaaaaeeeeaaaaeeee
def w270 : Nat := 0xbbbbaaaabbbbaaaa
def w271 : Nat := 0x8888aaaa8888aaaa
def w272 : Nat := 0xff33ff00ff33ff00
def w273 : Nat := 0xf0f0f0f030303030
def w274 : Nat := 0xff00ff00ffccffcc
def w275 : Nat := 0x88888888aaaaaaaa
def w276 : Nat := 0xff000000ff000000
def w277 : Nat := 0xaaaaffaaaaaaffaa
def w278 : Nat := 0xccccffccccccffcc
def w279 : Nat := 0xf0f0f0f000f000f0
def w280 : Nat := 0xffff0000ffffff00
def w281 : Nat := 0xffffff00ff00ff00
def w282 : Nat := 0xf0f0f0f00000f0f0
def w283 : Nat := 0xff00ff00ffffff00
def w284 : Nat := 0xff00ff000000ff00
def w285 : Nat := 0xaaaa0000aaaaaaaa
def w286 : Nat := 0xcccc0000cccccccc
def w287 : Nat := 0x5555000055550000
def w288 : Nat := 0xaaaaaaaa00000000
def w289 : Nat := 0xaaaaaaaa
def w290 : Nat := 0x3333000033330000
def w291 : Nat := 0xcccccccc00000000
def w292 : Nat := 0xcccccccc
def w293 : Nat := 0xff00ff00
def w294 : Nat := 0xffff000000000000
def w295 : Nat := 0xffff0000

def s0_T : Nat := 0x8e8e8e8e8e8e8e8e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x2,0x4,0x8,0x80]
def s0_QM : List Nat := [0x1,0x10,0x20,0x40]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x5c5c5c5c5c5c5c5c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x4,0x8,0x10,0x40]
def s1_QM : List Nat := [0x1,0x2,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0xe2e2e2e2e2e2e2e2
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x20,0x40,0x80]
def s2_QM : List Nat := [0x1,0x4,0x8,0x10]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x7676767676767676
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s3_QM : List Nat := [0x1,0x8,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w0,w3],[w4,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w1,w5],[w6,w0,w1],[w0,w1,w7],[w8,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [0x10]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x2626262626262626
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x20]
def s4_QM : List Nat := [0x1,0x8,0x10,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w9,w0],[w1,w10]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w1,w5],[w6,w0,w1],[w0,w11,w1],[w12,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x3a3a3a3a3a3a3a3a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x8,0x10,0x20]
def s5_QM : List Nat := [0x1,0x4,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0xc2c2c2c2c2c2c2c2
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x40,0x80]
def s6_QM : List Nat := [0x1,0x4,0x8,0x10,0x20]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w13,w1],[w14,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w15,w2],[w16,w1,w2],[w1,w2,w5],[w17,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x9090909090909090
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,7],[0,1,2,3,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x10,0x80]
def s7_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w8,w18],[w6,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w18,w1,w2],[w6,w1,w2],[w0,w11,w2],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x110]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x6c6c6c6c6c6c6c6c
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x4,0x8,0x20,0x40]
def s8_QM : List Nat := [0x1,0x2,0x10,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_1 : List (List Nat) := [[w18,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w18,w0,w1],[w18,w1,w2],[w18,w1],[w17,w0,w1],[w6,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0x0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 5 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 5) (nx := s8_x_2) (decHints s8_P 5 [0x43210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xcacacacacacacaca
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x8,0x40,0x80]
def s9_QM : List Nat := [0x1,0x4,0x10,0x20]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x5e5e5e5e5e5e5e5e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s10_QM : List Nat := [0x1,0x20,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w0,w19],[w20,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w15,w2],[w21,w0,w2],[w0,w2,w7],[w12,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [0x10]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x5252525252525252
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x10,0x40]
def s11_QM : List Nat := [0x1,0x4,0x8,0x20,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w0,w22],[w23,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w24,w0,w2],[w16,w0,w2],[w0,w2,w7],[w12,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [0x10]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x880e880e880e880e
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,11,15],[0,4,5,6,7,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x4,0x8,0x800,0x8000]
def s12_QM : List Nat := [0x1,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,4,3,2,6,8,5,7,10,9]]
def s12_d_2 : List (List Nat) := [[w0,w25,w26],[w27,w1,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w28,w29],[w30,w0,w1,w26],[w0,w25,w2,w29],[w31,w0,w1,w26],[w0,w1,w32,w29],[w0,w33,w1,w26],[w27,w1,w2,w29],[w34,w0,w1,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [0x2233]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 8 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w24,w0,w1,w2,w29],[w30,w0,w1,w2,w29],[w31,w0,w1,w2,w29],[w0,w33,w1,w2,w29],[w34,w0,w1,w2,w29],[w0,w1,w29,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 8) (nx := s12_x_3) (decHints s12_P 19 [0x6529a46085712031,0x9]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 6 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 6) (nx := s12_x_4) (decHints s12_P 21 [0x151e047421e04113,0xe060018]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0xf808f808f808f808
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,11,12,13,14,15],[0,1,2,4,5,6,7,8,9,10])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x8,0x800,0x1000,0x2000,0x4000,0x8000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x400]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x77f077f077f077f0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,8,9,10,12,13,14],[0,1,2,3,11,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x800,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x1d3c1d3c1d3c1d3c
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],true),(0x3333333333333333,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(0,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,8,10,11,12],[0,1,6,7,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x4,0x8,0x10,0x20,0x100,0x400,0x800,0x1000]
def s15_QM : List Nat := [0x1,0x2,0x40,0x80,0x200,0x2000,0x4000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s15_d_1 : List (List Nat) := [[w35,w36],[w37,w38],[w1,w39]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 3 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w30,w1,w36],[w40,w37,w1],[w41,w1,w36],[w42,w37,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 3) (nx := s15_x_1) (decHints s15_P 6 [0x455343]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w1,w36,w29],[w0,w37,w1,w29],[w43,w0,w1,w36],[w43,w0,w37,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [0x6543]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w7,w29],[w8,w0,w1,w2,w29],[w0,w1,w2,w44],[w43,w0,w1,w2,w29],[w43,w0,w1,w2],[w0,w1,w45,w2,w29],[w46,w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 23 [0x1981984370121122,0xba22651]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 7 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 7) (nx := s15_x_4) (decHints s15_P 20 [0x61512423279e0700,0x3b112b1b]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 0xfee0fee0fee0fee
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11],[0,4,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x800]
def s16_QM : List Nat := [0x1,0x10,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0xf00ef00ef00ef00e
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,12,13,14,15],[0,4,5,6,7,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x4,0x8,0x1000,0x2000,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0xae0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0xc30ac30ac30ac30a
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,2)]),(1,[(0,0,2)]),(1,[(3,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,8,9,14,15],[0,2,4,5,6,7,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x2,0x8,0x100,0x200,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,4,7,2,5,8,9,3,6]]
def s18_d_2 : List (List Nat) := [[w17,w46,w33]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x2]) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w0,w33,w2,w26],[w46,w0,w33,w2],[w0,w47,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 1) (nx := s18_x_2) (decHints s18_P 3 [0x322]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 3 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w0,w33,w2,w29],[w0,w1,w2,w29,w26],[w46,w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 3) (nx := s18_x_3) (decHints s18_P 21 [0x3146300250e25252,0x691407]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 19 [0x2e00e142e14111e0,0x78681e03]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0xf088f088f088f088
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,12,13,14,15],[0,1,2,4,5,6,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x8,0x80,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x800]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0xe2aae2aae2aae2aa
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,7,9,13,14,15],[0,2,4,6,8,10,11,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x2000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x400,0x800,0x1000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0x8f8e8f8e8f8e8f8e
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,7,8,9,10,11,15],[0,4,5,6,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x4,0x8,0x80,0x100,0x200,0x400,0x800,0x8000]
def s21_QM : List Nat := [0x1,0x10,0x20,0x40,0x1000,0x2000,0x4000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x3e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0x8e008e008e008e
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x4,0x8,0x80]
def s22_QM : List Nat := [0x1,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x3e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0x30a030a030a030a
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,8,9],[0,2,4,5,6,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x8,0x100,0x200]
def s23_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 0xcc02cc02cc02cc02
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,10,11,14,15],[0,2,3,4,5,6,7,8,9,12,13])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x400,0x800,0x4000,0x8000]
def s24_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0xae0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0x335c335c335c335c
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(2,1,2)]),(1,[(2,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,6,8,9,12,13],[0,1,5,7,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x8,0x10,0x40,0x100,0x200,0x1000,0x2000]
def s25_QM : List Nat := [0x1,0x2,0x20,0x80,0x400,0x800,0x4000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,2,3,8,9,10,11,1,6,7,4,5,12,13,14]]
def s25_d_1 : List (List Nat) := [[w48,w49],[w50,w51],[w52,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_1 : LevelN true s25_T 1 s25_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 0) rfl rfl (by decide +kernel)
def s25_x_1 := toC16 s25_d_1
theorem s25_n_1 : 3 = s25_d_1.length := rfl
def s25_d_2 : List (List Nat) := [[w18,w48,w29],[w6,w50,w29],[w53,w48,w29],[w54,w50,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 3) (nx := s25_x_1) (decHints s25_P 6 [0x453543]) s25_cfg s25_l_1 s25_n_1 rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 4 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w0,w48,w2,w29],[w0,w50,w2,w29],[w55,w0,w48,w29],[w55,w0,w50,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 4) (nx := s25_x_2) (decHints s25_P 4 [0x6543]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 4 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w0,w11,w1,w2,w29],[w8,w0,w1,w2,w29],[w0,w1,w2,w29,w44],[w34,w0,w1,w2,w29],[w0,w1,w29,w26],[w55,w0,w1,w2,w29],[w55,w0,w1,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 4) (nx := s25_x_3) (decHints s25_P 22 [0x29843702122110ba,0xe126598]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 7 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 7) (nx := s25_x_4) (decHints s25_P 22 [0x5142230e070076e0,0x13b2b1b2116]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0x8900890089008900
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[8,11,15],[0,1,2,3,4,5,6,7,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x100,0x800,0x8000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8191 3 13 8192 67117057 549755813887 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x76fc76fc76fc76fc
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,9,10,12,13,14],[0,1,8,11,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s27_QM : List Nat := [0x1,0x2,0x100,0x800,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x4e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0x260c260c260c260c
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,9,10,13],[0,1,4,5,6,7,8,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x8,0x200,0x400,0x2000]
def s28_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x800,0x1000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x4e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x7f70ff007f70ff0
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,8,9,10,11,16,17,18,20,21,22,23,24,25,26],[0,1,2,3,12,13,14,15,19,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x1000,0x2000,0x4000,0x8000,0x80000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x25fe0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 0xf00f00eef00f00ee
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
def s30_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,16,17,18,19,28,29,30,31],[0,4,8,9,10,11,12,13,14,15,20,21,22,23,24,25,26,27])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x10000,0x20000,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_QM : List Nat := [0x1,0x10,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x25fe0]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 0xf8088888f8088888
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,20,28),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s31_B s13_B s13_L (by decide +kernel)
def s31_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,7,11,15,19,27,28,29,30,31],[0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,20,21,22,23,24,25,26])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x8,0x80,0x800,0x8000,0x80000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0x80f88ee080f88ee
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (0xf0f00000f0f0,4,[0,1,3],false) := mkSlice (w := 4) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (0x55005500550055,3,[1,2,4],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (0x33003300330033,3,[0,2,4],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f00000f0f0,4,[0,1,3],false),(0x55005500550055,3,[1,2,4],false),(0x33003300330033,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,5,6,7,11,15,16,17,18,19,27],[0,4,8,9,10,12,13,14,20,21,22,23,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x8000000]
def s32_QM : List Nat := [0x1,0x10,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 8 8 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,3,2,5,4,8,6,7,1]]
def s32_d_5 : List (List Nat) := [[w0,w1,w15,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0x1]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 1 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 1) (nx := s32_x_5) (decHints s32_P 31 [0x343424621e01451,0x3286e0313121721e,0x32]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 0x880f880e880f880e
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s33_B s12_B s12_L (by decide +kernel)
def s33_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,11,15,16,17,18,19,27,31],[0,4,5,6,7,8,9,10,12,13,14,20,21,22,23,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x4,0x8,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x8000000,0x80000000]
def s33_QM : List Nat := [0x1,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x20fe0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 0xf0f0880ef0f0880e
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0xcccccccccccccccc,6,[0,2,3,4],true) := mkSlice (w := 2) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],true) := mkSlice (w := 1) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s34_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (0xf0f00000f0f,4,[0,1,3],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (0x4444444444444444,4,[2,3,4],true) := mkSlice (w := 2) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (0x8888888888888888,4,[2,3,4],true) := mkSlice (w := 3) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (0x33003300330033,4,[0,2,4],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (0x2222222222222222,4,[2,3,4],true) := mkSlice (w := 1) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (0xaaaa0000aaaa,3,[1,2,3],true) := mkSlice (w := 1) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (0xaa00aa00aa00aa00,3,[1,2,4],false) := mkSlice (w := 9) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_17 : SliceProp true s34_R s34_T (0xcccc0000cccc,3,[0,2,3],true) := mkSlice (w := 2) s34_B s1_B s1_L (by decide +kernel)
def s34_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false),(0xcccccccccccccccc,6,[0,2,3,4],true),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],true),(0x3333333333333333,5,[0,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf0f00000f0f,4,[0,1,3],false),(0x4444444444444444,4,[2,3,4],true),(0x8888888888888888,4,[2,3,4],true),(0x33003300330033,4,[0,2,4],false),(0x55005500550055,4,[1,2,4],false),(0x2222222222222222,4,[2,3,4],true),(0xaaaa0000aaaa,3,[1,2,3],true),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xaa00aa00aa00aa00,3,[1,2,4],false),(0xcccc0000cccc,3,[0,2,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_17
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(0,0,1)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(10,[(1,1,2)]),(1,[(1,2,3)]),(12,[(2,0,2)]),(2,[(1,2,3)]),(9,[(1,0,1)]),(0,[(0,0,3),(1,2,3)]),(0,[(0,0,3)]),(2,[(3,1,2)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,2,3)]),(13,[(1,0,1)]),(11,[(1,0,2)]),(11,[(2,0,2)]),(0,[(2,1,3)]),(0,[(0,1,3),(1,2,3)]),(0,[(0,1,3)]),(1,[(3,1,2)]),(0,[(2,1,3),(1,2,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(9,[(3,0,1)]),(0,[(1,2,3)]),(9,[(1,1,2)]),(1,[(2,2,3)]),(2,[(2,2,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,11,15,20,21,22,23,28,29,30,31],[0,4,5,6,7,8,9,10,12,13,14,16,17,18,19,24,25,26,27])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x4,0x8,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_QM : List Nat := [0x1,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 46 46 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[8,4,0,3,11,7,1,2,5,6,12,9,15,16,13,10],[42,14,22,29,34,24,51,55,56,46,47,48,50,52,53,54],[57,58,59,19,20,66,49,18,27,60,62,64,68,74,36,88],[94,95,106,21,61,63,65,67,69,70,71,80,84,85,87,92],[39,40,98,99,100,17,28,72,73,77,78,79,81,82,86,37],[89,90,93,97,102,103,104,107,25,26,30,31,75,76,35,83],[91,38,96,43,101,105,44,23,32,33,41,108,109,110,111,112],[113,114,115,116,117,118,45]]
def s34_d_4 : List (List Nat) := [[w0,w25,w57,w26,w56],[w58,w0,w25,w26,w56],[w59,w0,w25,w2,w56],[w60,w0,w25,w2,w56],[w61,w62,w0,w2,w29],[w63,w0,w2,w64,w65],[w66,w67,w1,w2,w29],[w27,w1,w57,w26,w56],[w58,w27,w1,w26,w56],[w59,w27,w1,w2,w56],[w60,w27,w1,w2,w56],[w68,w1,w2,w69,w65],[w60,w0,w70,w2,w56],[w60,w71,w1,w2,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x1e4]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 14 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w1,w2,w72,w56,w65],[w0,w1,w57,w28,w29,w56],[w58,w0,w1,w28,w29,w56],[w73,w0,w1,w2,w29,w56],[w74,w0,w1,w2,w29,w56],[w59,w30,w0,w1,w2,w56],[w60,w30,w0,w1,w2,w56],[w0,w25,w2,w26,w56],[w0,w25,w57,w2,w29,w56],[w0,w25,w2,w29,w56,w75],[w76,w0,w25,w2,w29,w56],[w58,w0,w25,w2,w29,w56],[w0,w25,w2,w56,w65],[w61,w0,w2,w77,w29,w56],[w0,w1,w2,w29,w56,w78],[w62,w0,w1,w2,w29,w56],[w0,w1,w2,w77,w56,w65],[w63,w0,w2,w29,w56,w64],[w0,w1,w2,w26,w56,w64],[w79,w0,w1,w2,w29,w56],[w0,w1,w2,w64,w65],[w80,w0,w2,w29,w56],[w61,w31,w0,w2,w26,w56],[w59,w31,w0,w1,w2,w56],[w81,w0,w1,w2,w29,w56],[w31,w60,w0,w1,w2,w56],[w82,w1,w2,w29,w56],[w66,w1,w2,w83,w29,w56],[w66,w34,w1,w2,w26,w56],[w0,w1,w2,w84,w56,w65],[w0,w1,w57,w32,w29,w56],[w58,w0,w1,w32,w29,w56],[w85,w0,w1,w2,w29,w56],[w86,w0,w1,w2,w29,w56],[w59,w0,w33,w1,w2,w56],[w60,w0,w33,w1,w2,w56],[w27,w1,w2,w26,w56],[w27,w1,w57,w2,w29,w56],[w27,w1,w2,w29,w56,w75],[w76,w27,w1,w2,w29,w56],[w58,w27,w1,w2,w29,w56],[w27,w1,w2,w56,w65],[w0,w1,w2,w29,w56,w87],[w67,w0,w1,w2,w29,w56],[w0,w1,w2,w83,w56,w65],[w68,w1,w2,w29,w56,w69],[w0,w1,w2,w26,w56,w69],[w88,w0,w1,w2,w29,w56],[w0,w1,w2,w69,w65],[w59,w34,w0,w1,w2,w56],[w89,w0,w1,w2,w29,w56],[w34,w60,w0,w1,w2,w56],[w59,w0,w1,w2,w65],[w90,w60,w0,w1,w2,w65],[w60,w91,w0,w1,w2,w56],[w0,w70,w2,w56,w65],[w0,w1,w2,w92,w56,w65],[w93,w60,w0,w1,w2,w56],[w60,w0,w94,w1,w2,w56],[w71,w1,w2,w56,w65],[w0,w1,w2,w95,w56,w65],[w96,w60,w0,w1,w2,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 14) (nx := s34_x_4) (decHints s34_P 212 [0xba2b02b1222b0e18,0xb84b0c5fbeb5441,0x530b84b4545eb453,0xc254bc541ba2bfb4,0xa6b4bb3b0b60b1c1,0xb55a2b1ba2362094,0x40b663b440b22bb1,0xc1704b044a0f0b3b,0xb0b0ba770e0babc0,0xb33130b0a2c2a6b3,0xc5441ba2b01b1221,0x3c4530b83bcb54c3,0x2b4c4530b83b4545,0x3b73b2c54db541ba,0x2287094a0faa5c0b,0x60225541b5c2b1b4,0xa2b0552205bdbcb1,0x1ba2b06c546c541b,0x7c547c54]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 62 = s34_d_5.length := by decide +kernel
def s34_d_6 : List (List Nat) := [[w24,w0,w1,w2,w29,w56,w75],[w76,w24,w0,w1,w2,w29,w56],[w24,w0,w1,w2,w56,w65],[w0,w1,w2,w29,w56,w97],[w61,w17,w0,w2,w29,w56],[w17,w0,w1,w2,w56,w65],[w0,w1,w2,w28,w29,w56],[w0,w1,w2,w29,w56,w98],[w30,w0,w1,w2,w26,w56],[w30,w0,w1,w2,w29,w56,w75],[w76,w30,w0,w1,w2,w29,w56],[w30,w0,w1,w2,w56,w65],[w0,w25,w2,w29,w56],[w0,w1,w2,w77,w29,w56],[w0,w1,w2,w29,w56,w64],[w61,w31,w0,w2,w29,w56],[w31,w0,w1,w2,w26,w56],[w31,w0,w1,w2,w29,w56,w75],[w76,w31,w0,w1,w2,w29,w56],[w31,w0,w1,w2,w56,w65],[w1,w2,w29,w26,w56,w99],[w46,w1,w2,w29,w56,w99],[w0,w1,w2,w100,w29,w56],[w66,w1,w2,w100,w29,w56],[w66,w12,w1,w2,w29,w56],[w66,w34,w1,w2,w29,w56],[w66,w1,w2,w29,w26,w56],[w0,w1,w2,w29,w56,w101],[w12,w0,w1,w2,w56,w65],[w0,w1,w2,w32,w29,w56],[w0,w1,w2,w29,w56,w102],[w0,w33,w1,w2,w26,w56],[w0,w33,w1,w2,w29,w56,w75],[w76,w0,w33,w1,w2,w29,w56],[w0,w33,w1,w2,w56,w65],[w27,w1,w2,w29,w56],[w0,w1,w2,w83,w29,w56],[w0,w1,w2,w29,w56,w69],[w34,w0,w1,w2,w26,w56],[w34,w0,w1,w2,w29,w56,w75],[w76,w34,w0,w1,w2,w29,w56],[w34,w0,w1,w2,w56,w65],[w0,w2,w29,w26,w56,w103],[w46,w0,w2,w29,w56,w103],[w0,w1,w2,w104,w29,w56],[w61,w0,w2,w104,w29,w56],[w61,w0,w2,w29,w26,w56],[w0,w1,w2,w26,w56,w65],[w90,w0,w1,w2,w26,w56],[w0,w1,w2,w29,w56,w105],[w59,w0,w1,w2,w29,w26,w56],[w59,w0,w1,w2,w29,w56],[w106,w1,w2,w29,w56],[w0,w50,w2,w29,w56],[w0,w1,w2,w29,w26,w56],[w0,w1,w2,w29,w56,w107],[w46,w0,w1,w2,w56,w65],[w0,w1,w2,w29,w108,w56],[w60,w0,w1,w2,w29,w56,w65],[w60,w0,w1,w2,w29,w56],[w90,w0,w1,w2,w65],[w91,w0,w1,w2,w56,w65],[w93,w0,w1,w2,w56,w65],[w0,w94,w1,w2,w56,w65],[w96,w0,w1,w2,w56,w65],[w0,w1,w2,w56,w65,w105],[w60,w0,w1,w2,w56,w65],[w0,w1,w2,w109,w29,w56],[w0,w1,w109,w29,w56],[w0,w1,w110,w29,w56],[w90,w0,w1,w2,w109,w56],[w90,w0,w1,w109,w56],[w90,w0,w1,w110,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 62) (nx := s34_x_5) (decHints s34_P 2056 [0x394b336878c034b3,0x2048d044a49c3687,0xd447b4a8d55424cc,0x2b4cc48da1bacca8,0x21e808a8080b80e4,0x2720063630028820,0xb0b33b3885151007,0xc2f0b00b0e00b3b0,0x3b0b000b0200240b,0x5a20020a4a1b43e0,0xe0aba1e0a0abaeb5,0x1636382b7870e8a0,0x71170cfb1e140b0b,0x882b80b12b2bc2b2,0x28822b21e82b80e1,0x2b912b636340b0b1,0x1722b270e12b11c9,0x412b2b1914150e12,0xd1f44a2b7557a2b4,0x2b1bb2be1fe1f114,0x2b87192b112b8701,0x12b2012b14141511,0x7557a2ba2b446b12,0xe81e3112c2b0e4dc,0x540e30b7e30e83b7,0xc545cdbcb4c4453c,0xfa87171880b85446,0x5887c0e0b63638b0,0xb8afc29dec217715,0x28b210e88b8a0e80,0xd360b638b0e0b281,0xc8b5bd9ec9a0d63a,0xb438872a26b725aa,0xb0e40b0b30b3cd0,0xb8b24b0b00b7c01e,0x8b41d0b3b40e0b20,0x77995593c40e5114,0x4a2b757754450d79,0xdd5f1ff1f111d1b5,0x89ed81508ec8cb8c,0x557b1b5511db9c15,0x55ac8b5205fc56c4,0x775a2b4422755722,0xb02f11fd5548b1b5,0xa0a2e00b3b0b3b2,0xb20022b2b1e02b0e,0xa3b0b0baa02b772,0xd2fab0f77a20020e,0xb8a0b0fa1e0a0e0,0x380a8072728200e8,0x215510e0a8800636,0xa80800e80b800277,0xea0e0a88001e0b08,0x1e0b80b80027721,0x2002a3be2fa00b0e,0xb0b81e00b3b000b0,0xba4b3e0b80b8c0f3,0xb9b20b0b03bd0f00,0xaa9ba2d3b1e0ba23,0xb3b2da0aa8a8aa0,0x23e0a0a2e00b3b,0x343037878003b32,0x6262002332021e3,0x400a46b43351510,0xe07b412f5542002,0xba17878407b41e04,0xf110e31b6360e3a3,0x2f0f1b26116e0f22,0x1b7878a3ba13a11b,0x321b21e31b0e3133,0x11b101f91b911b23,0x4aa13321621b260e,0xb1b19151a02f0b0b,0x2f1141b655641b11,0x36031b300f1b32f3,0xaa111b36391b311b,0x11b1510b0ba3d4a1,0x641b41b1b1211b20,0x7e81e31111f1b655,0xf540e30b7e30e83b,0x1f20f10f42f44521,0x78783b354430f543,0x436360e3d0f3b3b4,0xf4d21661550e341f,0xb3b3b43b3461f251,0x40e37852f873b789,0x40f23329b21e39b3,0x2545d9b571f94d94,0x1fa0e5336242a0f6,0x540f696699559112,0x1b656652d2b50ba4,0xf50f6d562f62f114,0x53972f315034d310,0xa55ab6b5520f60f1,0xd9b520561f51130f,0xb2ba422655622555,0x181f5566541b50b9,0xe04b0b4b0b1bd1f1,0x1b1b1e01b0e04042,0x4b0b401b661b2002,0xf66420020e040b4b,0x1f41e040e0f2f441,0xe30078783b3404,0xe040e30430626232,0xe33b300266215510,0x4b0b4b0b03430300,0x26621e40e043300,0xb1d404434344040,0x23e04042e04b0b4b,0xb5545a006b55a200,0x5255959001154001,0xe12595229270f05,0x1ea5101990e141a,0x2b20020011001e40,0x63630051b7878005,0x919150550550e050,0x2366387780e505b2,0x552909220200e15b,0x55e06d00f00ddbb,0xb1e90e80be85070f,0xe0507e93e00b550,0xe33e045541e91e35,0x5150e0507e90e307,0x1100636351007878,0xa120521591090e19,0x40400417878a0a00,0xe10102520e016363,0x141a1a0e12112021,0x400aa0e012102514,0x1b00787852b11994,0x9091212990063635,0xf1e5912212052059,0xe201553663877880,0x11f00fd2c2112100,0x2be11e05050e081f,0x440a55a0aa01e40e,0x1b45580f55045540,0xb6ba212b20a2b04a,0xdcdca55aa2ba2ba1,0x55a5aa90f2b2b82f,0x591f592f4557b1b,0xa55a2b1ba55ac8b5,0xb45aa1f551b8b1b5,0x51b82f3d3d41b4a6,0x1b1b4211b2041b05,0x544b1f1b455441b4,0x7d545a2fa55ab6b5,0x9b2b1b4555d9b505,0x54c1f5545541b52b,0x451b006b55a52b00,0x5050500e50e01b55,0x1b1b4a6b6ba5570f,0xa1f90f1e02102554,0xf05050e0c1fb1f00,0x40e0a178780aa080,0x102e10041636304,0x205221012211e01,0x5ba01a1e11ea1e41,0x45b40141e11e40aa,0xb1105b5b0101e104,0x3e01e13e91e40e15,0x90e19113e01e13e9,0x1e141a1e10111e,0x440e01ea0aa00101,0x120021e011001e40,0xe45b1101142e1a2e,0x401e40aa5ba01ea1,0x107e105b5b00445b,0xafe01e401]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 73 = s34_d_6.length := by decide +kernel
def s34_d_7 : List (List Nat) := [[w24,w0,w1,w2,w29,w56],[w18,w0,w1,w2,w29,w56],[w17,w0,w1,w2,w29,w56],[w30,w0,w1,w2,w29,w56],[w31,w0,w1,w2,w29,w56],[w1,w2,w29,w56,w99],[w66,w0,w1,w2,w29,w56],[w66,w1,w2,w29,w56],[w0,w11,w1,w2,w29,w56],[w12,w0,w1,w2,w29,w56],[w0,w33,w1,w2,w29,w56],[w34,w0,w1,w2,w29,w56],[w0,w2,w29,w56,w103],[w61,w0,w1,w2,w29,w56],[w61,w0,w2,w29,w56],[w0,w1,w45,w2,w29,w56],[w0,w1,w2,w29,w26,w56],[w55,w0,w1,w2,w29,w56],[w46,w0,w1,w2,w29,w56],[w0,w1,w2,w29,w56,w75],[w76,w0,w1,w2,w29,w56],[w0,w1,w2,w29,w56,w65],[w0,w1,w2,w56,w65],[w90,w0,w1,w2,w29,w56],[w90,w0,w1,w2,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 73) (nx := s34_x_6) (decHints s34_P 1385 [0xe390e34b0e3671e6,0x20e34b32310e34b0,0x782e782e782e74e6,0x1e4632e632e631e6,0x70e40c44ccfbebcc,0x8180e73868683878,0x5e720e8082810e8a,0x3e01e0b1e9787e78,0x86868387873e05e9,0xc82810e8a8180e73,0x783e782e78720e8b,0xb01e0b90b0b9785e,0xa00909a9a901c0e0,0x316161317170aabb,0xc1210e790e12c0e1,0x2e782e781e720e13,0x10b1e11e0b783e71,0xdc0e14c110b41e0b,0x7170e15c11dcdbcb,0xe86c38868668838,0xe8ec8280e790e87c,0xe0b786e716e78720,0xb9d1e0b10b550b11,0x8b0dad8ba15fc510,0xb3b03b4b05a1bd51,0xd0ac01e73e24b3b4,0x7221e73e21e71e2c,0x1d0e8386868380e2,0x727210e8a81890e8,0xe780e780e780e78,0xe27270e27780e78,0xa03e21e0b00b0b0,0x808dd80b80b87e2a,0xd0ba0ed0b0272a8a,0x37e2a0c0f03e20bf,0xb0b1e91e6738370e,0xe31e6363e04b0b4,0x1e620e3032310e34,0x70e33e05e9637e63,0xe340e31e6368373,0x1e63620e3d0f3231,0xb04b0b4b0b90b4b9,0xe633e6360ed0b3b4,0x42d4009094949635,0xb32e6738370e304,0x4b0b10b1e14b0b4b,0x12f0e36364ba0b3b,0xe322f3230e690e3,0x11633e632e631e62,0x3d01ff0f3d0e1e0f,0x373771e30e100f11,0xe321f0e363611f83,0x620e342f3230e690,0x50b14b0b4b0b1e63,0x4bfd0b3b4b0b10b5,0x1510f51636e632e6,0x30f519b31f20f9b4,0xb0b4b0b00b4b0541,0xe251f04d01e63e24,0xe36221e63e21e61,0xe361f0e30e283737,0x63626210e340e390,0xb0b4b0b00b4b032e,0xe630e630e6363e24,0x400e26260e26630,0x352f33b33b37e24,0x3b401c3b02624343,0x47e24040f03e249d,0x1e11e9718170e11e,0xe11e9613161313e0,0xe10121e19113e01,0x40e10111e92e1912,0xfc554c19a2b94a1b,0xaac2b072b85758a1,0xf55e0f1941b90c0f,0xd1b061b356534110,0xb92e199191040f44,0xd171f510e95b0905,0x92581f72f6d52055,0x93970f8997977998,0x990e180f39969669,0x4a1b420e9092990f,0x5511e93e015511e9,0x102e919199113e01,0x131817170e150105,0xf121e190f1131616,0x1e19aa91e420e192,0x1e194490aacda01a,0x9192e104451f4014,0xc8ceb0e191f11090,0xfad50fcb900950f8,0x9708070803e250,0x303e28c20f8cf0f9,0xe291e20909603060,0x98992200106d0108,0xe23969693989797,0xcfb29210e9a1f919,0xd60fdb1e960f9c9,0x1f9c01f1e93e260f,0x6e290e21e93e29c3,0xab55c10a2b04a1b4,0xb85758a3e2ab1bd5,0xf57b500f1041b072,0x1b3565343e27b130,0x1e291f10571f5016,0x1e2a2fb1f956d590,0xab7b7b0c14e27d21,0x3fabc1f3e20bbab0,0xb13f3e202d7b0ab0,0x3f033f01e27b23f7,0x131817170e17d224,0xe163f53f1e131616,0xaa01e4211e273f91,0x4403e211a1a0e10,0x5d0e13e2114140e1,0xa10e27d214e21101,0xf0193f83f14141a1,0xb3f04ab2f427d2a3,0x7e204b2f03e20a]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 25 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 25) (nx := s34_x_7) (decHints s34_P 46 [0x1c7bc70c7fb766eb,0x6cb64c23c2cbb727,0xd2ec7c6c6265c6db,0xcd22acbd20dadfc9,0x2eddd1d]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 0xc0c3000ac0c3000a
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s35_B s18_B s18_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,16,17,22,23,30,31],[0,2,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,24,25,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x8,0x10000,0x20000,0x400000,0x800000,0x40000000,0x80000000]
def s35_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x20fe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 0x1d3c55f01d3c55f0
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s36_B s15_B s15_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[4,5,6,7,8,10,12,14,18,19,20,21,24,26,27,28],[0,1,2,3,9,11,13,15,16,17,22,23,25,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x4000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x400000,0x800000,0x2000000,0x20000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6 : List (List Nat) := [[w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x1dfe0]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def stop_T : Nat := 0xf808f00f888800ee
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,32,36),(3,1,9),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff,7,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x3333333333333333,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],true) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,3,4],true) := mkSlice (w := 33) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,6,[0,3,4,5],true) := mkSlice (w := 6) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[1,3,4,5],true) := mkSlice (w := 5) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xf0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x333300003333,6,[0,2,3,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x555500005555,6,[1,2,3,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xf0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xcccccccc00000000,6,[0,2,3,4],true) := mkSlice (w := 34) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xffff0000ffff0000,5,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xf000f000f000f,5,[0,1,4,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x2222222222222222,5,[2,3,4,5],true) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x3030303030303030,5,[0,3,4,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x4444444444444444,5,[2,3,4,5],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x8888888888888888,5,[2,3,4,5],true) := mkSlice (w := 3) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xf000f000f000f0,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0x5050505050505050,5,[1,3,4,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xf0f00000f0f0,5,[0,1,3,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x55005500550055,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[0,1,3,5],false) := mkSlice (w := 20) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[0,2,3,5],false) := mkSlice (w := 18) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,4,[1,2,3,5],false) := mkSlice (w := 17) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xffff000000000000,4,[0,1,2,3],false) := mkSlice (w := 48) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xff000000ff,4,[0,1,2,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[0,1,3,4],true) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x33003300330033,4,[0,2,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf000f,4,[0,1,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x4040404040404040,4,[3,4,5],true) := mkSlice (w := 6) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x8080808080808080,4,[3,4,5],true) := mkSlice (w := 7) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xf000f0,4,[0,1,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x1111111100000000,4,[2,3,4],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x2222222200000000,4,[2,3,4],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x303000003030,4,[0,3,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x505000005050,4,[1,3,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x4444444400000000,4,[2,3,4],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x111100001111,4,[2,3,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x222200002222,4,[2,3,5],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x8888888800000000,4,[2,3,4],true) := mkSlice (w := 35) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x444400004444,4,[2,3,5],true) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xcccc000000000000,3,[0,2,3],false) := mkSlice (w := 50) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xaaaa000000000000,3,[1,2,3],false) := mkSlice (w := 49) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xc0c0c0c,3,[0,3,4],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0xc0c0c0c00000000,3,[0,3,4],true) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,3,[1,3,4],true) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0x3300000033,3,[0,2,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false),(0xffff0000ffff,7,[0,1,2,3,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xffffffff00000000,7,[0,1,2,3,4],true),(0x3333333333333333,7,[0,2,3,4,5],false),(0xcccccccccccccccc,7,[0,2,3,4,5],true),(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],true),(0xaaaaaaaa00000000,6,[1,2,3,4],true),(0xc0c0c0c0c0c0c0c0,6,[0,3,4,5],true),(0xa0a0a0a0a0a0a0a0,6,[1,3,4,5],true),(0xf0f0f0f,6,[0,1,3,4],false),(0x333300003333,6,[0,2,3,5],false),(0x555500005555,6,[1,2,3,5],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xcccccccc00000000,6,[0,2,3,4],true),(0xffff0000ffff0000,5,[0,1,2,3,5],false),(0xf000f000f000f,5,[0,1,4,5],false),(0x1111111111111111,5,[2,3,4,5],false),(0x2222222222222222,5,[2,3,4,5],true),(0x3030303030303030,5,[0,3,4,5],false),(0x4444444444444444,5,[2,3,4,5],true),(0x8888888888888888,5,[2,3,4,5],true),(0xf000f000f000f0,5,[0,1,4,5],false),(0x5050505050505050,5,[1,3,4,5],false),(0xf0f00000f0f0,5,[0,1,3,5],false),(0x55005500550055,4,[1,2,4,5],false),(0xf0f00000f0f00000,4,[0,1,3,5],false),(0xcccc0000cccc0000,4,[0,2,3,5],false),(0xaaaa0000aaaa0000,4,[1,2,3,5],false),(0xffff000000000000,4,[0,1,2,3],false),(0xff000000ff,4,[0,1,2,5],false),(0xf0f0f0f00000000,4,[0,1,3,4],true),(0x33003300330033,4,[0,2,4,5],false),(0xf000f,4,[0,1,4],false),(0x4040404040404040,4,[3,4,5],true),(0x8080808080808080,4,[3,4,5],true),(0xf000f0,4,[0,1,4],false),(0x1111111100000000,4,[2,3,4],true),(0x2222222200000000,4,[2,3,4],true),(0x303000003030,4,[0,3,5],false),(0x505000005050,4,[1,3,5],false),(0x4444444400000000,4,[2,3,4],true),(0x111100001111,4,[2,3,5],false),(0x222200002222,4,[2,3,5],true),(0x8888888800000000,4,[2,3,4],true),(0x444400004444,4,[2,3,5],true),(0xcccc000000000000,3,[0,2,3],false),(0xaaaa000000000000,3,[1,2,3],false),(0xc0c0c0c,3,[0,3,4],true),(0xc0c0c0c00000000,3,[0,3,4],true),(0xa0a0a0a00000000,3,[1,3,4],true),(0x3300000033,3,[0,2,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(0,[(0,0,1)]),(3,[(0,0,1)]),(4,[(1,2,3)]),(9,[(1,1,2)]),(16,[(1,1,2)]),(12,[(0,0,1)]),(4,[(3,2,3)]),(9,[(3,1,2)]),(16,[(3,1,2)]),(13,[(0,1,3)]),(46,[(1,0,2)]),(4,[(1,2,4)]),(9,[(1,1,3)]),(14,[(0,1,3)]),(16,[(1,1,3)]),(13,[(0,1,3),(3,2,3)]),(13,[(3,2,3)]),(0,[(1,0,1),(1,2,3)]),(0,[(2,2,3),(1,0,1)]),(0,[(0,0,2)]),(0,[(0,0,3),(1,0,2),(1,2,3)]),(0,[(1,0,2),(1,2,3)]),(0,[(2,0,2)]),(14,[(3,2,3),(0,1,3)]),(14,[(3,2,3)]),(0,[(0,0,3),(1,5,2)]),(3,[(0,0,3),(1,5,2)]),(0,[(0,0,3),(1,5,2),(3,2,4)]),(3,[(0,0,3),(1,0,4)]),(13,[(1,0,3),(0,1,3)]),(3,[(0,0,3),(1,2,3),(1,0,4)]),(39,[(1,1,2)]),(0,[(0,0,3),(1,2,3),(1,0,4)]),(11,[(1,1,2)]),(0,[(0,0,3)]),(12,[(0,0,3)]),(43,[(1,1,2)]),(3,[(0,0,3),(1,2,3)]),(12,[(1,2,3),(0,0,3)]),(0,[(0,0,3),(1,2,3)]),(0,[(2,0,3),(3,5,1)]),(3,[(2,0,3),(3,5,1)]),(3,[(2,0,3),(3,5,1),(1,2,3)]),(0,[(2,0,3),(3,5,1),(3,2,4)]),(0,[(2,0,3),(1,5,2)]),(9,[(3,2,3)]),(45,[(0,0,2)]),(0,[(2,0,3)]),(3,[(2,0,3)]),(12,[(2,0,3)]),(12,[(2,0,3),(1,2,3)]),(0,[(2,0,3),(1,2,3)]),(0,[(2,0,2),(1,5,4)]),(0,[(2,0,4)]),(3,[(1,2,3),(1,0,4)]),(0,[(0,1,2)]),(0,[(0,1,3),(1,1,2),(1,2,3)]),(0,[(1,1,2),(1,2,3)]),(0,[(2,1,2)]),(0,[(0,1,3),(1,5,2)]),(3,[(0,1,3),(1,5,2)]),(0,[(0,1,3),(1,5,2),(3,2,4)]),(3,[(0,1,3),(1,1,4)]),(3,[(0,1,3),(1,2,3),(1,1,4)]),(0,[(0,1,3),(1,2,3),(1,1,4)]),(10,[(1,1,2)]),(0,[(0,1,3)]),(12,[(0,1,3)]),(40,[(1,1,2)]),(3,[(0,1,3),(1,2,3)]),(12,[(1,2,3),(0,1,3)]),(0,[(0,1,3),(1,2,3)]),(0,[(2,1,3),(3,5,0)]),(3,[(2,1,3),(3,5,0)]),(3,[(2,1,3),(3,5,0),(1,2,3)]),(0,[(2,1,3),(3,5,0),(3,2,4)]),(0,[(2,1,3),(1,5,2)]),(16,[(3,2,3)]),(47,[(0,0,2)]),(0,[(2,1,3)]),(3,[(2,1,3)]),(12,[(2,1,3)]),(12,[(2,1,3),(1,2,3)]),(0,[(2,1,3),(1,2,3)]),(0,[(2,1,2),(1,5,4)]),(0,[(2,1,4)]),(3,[(1,2,3),(1,1,4)]),(12,[(1,2,3)]),(0,[(3,2,3),(1,5,4)]),(1,[(0,2,4),(1,3,4)]),(0,[(1,3,4)]),(14,[(0,1,3),(1,2,3)]),(13,[(0,1,3),(1,2,3)]),(4,[(3,2,4),(1,5,3)]),(4,[(3,2,4)]),(9,[(3,1,3)]),(16,[(3,1,3)]),(0,[(1,2,3)]),(4,[(0,3,4)]),(0,[(2,2,4)]),(0,[(2,3,4)]),(0,[(0,2,3)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,2,3),(3,5,1)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(1,3,4),(2,5,2)]),(13,[(1,2,3)]),(14,[(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,19,23,27,31,32,33,34,35,44,45,46,47,51,59,60,61,62,63],[0,4,8,9,10,11,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,36,37,38,39,40,41,42,43,48,49,50,52,53,54,55,56,57,58])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x80000,0x800000,0x8000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x8000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [0x1,0x10,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 164 164 1099511627775 24 40 1099511627776 (ofL [1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[9,12,18,4,2,1,31,35,10,6,13,5,39,16,8,7],[3,14,28,48,17,49,11,63,29,0,21,27,30,26,25,36],[41,67,32,42,19,20,141,24,22,69,23,37,15,100,77,33],[132,34,70,45,40,66,47,99,65,52,43,68,46,89,121,50],[143,60,61,57,71,96,128,56,103,135,104,136,131,151,169,180],[51,168,62,59,173,170,171,179,58,55,166,167,172,174,181,200],[201,206,44,164,187,194,199,203,207,211,78,102,134,38,85,175],[184,188,191,195,196,197,202,212,219,224,225,226,145,278,165,87],[176,183,185,186,192,198,204,210,218,220,221,222,161,232,64,241],[242,251,279,300,189,190,193,205,213,215,216,223,228,146,178,209],[235,240,244,245,247,250,252,260,277,280,285,298,315,144,91,53],[119,123,214,217,229,231,177,208,234,238,239,243,246,249,257,258],[259,267,268,272,273,275,276,281,282,286,287,288,289,290,291,295],[296,297,306,307,311,316,148,348,83,182,230,80,95,227,233,236],[114,255,127,256,261,262,263,266,269,271,274,283,284,292,293,294],[299,302,308,309,310,312,313,314,320,330,339,340,341,342,344,355],[79,93,105,113,125,137,82,116,237,248,253]]
def stop_d_4 : List (List Nat) := [[w111,w112,w113,w1,w114],[w115,w0,w116,w114,w65],[w0,w116,w114,w117,w65],[w118,w112,w0,w116,w119],[w120,w112,w0,w116,w114],[w121,w112,w0,w122,w114],[w115,w123,w1,w114,w65],[w123,w1,w114,w117,w65],[w118,w112,w123,w1,w119],[w120,w112,w123,w1,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0x8bab]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 10 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w120,w124,w0,w1,w114,w56],[w111,w1,w114,w125,w29,w56],[w111,w113,w1,w114,w126,w56],[w111,w127,w113,w1,w114,w56],[w128,w113,w1,w114,w29,w129],[w111,w113,w1,w114,w29,w130],[w112,w113,w1,w114,w29,w129],[w111,w113,w1,w114,w29,w65],[w111,w113,w1,w114,w65],[w120,w0,w116,w114,w126,w56],[w120,w127,w0,w116,w114,w56],[w128,w0,w116,w114,w29,w119],[w120,w0,w116,w114,w29,w130],[w0,w116,w131,w114,w65,w119],[w118,w0,w116,w114,w65,w119],[w112,w0,w116,w114,w29,w119],[w120,w0,w116,w114,w29,w65],[w120,w0,w116,w114,w65],[w115,w0,w116,w2,w65,w119],[w0,w116,w2,w117,w65,w119],[w120,w0,w116,w114,w2,w65],[w111,w0,w1,w132,w126,w56],[w0,w1,w114,w29,w133,w56],[w134,w128,w0,w1,w114,w29],[w128,w135,w1,w114,w29,w129],[w111,w135,w1,w114,w29,w130],[w0,w1,w114,w29,w133,w130],[w136,w128,w0,w1,w114,w29],[w0,w1,w114,w29,w137,w130],[w111,w112,w0,w1,w114,w56],[w134,w112,w0,w1,w114,w29],[w120,w138,w0,w1,w114,w56],[w121,w0,w114,w139,w29,w56],[w121,w0,w122,w114,w126,w56],[w121,w127,w0,w122,w114,w56],[w128,w0,w122,w114,w29,w140],[w121,w0,w122,w114,w29,w130],[w112,w0,w122,w114,w29,w140],[w121,w0,w122,w114,w29,w65],[w121,w0,w122,w114,w65],[w120,w123,w1,w114,w126,w56],[w120,w127,w123,w1,w114,w56],[w128,w123,w1,w114,w29,w119],[w120,w123,w1,w114,w29,w130],[w123,w1,w131,w114,w65,w119],[w118,w123,w1,w114,w65,w119],[w112,w123,w1,w114,w29,w119],[w120,w123,w1,w114,w29,w65],[w120,w123,w1,w114,w65],[w115,w123,w1,w2,w65,w119],[w123,w1,w2,w117,w65,w119],[w120,w123,w1,w114,w2,w65],[w121,w0,w1,w141,w126,w56],[w0,w1,w114,w29,w142,w56],[w143,w128,w0,w1,w114,w29],[w128,w0,w144,w114,w29,w140],[w121,w0,w144,w114,w29,w130],[w0,w1,w114,w29,w142,w130],[w145,w128,w0,w1,w114,w29],[w0,w1,w114,w29,w146,w130],[w121,w112,w0,w1,w114,w56],[w143,w112,w0,w1,w114,w29],[w147,w0,w1,w148,w126,w56],[w128,w149,w0,w1,w29,w130],[w128,w0,w150,w114,w29,w119],[w120,w0,w150,w114,w29,w130],[w128,w151,w1,w114,w29,w119],[w120,w151,w1,w114,w29,w130],[w147,w112,w0,w1,w114,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 83 [0x450dfab8c0e6ab3d,0x8b6ab3dab8b8b82f,0xf5ca0f0e682f633f,0xdab61fa0f5ca0fa0,0x6a0fa0f61f6ec8b3,0x5c0e68bec8c0682f,0xab8bab31f570df8b,0xe631f668bec8b33f,0xf5cb0fb0f5cb0f0,0x91f6ec8b3dab91fb,0x665c8631f6b0fb0f,0x7b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 69 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w1,w114,w29,w152,w130,w119],[w124,w0,w1,w114,w29,w56,w119],[w120,w0,w1,w114,w29,w153,w56],[w120,w0,w1,w114,w153,w56],[w1,w114,w125,w29,w56,w129],[w113,w1,w114,w29,w126,w56,w129],[w127,w113,w1,w114,w29,w56,w129],[w113,w1,w114,w29,w130,w129],[w113,w1,w114,w29,w65,w129],[w111,w113,w1,w114,w29,w56],[w111,w113,w1,w2,w29,w65,w119],[w111,w113,w1,w2,w65,w119],[w154,w0,w1,w114,w29,w56,w119],[w128,w113,w0,w1,w114,w29,w119],[w112,w113,w0,w1,w114,w29,w119],[w120,w113,w0,w1,w114,w29,w65],[w120,w113,w0,w1,w114,w65],[w0,w155,w1,w114,w29,w56],[w55,w156,w0,w1,w2,w65,w119],[w157,w1,w2,w29,w65,w119],[w0,w116,w114,w29,w126,w56,w119],[w127,w0,w116,w114,w29,w56,w119],[w0,w116,w114,w29,w130,w119],[w0,w116,w114,w29,w65,w119],[w120,w0,w116,w114,w29,w56],[w0,w116,w45,w2,w65,w119],[w55,w0,w116,w2,w29,w65,w119],[w55,w0,w116,w2,w65,w119],[w0,w116,w114,w2,w29,w65,w119],[w158,w0,w116,w29,w65,w119],[w0,w116,w2,w159,w65,w119],[w120,w0,w116,w2,w29,w65,w119],[w120,w0,w116,w2,w65,w119],[w0,w116,w2,w29,w160,w119],[w161,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w29,w162,w130,w119],[w120,w0,w1,w114,w29,w162,w56],[w0,w1,w163,w29,w130,w119],[w164,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w163,w29,w65,w119],[w66,w128,w0,w1,w114,w29,w119],[w66,w112,w0,w1,w114,w29,w119],[w66,w120,w0,w1,w114,w29,w65],[w66,w120,w0,w1,w114,w65],[w111,w165,w1,w114,w29,w56],[w111,w166,w0,w114,w29,w56],[w111,w0,w1,w114,w126,w56],[w134,w0,w1,w114,w29,w126,w56],[w111,w127,w0,w1,w114,w56],[w134,w127,w0,w1,w114,w29,w56],[w128,w0,w1,w114,w29,w56,w129],[w111,w0,w1,w114,w29,w56,w130],[w134,w0,w1,w114,w29,w130],[w135,w1,w114,w29,w130,w129],[w128,w0,w1,w114,w29,w130,w129],[w111,w0,w1,w114,w29,w130],[w136,w0,w1,w114,w29,w130],[w111,w167,w0,w1,w114,w29],[w112,w0,w1,w114,w29,w56,w129],[w111,w0,w1,w114,w29,w56,w65],[w111,w0,w1,w114,w56,w65],[w134,w0,w1,w114,w29,w65],[w168,w0,w1,w114,w29,w56],[w0,w1,w114,w29,w56,w169],[w90,w111,w0,w1,w114,w56],[w111,w0,w1,w114,w132,w29,w56],[w170,w111,w0,w1,w114,w29,w56],[w111,w0,w1,w114,w29,w56,w171],[w0,w1,w114,w29,w56,w171],[w168,w111,w0,w1,w114,w29,w56],[w0,w172,w114,w29,w56,w65],[w0,w1,w114,w29,w173,w65],[w0,w1,w114,w29,w174,w130,w119],[w138,w0,w1,w114,w29,w56,w119],[w120,w0,w1,w114,w29,w175,w56],[w120,w0,w1,w114,w175,w56],[w0,w114,w139,w29,w56,w140],[w0,w122,w114,w29,w126,w56,w140],[w127,w0,w122,w114,w29,w56,w140],[w0,w122,w114,w29,w130,w140]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 69) (nx := stop_x_5) (decHints stop_P 989 [0x13ab82fabeb33c16,0xab1bfd1bab331bab,0xc0e1bfd22ecab82f,0xc8c6cab8c3c3c4c4,0xb3c3c0abab00e3c6,0x6f1fab1b34f1b6ca,0x8b02f3c08c63c08c,0xcf8b6ab6ab6cab8b,0xf661f668c68c8b6b,0xab6cab8b8b7b7b31,0x50df8b6d9f8b6ab6,0x68c68ca1f6450df4,0xb1b7b7b12f6b1f0e,0xb7b7b003c3c4c4c1,0x1bfd000e1b34f1b1,0xb1f3d31f02ff1f0e,0xe1c8db1f3d612f6,0x2135b5b6612f644f,0xdf37fa1fab2c61f,0xbecab3dab2ababc5,0xbabecababec663da,0xa50df663dab8b8ba,0xb1bab00c50dfabec,0xbfd11333c3c881ba,0x1cdb5c4ecabecab1,0x91f666b6b7b67b7b,0xb22ffb65c6fb65c6,0x65c8b6cb8bab66ca,0x7b7b54f643f67b7b,0xf8b6cb8bab66cab,0xe65c7b7bc1f6a0fa,0xd0d7b7b32f641f0,0x9d7b7b66fbfb4c4c,0xc54f22f91f1bfd1b,0xc7b0cec632f641fe,0xe0c7ba0fe9f0c7b0,0xa0f7b7b64fa0faa0,0x9ba0f0cadb6b1c7b,0x7b53f7ba0fa0f47f,0x66a0f0c667b5c60e,0xfa0f0c41f60c60c,0xe632f653f0c0caaa,0x8b8b1316eb3aa7b2,0x8b62d8bab0e66cab,0xb7bd0f617b615b5b,0x22cb6c135bfb85b7,0xff0f8cc1f243ff0f,0xe6f0f60241f2df0,0x226f0f32f8b0e6ab,0x633f8b663dab8b8b,0xd003c3c4c4c11f0f,0x3d1b71b001b1b3d3,0x11b1b73d1e71b0e7,0xb1b1b2d2d2b2b771,0x79d1b70d771b72b2,0xfd1f33774f72d1e,0x1b0e780ff1f00778,0xc7b3c2dd1f1661e7,0x1f66771b7004d4d8,0xd1e770f02f7770f7,0x84f318c7b71f17b2,0xd31f3c0e7b92f61f,0x7b0e17b1e63d01ba,0xb6c6c0e7b00f8b7b,0xb8b37b7b37b2d7b7,0xb2d8b7b007b6cab8,0x8b8b92f7b7b8c7b1,0x6bcf8b6ab6ab6cab,0x95f663f668c68c8b,0x1173f63fa5f67b7b,0xd00f7b7b66778b8b,0xf0e7ad95f7ab77a,0xb7b0e17b663d0e70,0x4f6c6c0e7b00f8b7,0xb7b8cab8b8c0e7b9,0x8c7b8bd0f8b7b8c7,0x40f113d3d73f7b7b,0x3d70e3d4d4d7740f,0x772d1e7ed772d3d7,0x60dfa1f3c318c03c,0xb1f7b37ba2fb5f6c,0xab8b8b333d66701b,0x8b6000e612f6ab3d,0x6b5f63d661b68b2d,0xb8b330e7b6c1e7b6,0x2d8b07b007b6cab8,0xca2f7bf0ff0f7b1b,0xb0e87b7b0e07b7b8,0xb8b7b7bcd7b3c3c7,0xb8b2d8b7b7b3dab8,0xe6778b8b3d7b7,0xb33763c3c7688776,0xb1b1e60e062d67b7,0x67766778b8b0e671,0x77b3c4d7374f3c77,0xe7b3dab8b8b6360,0x7b3d7b882d8b7b00,0xb1b07b7b333d7b8c,0x4c8bab777bcd1b2,0x789d89d8b8b7704c,0x1e78b78b1e71711e,0x7b7b77b2c7b1e700,0x3f8beb3fb16007b7,0xb1b9d331b8b138b8,0x9d22ec8b83f8b1b8,0x5cfbfb1b1b4c4c1b,0xb8b80efbcb5ccb8b,0xb93f1bcb8bfbfb88,0x85c6fb85c6a3f8b1,0xb6ccfab8baba4ffb,0x5c65c68b68bcb8ba,0x7b7b42f6b2f66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w0,w122,w114,w29,w65,w140],[w121,w0,w122,w114,w29,w56],[w121,w0,w122,w2,w29,w65,w119],[w121,w0,w122,w2,w65,w119],[w176,w0,w1,w114,w29,w56,w119],[w128,w0,w122,w1,w114,w29,w119],[w112,w0,w122,w1,w114,w29,w119],[w120,w0,w122,w1,w114,w29,w65],[w120,w0,w122,w1,w114,w65],[w0,w1,w177,w114,w29,w56],[w55,w178,w0,w1,w2,w65,w119],[w179,w0,w2,w29,w65,w119],[w123,w1,w114,w29,w126,w56,w119],[w127,w123,w1,w114,w29,w56,w119],[w123,w1,w114,w29,w130,w119],[w123,w1,w114,w29,w65,w119],[w120,w123,w1,w114,w29,w56],[w123,w1,w45,w2,w65,w119],[w55,w123,w1,w2,w29,w65,w119],[w55,w123,w1,w2,w65,w119],[w123,w1,w114,w2,w29,w65,w119],[w158,w123,w1,w29,w65,w119],[w123,w1,w2,w159,w65,w119],[w120,w123,w1,w2,w29,w65,w119],[w120,w123,w1,w2,w65,w119],[w123,w1,w2,w29,w160,w119],[w180,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w29,w181,w130,w119],[w120,w0,w1,w114,w29,w181,w56],[w0,w1,w182,w29,w130,w119],[w183,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w182,w29,w65,w119],[w61,w128,w0,w1,w114,w29,w119],[w61,w112,w0,w1,w114,w29,w119],[w61,w120,w0,w1,w114,w29,w65],[w61,w120,w0,w1,w114,w65],[w121,w165,w1,w114,w29,w56],[w121,w166,w0,w114,w29,w56],[w121,w0,w1,w114,w126,w56],[w143,w0,w1,w114,w29,w126,w56],[w121,w127,w0,w1,w114,w56],[w143,w127,w0,w1,w114,w29,w56],[w128,w0,w1,w114,w29,w56,w140],[w121,w0,w1,w114,w29,w56,w130],[w143,w0,w1,w114,w29,w130],[w0,w144,w114,w29,w130,w140],[w128,w0,w1,w114,w29,w130,w140],[w121,w0,w1,w114,w29,w130],[w145,w0,w1,w114,w29,w130],[w121,w167,w0,w1,w114,w29],[w112,w0,w1,w114,w29,w56,w140],[w121,w0,w1,w114,w29,w56,w65],[w121,w0,w1,w114,w56,w65],[w143,w0,w1,w114,w29,w65],[w184,w0,w1,w114,w29,w56],[w0,w1,w114,w29,w56,w185],[w90,w121,w0,w1,w114,w56],[w121,w0,w1,w114,w141,w29,w56],[w186,w121,w0,w1,w114,w29,w56],[w121,w0,w1,w114,w29,w56,w187],[w0,w1,w114,w29,w56,w187],[w184,w121,w0,w1,w114,w29,w56],[w188,w1,w114,w29,w56,w65],[w0,w1,w114,w29,w189,w65],[w165,w1,w114,w29,w56,w65,w190],[w147,w165,w1,w114,w29,w56],[w166,w0,w114,w29,w56,w65,w190],[w147,w166,w0,w114,w29,w56],[w147,w0,w1,w114,w126,w56],[w147,w127,w0,w1,w114,w56],[w128,w167,w0,w1,w29,w130,w119],[w167,w0,w1,w29,w130,w191],[w112,w0,w1,w29,w130,w119],[w128,w0,w1,w114,w29,w130,w192],[w128,w0,w1,w114,w29,w56,w192],[w128,w0,w1,w114,w29,w56,w193],[w128,w135,w0,w1,w114,w29,w119],[w0,w150,w114,w29,w130,w119],[w0,w1,w114,w29,w194,w130,w119],[w195,w128,w0,w1,w114,w29,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 69) (nx := stop_x_5) (decHints stop_P 946 [0xcb8bab633fab8bab,0x570df570df68b68b,0x6b3f0e65c65c52f6,0xb1b1b0d0d7b7bc2f,0xb9d4c4c7b7b88fbf,0x3f880e1b93f4c4c1,0xc2f6b3fec42fa4fa,0x657f0edbbdb3fec6,0xcb2f2135b5b66c2f,0x8bc70df67f52f8b2,0xcec8bec8bec8b28b,0x663da70dfab8b8be,0xdf8b66ec0e8bec8b,0xb1b8b881b9d00c70,0xbec8b1133fbfb1b8,0xb67b7bdbdb48cec8,0xc6fb65c6b4f66aa7,0x8bab66cabc5ffb65,0x62f67b7b65c8b6cb,0xbab66cab7b7bd2f6,0xc4f6b0fb0f8b6cb8,0xc3f6e2f0e65c7b7b,0xfbfb4c4c1b1b7b7b,0x4f1bfd1b9d7b7b66,0xc3f6e2fecd2fc5fb,0xd5f0c7b0c7b0cec6,0x7fb0faa0e0c7bb0f,0xdb6b1c7bb0f7b7b7,0xfb0f47f9bb0f0ca,0x67b5c60e7be5f7bb,0x2f60c60c66b0f0c6,0xf0c0caab0fb0f0ce,0xeb3aa7b2e6c3f6e5,0xbab65dab8bab1316,0x7b615b5b8b0e6cb8,0x5b5b3c07b7be0f61,0xf262f01f22cb6c13,0x2e2f5d01f01f5cc4,0xb6c3fab2e601f62b,0x33fab8bab22601f8,0x114c4c01f0e6ec8b,0xc7004c4c5d5d0077,0x75d1e74c1b74c774,0xecec88fbfb0d0d11,0xe7ec1b71b884c4c,0xf337f5f7ec1e74c,0xa3f88774c0e780f8,0xfb5d180f661e7d1f,0x677884c74d4d5c7b,0x71fa4f1e770f70f6,0x315c7b170f7b5d77,0xffb0e7bd4fb2f87f,0xb7b1e6ec81b00f42,0xcb7b7b0e10e7bada,0x37b7b37b5d7b7bcb,0xcb8b7b4c5dab8bab,0xbd4f7b7b5c7b887b,0xbcb8bab6ccfab8ba,0x6d3f665c65c68b68,0x5fd3ff4f67b7be4f,0xd7b7b667711abab0,0xe4f78b77ad0e7ada,0xadab7b66ec0e700f,0xfcbcb7b7b0e10e7b,0xbe0fab8b5c0e7b06,0xc7b5c7b7b5c8b7ba,0xededecec05f7b7b5,0x7ec70eec4d4d7711,0xe740f775d0e75dec,0xdf52ffb315c8fb0,0x3f7b37bf3fe3f6c8,0xb8bab33ec66781bb,0x68bec8b64c6ab5da,0xe3f6ec66880e6c2f,0xab330e7bcb1e7b66,0x7bcb8b7b4c5dab8b,0xf3f7b01f01f87b88,0xe87b7b0e07b7b5c,0xab7b7bcd7bfbfb7b,0x7bec8b7bab5dab8b,0xe67700778babec0e,0x7b3376fbfb766880,0xe864c4c0e65d67b,0x70e61e78bab0e676,0x877bfb4d73f5ffb7,0xc8b005dab8bab636,0xc7bec7b7b880e7be,0xb84c07b7b33ec7b5,0x4c04c8bab777bcd1,0x1e781b81b8b8b770,0x883e78b78b1e7171,0x7b77b7b77b2c7b77,0x774c4c1b1b173d88,0x17ec73d3e7001100,0x112b2b770d0d1b1b,0x33704f7ec3e72b2b,0xb7b774d4d7b7b5e7,0x611250f2712c3e77,0x7b7b61176767677b,0x761177b15b5b2bc6,0xf77b7bbc60e26276,0x66cab63f216cc115,0x7b7b65c8b6cb8bab,0x6f167b7b97f616f6,0x1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w128,w0,w144,w1,w114,w29,w119],[w151,w1,w114,w29,w130,w119],[w0,w1,w114,w29,w196,w130,w119],[w197,w128,w0,w1,w114,w29,w119],[w128,w0,w1,w114,w29,w130,w193],[w0,w1,w114,w198,w56,w191],[w0,w1,w114,w29,w198,w56,w190],[w0,w1,w114,w198,w56,w190],[w167,w0,w1,w114,w29,w65,w190],[w147,w167,w0,w1,w114,w29],[w167,w0,w1,w114,w198,w191],[w167,w0,w1,w114,w29,w198,w190],[w167,w0,w1,w114,w198,w190],[w112,w0,w1,w114,w29,w56,w190],[w112,w0,w1,w114,w29,w56,w192],[w0,w1,w114,w29,w199,w65],[w147,w0,w1,w114,w29,w56,w65],[w147,w0,w1,w114,w56,w65],[w200,w1,w114,w29,w56,w65],[w0,w201,w114,w29,w56,w65],[w0,w1,w114,w202,w56,w65],[w203,w0,w1,w114,w29,w56,w65],[w204,w1,w114,w29,w56,w65],[w0,w205,w114,w29,w56,w65],[w90,w147,w0,w1,w114,w56],[w206,w0,w1,w114,w29,w199],[w147,w0,w1,w114,w29,w56,w199],[w147,w0,w1,w114,w148,w29,w56],[w207,w147,w0,w1,w114,w29,w56],[w147,w0,w1,w114,w29,w56,w130],[w147,w0,w1,w114,w29,w130],[w208,w0,w1,w2,w29,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 69) (nx := stop_x_5) (decHints stop_P 379 [0x6cb8bab66cabd3f2,0x7f6f9f67b7b65c8b,0x50f221f9f167b7ba,0x5d26f50f2272d14f,0x7bc717bc12270e27,0xf50fbcbc714dec1e,0x26f50fbcbc2d2d14,0x7bc390df0ebc5d5d,0x40feded0e1eccc4e,0xec7ec4d4d2c2c40f,0xf26f50f14f50f4e7,0x72d220e7bc70e250,0xec7717bc17275d22,0x50f26f50f14f50f1,0xcbc2d2dbcbc2e7bc,0xbc77390dfbc5d5db,0x312c725f7bbceb4d,0x2c7b3e725f7bbceb,0x137b117b77b7b77b,0x7bab3dab3377b7b7,0x5f7bec7b7b8bec8b,0x7b0ab7bab777b7b2,0x70d7b7b1b7b8b770,0xb70e7b7717b177b7,0xd7b7b4c7bab770e7,0xb7787b88b7b8b770,0xe7b70e7b7717b177,0x77b7b8b777bab770,0xbcccc2c7b7b117b7,0xab7bab770e7bbce,0xd7b7b9d7b8b7707b,0xe7b7717b177b770,0xb7b4c7bab770e7b7,0x787b88b7b8b770d7,0xb70e7b7717b177b7,0xe7b71e7b890df1e7,0x3e77b7b0e77b1e70,0x4f2c77b37b172c2c,0x7beceb0e12c4d730,0xb7b2c78b8babab1e,0x7b7bec4e7117]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 192 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w209,w24,w2,w29,w56,w119],[w24,w0,w1,w114,w29,w126,w56,w119],[w127,w24,w0,w1,w114,w29,w56,w119],[w24,w0,w1,w114,w29,w130,w119],[w120,w24,w0,w1,w114,w29,w56],[w210,w0,w1,w2,w29,w65,w119],[w113,w1,w2,w29,w211,w65,w119],[w212,w0,w1,w2,w29,w65,w119],[w0,w1,w114,w213,w29,w56,w119],[w31,w0,w1,w114,w29,w130,w119],[w31,w120,w0,w1,w114,w29,w56],[w0,w1,w114,w29,w153,w56,w119],[w0,w1,w2,w159,w153,w56,w119],[w120,w0,w1,w2,w29,w153,w56,w119],[w120,w0,w1,w2,w153,w56,w119],[w113,w1,w114,w29,w56,w129],[w113,w1,w2,w29,w65,w119,w129],[w111,w113,w1,w2,w29,w56,w119],[w0,w1,w114,w125,w29,w56,w119],[w113,w0,w1,w114,w29,w126,w56,w119],[w127,w113,w0,w1,w114,w29,w56,w119],[w113,w0,w1,w114,w29,w130,w119],[w113,w0,w1,w114,w29,w65,w119],[w120,w113,w0,w1,w114,w29,w56],[w156,w0,w1,w2,w29,w65,w119],[w113,w1,w2,w29,w65,w214,w119],[w113,w0,w1,w2,w159,w65,w119],[w120,w113,w0,w1,w2,w29,w65,w119],[w120,w113,w0,w1,w2,w65,w119],[w0,w1,w2,w29,w215,w56,w119],[w113,w0,w1,w2,w29,w160,w119],[w0,w155,w1,w2,w29,w56,w119],[w0,w116,w114,w29,w56,w119],[w0,w116,w2,w29,w65,w119],[w0,w116,w2,w159,w29,w56,w119],[w120,w0,w116,w2,w29,w56,w119],[w0,w1,w114,w29,w162,w56,w119],[w120,w0,w1,w2,w29,w162,w56,w119],[w0,w1,w114,w163,w29,w56,w119],[w66,w0,w1,w114,w29,w126,w56,w119],[w66,w127,w0,w1,w114,w29,w56,w119],[w66,w0,w1,w114,w29,w130,w119],[w66,w0,w1,w114,w29,w65,w119],[w66,w120,w0,w1,w114,w29,w56],[w66,w216,w1,w2,w29,w65,w119],[w66,w0,w1,w2,w159,w65,w119],[w66,w120,w0,w1,w2,w29,w65,w119],[w66,w120,w0,w1,w2,w65,w119],[w66,w0,w1,w2,w29,w160,w119],[w165,w1,w114,w29,w56,w129],[w166,w0,w114,w29,w56,w129],[w0,w1,w114,w29,w126,w56,w129],[w127,w0,w1,w114,w29,w56,w129],[w0,w1,w114,w29,w56,w130,w129],[w0,w1,w114,w29,w130,w129],[w167,w0,w1,w114,w29,w129],[w0,w1,w114,w29,w56,w65,w129],[w90,w0,w1,w114,w29,w56,w129],[w111,w0,w1,w114,w29,w56],[w134,w0,w1,w114,w29,w56],[w0,w1,w217,w29,w56,w65,w119],[w111,w0,w1,w2,w29,w56,w65,w119],[w111,w0,w1,w2,w56,w65,w119],[w134,w0,w1,w2,w29,w65,w119],[w0,w1,w2,w29,w56,w218,w119],[w168,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w169,w119],[w90,w111,w0,w1,w2,w56,w119],[w111,w0,w1,w2,w29,w56,w171,w119],[w0,w1,w2,w29,w56,w171,w119],[w168,w111,w0,w1,w2,w29,w56,w119],[w0,w172,w114,w29,w56],[w0,w172,w2,w29,w56,w65,w119],[w0,w1,w114,w29,w219,w56],[w0,w1,w114,w29,w56,w173],[w0,w1,w2,w29,w173,w65,w119],[w220,w0,w1,w114,w29,w56,w65],[w0,w122,w2,w29,w44,w65,w119],[w221,w0,w1,w2,w29,w65,w119],[w0,w1,w114,w222,w29,w56,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 192) (nx := stop_x_6) (decHints stop_P 2869 [0x2f9c9c0e91e83e9c,0xf8e9c1e83e00e9c7,0x72f0c3e05e81e072,0xf2fb0d27e072f0c,0xffb8d1f3c080f1c,0x83c0fb20d28081f8,0xf71f70f160f80fb,0x1f5babab8b8b81f7,0x6cb2cb35f25be1fe,0x1181f6dd6cb135f6,0xe1fe1fab8bad8bab,0xf8b35f8b8b6c35f,0xb35fe1fe1f81f8b0,0x81fabadabcbababc,0xf15ccb81f35f1e5c,0xb1e01b10d10d0d10,0x1fec00881b0e82b1,0xf211b10f10e02b8,0xe010f1b10f1b21b1,0xb2b1b01b01b002b0,0xec1e81f1b2b1b2b1,0x9b9b45a6b55aa5ec,0x3b6ba6b0ea449944,0x6887b7b9b99a9b3b,0x46b1c6b9b0e6aa7b,0xc0cdb1c6b0c6b46b,0xc1e6bababa40df0,0xb50c1c3b6b6b3bab,0x6b6b5aa9b9ba56b9,0xb6bdb6beb53b3b55,0x6b6b7b67b0c9b3b3,0xb21b23c221b1b60c,0xb70f1b225b225b25,0x3c274c8fb8fb2271,0xc662c5b005b3c2e2,0x22ebeb3c0e31beb2,0x25bcb8b8bcb2271b,0xad182f666c2ab5b2,0xab0e2ad6c1176dd6,0xc27ad227adad6c22,0xe00e3007ad22728,0x12211b2b2b1b02,0xb74c71e0ec1b3d1b,0xe022001b73d00bbb,0xb23d1e21b0e201b0,0xd1b1b03c00e3c1ba,0xaf4c4c8fb8fb1bf,0xcbab34f5bab5b0af,0xbf1f1b1b2c2c1e3c,0xab0e31b1022002f1,0xb0af0c4b4bab1b11,0x3441b0c550c0c1b1,0x310cf1f51354b1c3,0x350af0af4b1bab4b,0xf1b150df0c0c1e53,0x3c30c30c441b1b02,0x1f1b3c1b4c3c4c1b,0x1b3c1b3c1b1b3c6,0xc1b1bfd4c1b01b1e,0x4c661b4c1b4c1b4,0xa1fbcf31fbcf4c2e,0xc03c06c8c6b1f68c,0x91f2e06c8c612f68,0xc6b1c6b1c6b6c2e0,0x12f60e650dfdbdb1,0x1c1c666b6b1c1c66,0x6b6b9b9b43f1c22f,0x9b9b3b3bdcdc1c1c,0x3b3b1c1cacac4b4b,0xc22f0091f0bbacac,0x3c1b1b008d1c43f1,0x5bab5b3c1b1b3cab,0x1bab1b1bab5b1b3c,0x8fb1bfd1b1b61f1e,0xbab2c3c3c4c4c8fb,0x254fab23c3ccb2cc,0xe31beb0ab0e5bab0,0x20f1bcbabebeb3c0,0xc01c0f23cab2ab1b,0xb2bb02cab20f31f3,0xfbb02cab3c03c2a,0x8b8bcb6620fa1f16,0x2cbab25bcbab5bab,0xb11ab6dd6ab1abab,0xb06606cab6cab8b8,0xbabcb20fab6b1f6a,0xb20fabb7fab1e2cc,0xb22cbababcb662ca,0x6cab6cab8b8b1ea,0x50dfab612f6ab066,0xfab37f37fcbabcba,0xfabc1fabab1e2c36,0x132f1b20f1abab41,0xbb4c4c1b1e01b11b,0xb2b1b01babab00bb,0xf1f1b211b20f11b2,0xb01b0e0221b1b02f,0x20f1bfd01b001b01,0xecab41fabc1fec0e,0x1e50ea1ca446b9b4,0x1c6b6b9b6b6b1caa,0xc55ababe9f7caa6b,0xf9b6b9b6bdb6bab7,0xe6b7b67b7bdb9b64,0x6d0e0c69b6b6b662,0xc60c60e0c8b7c0c,0xb0c7c0cabab37f0c,0x1ff2fab46b1c51ca,0xf37ff2fab7dab0cc,0xeab7d660c0c5537,0x1fabc50df1e68b8b,0xb44b44b7c7cabab4,0xb1beb5beb5b90b90,0xb9b1551544554541,0x11c0c441d1d1c0c9,0xc3b9b9b3b0e0cdb1,0xb4b3b4b55abab0c1,0xbeb5b0b990b1b1c3,0xf4554511553355be,0xb7d1c1b1b32f1b20,0xb3c9d1b3cfb3c4cf,0x3c63c1b3c1b3c1b1,0xcfb1b1b3c1b63c1b,0xcfb4cfb4c1bfbfd4,0xcfb4c6fb4cfb6fb4,0xc74f1af53f1af4c4,0x5c0efbcb5c684f65,0xb61b61bcb5c692f6,0xb1eacb661b6663f1,0xa5f7b95f0cdeade6,0x94f7b9b9b7b0c73f,0xc0eab5f7b67b92f,0x69b693f83f0c6a2f,0xbdc0bac4bac4b9b,0xc1b1bfb1affb0cdc,0xa0c9ba3f9b0ca0c0,0x60e0ca2f60c1b0ca,0xdc0b4bacac4b0c0c,0x661affbfb1af0bdc,0xb160df0c0ca9b9ba,0x693f683f1b1b63f1,0x1bcd1b1b60c60c7d,0x1b1b6c1b03c00e3c,0x5b4c4c8fb8fb1bfd,0x1e3c6cb2fa4f5b2d,0xe31b1200242f1b66,0x2f3134b6c1b112d0,0xb1b3c2d3c1b1b314,0xb5b1b3c5b2d5b3c1,0x8fb1bfd1b1b6c0e1,0x3c4c4c81b1bfb8fd,0x3c3c6c652f603f3c,0xb6c00ed5b2b3f2d2,0xebeb3c0e31beb5b5,0x1f6c1bd0f1b6cc2f,0xf1c0f23c2d253fd,0x71f23c2d2bb08c6d,0xd0fbb08c6160f74f,0x4f8b6600f8b66ab6,0xf25b6652f03f65b8,0x615b5b06605b26b2,0x66cab8b8b1166dd6,0x8c8b603f8bab6600,0xb7bd0f6b4f67b7b6,0x6c2f92f8b0e6ab67,0xb8b8b66020022662,0x633f8bab660066ca,0x7b7bc5f6f0ff0f8b,0x7b7bd2f662f0e68c,0x1b111b1b2dd0f1b1,0x63f1b1b0e2b1b1b0,0xe021b42f211bd0f1,0xb7b7b00bbbb4c4c1,0xf1bfd0e01b1b001,0xb3d6d2f662f3d0ed,0xba3b3b1e6b64f1c6,0xb7bfc9b6b6baa1cd,0xb0e66b6b7b6bbbb7,0x440c0ca2f6d2e0c9,0xc66f0f0c60c8b0c,0x62f4483f6b8d60c6,0x8b0e6ab0e6f0f60c,0xc0c55f0ff0f4493f,0xe6d2f6f0f668b8b0,0x1da3fdb0e9b0c9b1,0xb0c11443b3b0e41d,0x3c557b69b3b3b9bd,0xb3c0e01b4c3c4c1b,0x6c1b3c1b1b3c73c1,0x4c1b71b4c73e1010,0x70107e14c2e04c1b,0x6c2e0c7f2e08c76c,0x12b11b1b0d0d1b1b,0xb82b2b1e1b71b1b7,0x1b71b0d73e11b2b2,0x72bce19d0d1b0d1b,0xe2b46f2e2bd9f72d,0x3c03c1180fd1f2d2,0xb1b2b71e180f31f0,0xe17170e1d1fc0f2,0x67c4fc0f0e711c0f,0xc0f3c3c70e3778c6,0x1b2b2b73c003ce2f,0x70e373c8c6670e17,0x1170f71fa60df60f,0x171f60f1e170fa1f,0xc3f60f0e760f2e17,0xf6ab118b8bd5f60f,0xc01b63cad6ab66b1,0xb1b8b668b1e10603,0x1616c61e18b62b62,0xe5f677f6676c6676,0x6f5f67b6dd67b611,0xf35f3c3c7b0e37b,0xdab73e1adab8b8b0,0x6e1adab6687fab7a,0x68b8b668b700f8b7,0xd116c3e100f8b6dd,0x3fdd6dd67d4f667d,0x8c6c8ce4f66dd66d,0x16c8c51f8c8c6c8c,0xd8c6c78c6c6c716c,0x51f6c8c6c6c4d6c4,0x78ced73e1d9fed8c,0x4d51f7d9f51f76e1,0xd78c3e12d51f4d2d,0xab8b8bf4f2d4d2d4,0x1b63c6612f6ab6c,0x1b68b2d8b670603c,0xdfc60df8b62b62b,0x6768c05f1616c6c6,0xe6e3f606f0e68c0e,0xb0e37b6f3f67b7b0,0x1b3c60e063c04f67,0x616711b1b60e2b66,0x8b8b2af660e31e67,0x776778b677676677,0x7b7b16f670e670e6,0x7f72b82b82b2b3e0,0xd0e373cf9fa60df9,0x3d04f3af25fa7f3,0xe091f5e0c7f5e02b,0x4f778e2b46f1e2b1,0x3d7d3fe5f7c3f77c,0x3d16f7e3f06f7f4f,0x2b82b880e2b6c5e0,0x7b8c3c7b6c6c7b2d,0xb00e32d04f7b2d2d,0x2b3e06c3e06c5e02,0xfe2fd0f8e2b2d1e,0xc8c7bf5f7b8cd5fd,0x226c8c7bf3f7b8c6,0x1c8d3b3c3b3c1c1c,0x5bbb5b222bac2bac,0x2621c21c0e2cc2bb,0x22f59b3559b13312,0xd1c5221c706f3b1b,0xf0e1c8d445533558,0x1c8d1c3b3b0e1c43,0xc1c66e3f644facac,0xaa9b9ba56b9b5331,0xbdb6b4433449b9b4,0xe7b9bac3b9b3b3b6,0x3666b6b7b7bf3f60,0x90b1c7c3b4b3b4b3,0x45466eb5beb5b90b,0xe3b9b4b133145455,0xb9b0e99b0b4b9b0,0x9b8d9b5bebeb5b0b,0xdb9b9bdbdb13319b,0x1c8d7b7b04f67b9b,0x3b43b41c41c1c71c,0xbeb5b90b90b1c61c,0x53571c662af67eb5,0xc8d1c43349b59b53,0xcac1c1cac1c0e3b1,0xc8d445522331c1ca,0x759b8d6616f670e1,0x9bdbdb1c31ca7f3b,0x90b9b3b43b49b49b,0x5f67beb5beb5b90b,0xb9b35358d9b7b7b2,0x8dac2b1b3b543349,0xe86e015e03af8d9b,0xc2d7d7f77e16e811,0xcdbdb3b9c3b9cdb1,0xd7f778181779ac9a,0xdbdb77db70edb0e7,0x30036e015e01001,0xd1b87783e73e11e,0x71b3e70e0de10d1b,0x3e13003ae015e00e,0x1b0d7b7b1b71b0d7,0x6f7b7de180d7b87b,0x1b7b1b7b76c8c7b5,0xb7baa3b3b550e02d,0x47b7b56f67bbbbb7,0xb443b666b6b9b49b,0xc0e7d7f8b7661143,0x7b7077b56f7b0e7c,0x3cabab0e707b01b,0xb1b2b1bab6c7703c,0x78c78c1e71711e72,0xadba4a4a1cdb0ca7,0x1ea8b8be60df7cdb,0xb9b6b6db9aa98b7c,0x955aa55a9b56b6b9,0x7b7b9b99adbaeb59,0x3c221b1b66aa7b6,0x5b21b2fb2271b03c,0x1b71f1b225b225b2,0xc5b885bfb2e2fb27,0xebfb0e31beb2c662,0x71b22eb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w34,w0,w1,w114,w29,w130,w119],[w34,w120,w0,w1,w114,w29,w56],[w0,w1,w114,w29,w175,w56,w119],[w0,w1,w2,w159,w175,w56,w119],[w120,w0,w1,w2,w29,w175,w56,w119],[w120,w0,w1,w2,w175,w56,w119],[w0,w122,w114,w29,w56,w140],[w0,w122,w2,w29,w65,w119,w140],[w121,w0,w122,w2,w29,w56,w119],[w0,w1,w114,w139,w29,w56,w119],[w0,w122,w1,w114,w29,w126,w56,w119],[w127,w0,w122,w1,w114,w29,w56,w119],[w0,w122,w1,w114,w29,w130,w119],[w0,w122,w1,w114,w29,w65,w119],[w120,w0,w122,w1,w114,w29,w56],[w178,w0,w1,w2,w29,w65,w119],[w0,w122,w2,w29,w65,w223,w119],[w0,w122,w1,w2,w159,w65,w119],[w120,w0,w122,w1,w2,w29,w65,w119],[w120,w0,w122,w1,w2,w65,w119],[w0,w1,w2,w29,w224,w56,w119],[w0,w122,w1,w2,w29,w160,w119],[w0,w1,w177,w2,w29,w56,w119],[w123,w1,w114,w29,w56,w119],[w123,w1,w2,w29,w65,w119],[w123,w1,w2,w159,w29,w56,w119],[w120,w123,w1,w2,w29,w56,w119],[w0,w1,w114,w29,w181,w56,w119],[w120,w0,w1,w2,w29,w181,w56,w119],[w0,w1,w114,w182,w29,w56,w119],[w61,w0,w1,w114,w29,w126,w56,w119],[w61,w127,w0,w1,w114,w29,w56,w119],[w61,w0,w1,w114,w29,w130,w119],[w61,w0,w1,w114,w29,w65,w119],[w61,w120,w0,w1,w114,w29,w56],[w61,w225,w0,w2,w29,w65,w119],[w61,w0,w1,w2,w159,w65,w119],[w61,w120,w0,w1,w2,w29,w65,w119],[w61,w120,w0,w1,w2,w65,w119],[w61,w0,w1,w2,w29,w160,w119],[w165,w1,w114,w29,w56,w140],[w166,w0,w114,w29,w56,w140],[w0,w1,w114,w29,w126,w56,w140],[w127,w0,w1,w114,w29,w56,w140],[w0,w1,w114,w29,w56,w130,w140],[w0,w1,w114,w29,w130,w140],[w167,w0,w1,w114,w29,w140],[w0,w1,w114,w29,w56,w65,w140],[w90,w0,w1,w114,w29,w56,w140],[w121,w0,w1,w114,w29,w56],[w143,w0,w1,w114,w29,w56],[w0,w1,w226,w29,w56,w65,w119],[w121,w0,w1,w2,w29,w56,w65,w119],[w121,w0,w1,w2,w56,w65,w119],[w143,w0,w1,w2,w29,w65,w119],[w0,w1,w2,w29,w56,w227,w119],[w184,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w185,w119],[w90,w121,w0,w1,w2,w56,w119],[w121,w0,w1,w2,w29,w56,w187,w119],[w0,w1,w2,w29,w56,w187,w119],[w184,w121,w0,w1,w2,w29,w56,w119],[w188,w1,w114,w29,w56],[w188,w1,w2,w29,w56,w65,w119],[w0,w1,w114,w29,w228,w56],[w0,w1,w114,w29,w56,w189],[w0,w1,w2,w29,w189,w65,w119],[w229,w0,w1,w114,w29,w56,w65],[w1,w114,w230,w29,w56,w65,w119],[w206,w1,w114,w230,w29,w56,w119],[w0,w1,w114,w29,w231,w56,w119],[w165,w1,w114,w29,w231,w56,w119],[w165,w1,w114,w29,w56,w65,w119],[w165,w1,w114,w29,w56,w191],[w165,w1,w114,w29,w56,w192],[w0,w114,w232,w29,w56,w65,w119],[w206,w0,w114,w232,w29,w56,w119],[w0,w1,w114,w29,w233,w56,w119],[w166,w0,w114,w29,w233,w56,w119],[w166,w0,w114,w29,w56,w65,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 192) (nx := stop_x_6) (decHints stop_P 2969 [0x5b225b226cababcb,0xdd6cb14af66cb28b,0x2700f2200fcb1176,0xc27cb00fcb228b0e,0x8180e3817cb22725,0xb2b12212b21b001b,0xe82b70dec1bec1b2,0x22b1b7ec2b2b8870,0x2b1b0e2b222b1b0e,0x3c03c1b9d2ec1e2,0x8fb80efb1b8b1b1b,0x5b8b5b5af5af1b1b,0xb2c2c1efbcb8bdcf,0x18228f7f1be7f1b1,0xb0b8b1b118b0e31b,0x557c7c1b1b5af7c0,0x51350bdb33441b7c,0xf0b1b8b0b317ce7f,0xf7c7c1e53355af5a,0xc441b1bf7f1b370d,0xb4c4c0d4cfb37c37,0xd4c0d1b4c9d0d4cf,0x1b2e80d664c0d4c0,0xbfb1b1bfb66f1bfb,0x5fccf81b1e81bfb1,0x5c608f65c55fccf4,0xb5c676f65c8fb8cb,0xbdbacb2e886f2e8c,0xe670dfdbadba1cd,0xdb66aadbdb6676f6,0xaa9b9b96fdb18fdb,0xb9b9b99dbdbacac,0xf2b899dbdb1edc0b,0xbddb96fdb18f8886,0xc03c1b9d1b1b2b2b,0x1b1bfb8bfb1b1b03,0x8b5b1bfb5b8b5bfb,0xb1b66f1e1b8b1b1b,0xbcb2ccb8b2cfbfb1,0xe5b8b82ecf8b2fbf,0xbebfb0e31beb88b0,0xb28b1b30f1bcb8be,0xf45ffb81c0f2fb8,0xb8fb28b282b2c8b3,0xf55f160f82b2c8bf,0xfab8bab8b8bcb30,0xbcb8b5b666c8b6c3,0xd68b18b8b2cb8b25,0x68cb8bcb8b118b6d,0xb1e2c8b608f68b86,0xbcb2c8b30f8b28f8,0x6c8b6ca70dfab8b8,0x8bcb2e8b22cb8b66,0xf8b676f68b8668cb,0x8b1e2ca6f8b67f67,0xd8b8bb6f8b65f8b,0xb11b1fcf1b30f10d,0x8b2b2b881b0e82b1,0x1b9d1b2b01b01b8b,0x7f1b211b30f12b1b,0x1b0e2b221b1bf7fe,0xe30f2b1b2b2b1b2b,0xbec8bb6f8b65fec0,0x1e544a9b40e6bdb6,0xbaa9baadb6b6ba6b,0xc558b8bef0df7cad,0x9ba9ba1c9bdba8b7,0xa662ea7b67b7b6af,0x7c666d8b0c0c69ba,0x7c8b8b67f7c1e61e,0xf7d8b4adb5db8b0e,0xf67f7d8b7d8b7c65,0xab8b8b7d7c7c5567,0x8bc70df1e68b8b66,0xb3b4b7c7c8b8bb6f,0xb5beb5b40b40b3b4,0x551544554541b1be,0xd1d9b9b1cdb0c0c1,0x9b97cdb11dbdb441,0x3b4b558b8b6db99b,0x5b1bdb90b90b3b4b,0x54511553355bebeb,0xdb1b1bfcf1b30f45,0x9d1b3cfb3c4cfb7d,0x3c1b3c1b3c1b1b3c,0x1b1b3c1b63c1b3c6,0x4cfb4c1bfbfd4cfb,0x4c6fb4cfb6fb4cfb,0xf7af8af7af4c4cfb,0xefbcb5c648f65c38,0xb61bcb5c658f65c0,0xacb661b66c6f1b61,0x7b9af0cdeade6b1e,0x7b9b9b7b0cbafaaf,0x1df7b67b58f801df,0x68f0c6caf0c0ea90,0xc4bac4b9b69b678f,0x7affb0cdc0bdc0ba,0xf9b0ca0c0c1b1bfb,0xf60c1b0caa0c9bda,0xcac4b0c0c60e0cca,0xfb7af0bdcdc0b4ba,0xc0ca9b9ba667affb,0xf1b1bc6f1b180df0,0xb60c60c7d678f668,0xb1b03c03c1b9d1b1,0x1b8fb80efb1b11f1,0x1df5b5d5b1b1bcb,0x8f1b661efbcbeafe,0xb115d0e31b128828,0xb1b3188f3130bcb1,0xb1b3c09d03c1b9d1,0x1b1bfb5dfb1b1b01,0x1b5b1bfb5b5d5bfb,0x613ffbfb1b1bcb0e,0xfaf5d2fbfbcb698f,0xeb5b5bcb8840f5b2,0xcba8febebfb0e31b,0x28af80fcb1be0f1b,0xb5c6e0f1c0f2fb5d,0xf38f70f2fb5d282,0xdab66e0f82b5c616,0x3f65b8b648fab66a,0x5b26eaf25b6698f1,0x166dd6615b5b8668,0xb8bab613fab8bab1,0x67b7b65c8b66886c,0xab0e67b7be0f6b8f,0x8226626a8f8b658f,0xb633fab8bab66828,0xf01f8b66886cb8ba,0xf0e65c7b7bd6f601,0xe0f1b17b7b75f624,0xb0e01b1b111b1b5d,0x1be0f12b1bc6f1b1,0xd0d2b2b21b88f21,0xd2b1b7b7b2b2b1e8,0xe0f0e2b1b1b2b1b9,0xbaec675f624fec0e,0xbdbdb6b991ea6afd,0x6887b7bfc9baa6b6,0xf0c660c9b0e6aa7b,0xd668b6d44667c6ca,0xfabd66d66d6601f6,0x2e601f66d24f4468,0x1f01f448b678fab,0xf601f668bab66d55,0x9bdaf0c0e9b1e675,0xc1144990e41d1ddb,0x4c557b69b999bdb1,0x1e4c74c4c70e03e,0xb4c74c4c73e14c2e,0xd70107e10101e4c1,0xb5d2e0e6f2e05d75,0xfb0e84c4cfb0d4cf,0xb1bfb1b1bfb7fb1b,0xd4c74c0d73e1818c,0x8187e11b2e80d4c0,0xb2e8c8f2e85c7cb7,0xf04c071180f80fc,0xf45f8fb8fb1180fc,0x11c0f0e17172e1d1,0x775c667d8fc0f0e7,0x70bfc0ffbfb70e3,0x6670e17fb88fb4c0,0x80df60f70e37fb5c,0x170f60f1170f70fa,0xf2e170e171f55f1,0xf6f60f1bf60f0e76,0x604cab66ab118bab,0x8b6608f68b11ab60,0x1868fb81b6fb00f6,0x67cb6676161cb63e,0xdd67b611f8f6e8f6,0xb7b0e37b609f67b6,0x1abad8b8badcbfbf,0xabab66ab7adab73e,0xcb8b73e1adab6dd6,0x6e100f8b6619f8b7,0xdd6729f667dd11cb,0xc2bf66dd6639fdd6,0xb5c5ccb5ccb5ced5,0xb75ccbcb71cb15cc,0xb5ccbcb4dcb4d5cc,0xd73e15c5d40f40fc,0x2ded4d2d4ded75de,0x75c6e175c40f73e1,0xb8bab3bf5d4d5d4d,0x8bab60604c6ab5da,0x81b6fb6676f68bcb,0x80dfc80df67868fb,0xe6765c4bf161cb6c,0xe659f649f0e65c0,0x7b0e37b669f67b7b,0xfb4c4c60e06607f6,0x67616711bfb60e86,0x778bab5bf660e31e,0xe677677676677ab6,0xe07b7b85f670e670,0xfa80dfd21df73e83,0xff21dfec0e37fb6b,0xe0ec07f131df031d,0x5e8c8f1e88e0e6f7,0x1bf77d8f771e886f,0x9f73bfec739ff8f7,0x85d5e0ec85f759f4,0x5cfb7bcbcb7bcb5e,0xe35d07f7b5d5d7b,0x3e8cb1e88e05d7e0,0x6fe0f0bfe0f3e8cb,0x5ccb5c7b09f7b5cf,0xcdbbdcb5c7b69f7b,0xfb9fbdbdb220dc0d,0xb0e2cc285b85b229,0x559b13312262db2d,0xdb749f91b18f59b3,0xd44553355bddb522,0xfdbdbdcdcdbbddbb,0x9f657fdb990edb96,0xb9b9b6b33dbdb665,0x3449b9b45a9b56b6,0x99b99a9bdcdba443,0x66aa7b7b69f60e7b,0xb3b4b3b4bdb7c33,0x5466eb5beb5b90b9,0x3b9b4b1331454554,0xb0e99b0b4b4b9b0e,0xbbd9b5bebeb5b0b9,0xe9b1cdb1c13319b9,0xbdbbd7b7b07f67b0,0xb4dbdb7db3b4b3b4,0x5beb5bdb6db9494d,0x35357db665bf67eb,0xdcbddb43349b59b5,0xedb0e9dbdcdcdbdb,0x70edbbd445522330,0x1df9759bbd6685f6,0xb3b4bdb1cdb3dbf2,0x9b94949b49b9b3b4,0x31df67beb5beb5b,0x9b9b3535bd9b7b7b,0xd9bbd1b9dc054334,0x1e86e015e0131dfb,0xcd9f779f77e16e81,0xcdbdb3bdc3bdcdb1,0x79f7781817799c99,0xdbdb77db70edb0e7,0x7703e73e11e81001,0x6e811e80d4c0d4c0,0x3e70e8de11e83883,0x4c0d73e11e80e71b,0x7b07b4c0d7b7b4c7,0xe13883ae811e800d,0x7b7cb5c7b89f7b7d,0x56b6b0e85d1b7b1b,0xb89f67b887b7b995,0x44966aa9b49b47b7,0xc7667779fab71149,0x7b7877b89f7b0e7c,0x4c8bcb0e787b81b,0x78fb8fb8b8b7704c,0x2775c75c1e71711e,0xd1b0d1baba70df2,0x225b25b1e2ab27ab,0xe27ab0ab01eab27,0x7ab22bc70e2ab2ab,0xb0d0d1b1170e0ab1,0x2abcd006c5b225b1,0xd6c221170e06c10e,0xccd6c70e28c27cd2,0x21b1b76c1e2ab276,0xb205b05b25b23c1e,0x4c8fb8fb2271bed1,0xc23c0e205b05b227,0x31b12c662c0e26c3,0xc0e20e1b71b1170e,0xc1b2271bed1b0e23,0x5b05b2274c4c1b4,0xd8c0e26c3c23c0e2,0x1b1170e01b18c6ce,0xced3c6c6c26c2ab7,0xc1b33f6c2276ced3,0x5b25b1e275d4c1b4,0xc70e28c28c0e2722,0x1170e07bf176c22b,0xe01e1b1e20e01e1b,0x72e01e1b1e23e172,0xb73e0101e20107e1,0x1e1b71b1b70e01e1,0x1b71b1b73e11b2e0,0x6c70107e14c2e01e,0xdf220108bf2e08c7,0x78b0d4c0d4c8ba50,0xb27225b25b1e28b2,0x28b0e278b88b81e8,0x8b178b22bc70e28b,0xb4c0d0d4c1170e2b,0xe28b11f88cb5b225,0xdcb221170e2bcb10,0x11fcb70e25c272d5,0x1b1b7cb1e28b27cb,0xfb1e271b03c03c22,0x40f1b285b85b25b2,0xfb0e285b85b2271b,0xb12c662c0e2cbfb2,0xe20e1b71b1170e31,0x2271b40f1b0e2fb0,0xe22b5b85b2272e1b,0x40f5c0e2cbfb2fb0,0x1b1172b881b15ccb,0x40ffbcbcb2cb28b7,0xb33fcb227cb40ffb,0x25b1e272d9d1b9d1,0xe25c25c0e27225b,0xe2b9bf17cb22bc7,0x117]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w166,w0,w114,w29,w56,w191],[w166,w0,w114,w29,w56,w192],[w0,w1,w114,w29,w56,w234,w119],[w0,w1,w114,w29,w126,w56,w192],[w0,w1,w114,w29,w56,w235,w119],[w127,w0,w1,w114,w29,w56,w192],[w167,w0,w1,w29,w130,w119],[w0,w1,w114,w29,w130,w65,w119],[w206,w0,w1,w114,w29,w130,w119],[w128,w0,w1,w114,w29,w56,w130,w119],[w128,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w29,w56,w130,w191],[w135,w0,w1,w114,w29,w130,w119],[w195,w0,w1,w114,w29,w130,w119],[w0,w144,w1,w114,w29,w130,w119],[w197,w0,w1,w114,w29,w130,w119],[w0,w1,w114,w29,w130,w234,w119],[w128,w0,w1,w114,w29,w130,w119],[w0,w1,w114,w29,w130,w191],[w0,w1,w114,w29,w198,w56,w119],[w0,w1,w114,w198,w56,w119],[w0,w1,w236,w114,w56,w119],[w167,w0,w1,w114,w29,w65,w119],[w167,w0,w1,w114,w29,w56,w191],[w167,w0,w1,w114,w29,w192],[w167,w0,w1,w114,w29,w198,w119],[w167,w0,w1,w114,w198,w119],[w167,w0,w1,w236,w114,w119],[w167,w0,w1,w114,w29,w191],[w112,w0,w1,w114,w29,w56,w65,w119],[w112,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w29,w56,w65,w191],[w120,w0,w1,w114,w29,w56,w65],[w120,w0,w1,w114,w56,w65],[w0,w1,w114,w29,w56,w65,w192],[w237,w0,w1,w114,w29,w56,w65],[w0,w1,w114,w29,w56,w65,w190],[w238,w0,w1,w114,w29,w56,w65],[w239,w1,w114,w29,w56,w119],[w0,w240,w114,w29,w56,w119],[w90,w120,w0,w1,w114,w56],[w90,w0,w1,w114,w29,w56,w192],[w0,w1,w114,w241,w29,w56,w119],[w206,w0,w1,w114,w29,w56,w191],[w206,w120,w0,w1,w114,w29,w56],[w242,w0,w1,w114,w29,w56],[w0,w1,w114,w29,w56,w199],[w147,w0,w1,w114,w29,w56],[w200,w1,w114,w29,w56],[w0,w201,w114,w29,w56],[w0,w1,w114,w29,w202,w56],[w0,w243,w2,w29,w56,w65,w119],[w244,w1,w2,w29,w56,w65,w119],[w245,w0,w1,w2,w56,w65,w119],[w0,w1,w246,w29,w56,w65,w119],[w0,w1,w2,w29,w199,w65,w119],[w247,w120,w0,w1,w2,w56,w65],[w0,w1,w248,w29,w56,w65,w119],[w147,w0,w1,w2,w29,w56,w65,w119],[w147,w0,w1,w2,w56,w65,w119],[w200,w1,w2,w29,w56,w65,w119],[w0,w201,w2,w29,w56,w65,w119],[w0,w1,w2,w202,w56,w65,w119],[w0,w1,w2,w29,w56,w249,w190],[w0,w1,w250,w29,w56,w65,w119],[w0,w1,w251,w29,w56,w65,w119],[w247,w238,w0,w1,w2,w29,w56],[w204,w1,w2,w29,w56,w65,w119],[w0,w205,w2,w29,w56,w65,w119],[w90,w147,w0,w1,w2,w56,w119],[w206,w0,w1,w246,w29,w56,w119],[w206,w0,w1,w2,w29,w199,w119],[w147,w0,w1,w2,w29,w56,w199,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 192) (nx := stop_x_6) (decHints stop_P 3004 [0xb1e1b1e212b11e1b,0xb1e23e172b2b82b2,0x1e22b9e172e2b1e1,0x12b11e1b72e2b0e1,0xb82b2b1e1b71b1b7,0x1b71b1b73e11b2b2,0xcb72b9e11b2e2b1e,0xb220e199f2e2b5c7,0xb68b227603c03c6a,0xe27b262e2768fb8f,0xeb7b7b22bc60e260,0xb0711ebeb7b0e37b,0xb1b2b71180fc0f01,0xe17170e1d1fc0f2,0x2cabfc0f0e711c0f,0x2c2c70e3772c7b7b,0x27603c03c6ab2211,0xb1e2768fb8fb68b2,0x25b25b22cc225b25,0xe37b17b7b22bc61e,0xb2b2b71b007117b0,0x72c2c7b7b2c0e171,0xf11e80df60f70e3,0xe17171f60f1170f6,0xc11bbf60f0e760f2,0x25c2c5c2c8c2c8c2,0xe10e5bcb22ccbcb,0xab25c8c8b5c2e1cb,0xe16c11ab668c28c,0xcb118b665c25c8b2,0xe117f11cbf2620e1,0xb66ab6ab221e1cb3,0x768b668b68b2276a,0x2a9f625b225b60e2,0x5bbc60e26260e27b,0x67b17b7b225b25b2,0xb6cababcb117b6dd,0xe265b225bcb8b8bc,0xc8c221176dd6cb10,0x2c27cb5c5c2276c8,0x25b5b22ccb1e22c2,0x5f715f2626cbf162,0x5bfb88fb3c003c71,0xf1220e5b0e265b22,0xfb7f221170e3f31d,0x8fb8f28f22777fb4,0x1715f1e26272e27e,0x11760601bab66ab1,0x1762b62b1b8b668b,0x1e15e2616117f61e,0xe37b6767b6dd67b6,0xb8b8bcb66cccc7b0,0xb26cab25bcbab5ba,0x8b11ab6dd6ab1aba,0xab66ab6cab6cab8b,0xb20f20fab687f6ab,0xfabdbfab1e8c20fa,0xf8b66ab68cab20,0x52f03f6141df8b66,0x6dd6616626241df2,0x6ab666cab8b8b116,0x7b68c8b603f8bab6,0x7b7bd0f6341df67b,0xf30fab8bab8b8bcb,0x5bcb8b5b662d8b30,0xdd68b18b8b2cb8b2,0x68bcb8bcb8b118b6,0x1e5c8b619f68b8b6,0x5c8b30f8b441df8b,0x6541dfab66adab66,0x6641df298f13f68b,0x8bab1166dd661662,0x8b66cb8bab613fab,0x41df67b7b65c8b66,0xab6ab227b7be0f67,0xb668b68b2276ab66,0x27b2a9f6260e2768,0xb7b22bc60e26260e,0xab6c117b6dd67b17,0x225bcb8b8bcb6cab,0x6dd6841df10e265b,0xd4f341dfdbf22117,0x29f741df441df227,0x5f1e26272cbf0e27,0xe23e1ab8b8b35f71,0xe1776dd67ab66ab1,0x76dd678b668b1e23,0xe11e271117f3e17,0xc28c6c0e2766dd66,0xb0e276c6ccb03c03,0x270ecb8fb8fb25cc,0x22c22c1e25b25b1e,0x941df7222c0e2cb2,0x15b0e25b5b2bc722,0xcb5c7cb1170e3ebf,0x8c26c8cbc6c25c8c,0x6c8c8ccb2c6c8c6c,0xccb26c78c6c6c72c,0x2ccb5ccb5c2cb5cb,0xccbcb72ccb5c5ccb,0x2bccb2bc2bc2cb75,0x70e2cbcb1e2ccb2c,0xcb2cbc7bcb41dfbc,0x25c8ccb5ccb72ccb,0xe76c772c8c8c2c9e,0xcb772c5c5c2c9e20,0xccb72ccc06fe20e7,0xcb226cbcb6ccb772,0xed8ced8c227cb2e2,0xb40f5c40f5c2276c,0x2c22c225b25b227c,0x9f4dc41df1bc70e2,0x2b1b1b001b1174db,0x941df250f2161b2b,0xe70e350fcc111e2,0x172ded14fed50f11,0x75d51f26f51f50f1,0x7111e270e117f611,0xc2c0e74db9f4d50f,0xcb15c2c5c2c8c2c8,0xc0e1cb72ccbcb2c1,0x8ced73e15c8c51f5,0x3e16ced4d6c4d8c7,0xf4dcb4d5c75c51f7,0xdb9f4d72c3e1cb51,0xecb6ccbd41dfb9f4,0xc0e27cb2e22c0e20,0x276ced8ced8c28c6,0xf5c40f5c25ccb0e,0x2c225b25b1e27cb4,0xbc722e41df7222c2,0x1174db9f4df41df1,0xcb2c6c8c2c8ccb2c,0xc0e2bc0ecb5c2c5c,0x8ccb5ccb72ccbcb2,0x6c8c26c8cbc6c25c,0xb26c78c6c6c76c8c,0xcb5ccb5c2cb5cbcc,0xbc2bc2cb75ccbcb7,0xc7bc051dfbc70e2c,0xc2c5c2c8c2c8c2cb,0x2ccb72c2cb22cb25,0xc779e25c8ccb5c77,0xe20e7cb779e20e76,0x50f14feded50f2c9,0x22117f126f51f51f,0x4db9f4d70e2e41df,0x3e1ed51f51f14f77,0x23e1774d2d4d71e2,0x173e1774d5d4d71e,0x66bc77b5b0e2cb0e,0x3c003c7151df2bc2,0x2cb2bc5b26fb88fb,0xfeb5b0e25b5b25b2,0x6f22ebeb70e3151d,0xd6fa6f22705fc5f3,0xe2a9f62bc1e274bf,0x227251dfbc72e270,0xb68b22760601b6ab,0x221211e2762b62b1,0xb622bc626260e2cc,0xb117b0e37b1767b7,0xbfbf7b7262278b7a,0xb0e2317b137b3177,0x1b01b62fc1f23da,0x1b24f65f2ec8b0e2,0xc3e21213e22b1b2b,0x78b73d7ab722ec2e,0x7bcec6bc672772ec,0xb2ab8b8bec3bc636,0xf6641fab2bc3dbca,0xcbc8b2ab66ababd2,0x8b75f66b6f8b2bce,0x2bcec2bc628b668b,0xb6cab0e2bcbc2bc6,0xb8bab7b07b01b7ba,0xb7b2b7b2b1b7b8bc,0x1df17b1cb7bbcbc8,0xb0e2c7b2c72c2c25,0x11e7b1cf7b0cf7b7,0x2cfab7b117b0e37b,0x77b7b751df8b0e7b,0x7b311e7b3cf77bcc,0xb01b7bab77317b13,0x2b7b2b1b7b8b7707,0xc7b2c7717b177b77,0x7bab7bfab7b7b0e2,0xb9bf8bab7b07b01b,0xc8b7b2b7b2b1b7b8,0x7b7b4dc41df7bbcb,0xe7b77b951df151df,0xe7b1cf7b0cf7bcd0,0xa51dfab7b17b7b71,0x77b7bb51df8b0e7b,0xbfbf7b7b3cf77bcc,0x7b7bab7bab7737b7,0x8b7b7b8b7b8b77ab,0x70e7b7717b177b77,0xc7e24c3c4c3c0e7b,0x2773c1b63c1b3c63,0x27764c674c661b7e,0xfb7661b669e2cc9e,0x71b661b7e2fb1b1b,0x1bfb6fb7e27761b6,0xe2fb9e277fb1b6fb,0x2fe27227661b669,0x8bec76671e25e7bc,0x3e2ab66ab3e2ab8b,0xe07b7b3e28b668b,0x7b0e2b7b7b1b1b7b,0xb7b2c2c17b711b1b,0xb7b77117b0e37b17,0xe2c77b778b7b77a,0xbc9f7b77b7b2c77b,0x3c03c6c28c227b7,0xfbcb25c2276c6ccb,0xc2e22c270ecb8fb8,0x5b225b225b2c2cb2,0xbeb2c0e3cbeb220e,0xb1b1b001b7cb1e2e,0xcd10e2612211b2b2,0xf2270ecd221170e3,0x262cc0e27cd11f11,0x70e3ec10e7cd770e,0x1b2b2b1b1b001b11,0xec73d22bc2ec1221,0x277d51dfec727227,0xec2e2ecec223dec2,0xb82b880e2b75e022,0xb177b7cc7b777b72,0xe2b6e075e00e3717,0xe77b77b2e76e2b71,0xab8b8bec777b77b0,0xb7b7bab73dab73e1,0xb73e10ab7b07baba,0x7b8b8b7b7b8b7ec8,0xbfbf7b7de188b7b8,0xdf7b37b7d51dfec7,0xb82b2b3e00e13e51,0xfe80dff51df72b82,0x51dfec0e372c061d,0x2b6e08bf5e07171e,0x77abf776e2b99f1e,0x1dfec715f15f7bbf,0xecc9f71cf0cf7d4,0xd79d0d73e16e015e,0xc72cf77e10d9d0d9,0xd4c74c0d73e11e86,0x77e16e811e80d4c0,0x11fcd14fcb7751df,0xd50f07703e73e1cd,0x87783e73e1cd14fc,0x1fe111f26f11f50f,0xb1c73732e73cf770,0x9acdbdb3bdc3bdcd,0x8b8db87c44f7c9ac,0x8b7cdb7c0edb7c8b,0xdcdb1cdb007cdbdb,0x9ac9acdbdb3bdc3b,0xc8b8b8db87c44f7c,0xbdb8b7cdb7c0edb7,0xc55445522db007cd,0x1b6ab66440e67c67,0xb222b62b1b68b060,0x626260e2cc225b25,0x7b7baa6b6b133122,0xb57b7bfbf67b1d1d,0xb51eb51669b79b59,0xe6bc2662bc619b19,0xb1c0e67c67c337c0,0xb2bdb9bdb09b01c9,0x225b9b5b29b222b9,0x9b9b629b20e9b2cc,0x9b70cf13559b1331,0xeb5335579b52237c,0x1cf67b9bdb9b1c44,0x9b6b39b30e9b7b7b,0x9bac9b6b3b9b3b1c,0x7bbb1bb17b7bfc9b,0x6b9b6b6b7b7b2cf6,0xc9ba10019b6b660e,0x99b9db9bafc9b9bd,0x751df67b81817b7b,0x9ba660ea9baa7b7b,0x229bdb9b1c12b2b1,0x159b577b7b3cf67b,0xb19b10e9b0e51eb5,0x9b60e9b7c9b9b7b7,0xbdb09b01c9b1c4cf,0xb9b5b222b9b2bdb9,0xb629b20e9b2cc225,0xc0607c67c13319b9,0xb25b1e22b62b7c67,0xc60e26260e2cc225,0x17b0e37b17b7b22b,0xb661167b14cf9b61,0xb1c9b1c9b9b7c2e9,0xc9b9bac9bdb3b9b3,0xdf67bbb1bb17b7bf,0x69b70e9b77b7ba51,0xbdc9b1c10019b9b6,0xb99b9db9bdbfc9b9,0xbb51df67b81817b7,0xb9b669b70e9b77b7,0x9b890df9b12b2b19,0xc9f67b445522333e,0x2b2b1b1b001b7b7b,0x3cd10e265b225b1b,0x211f11fcdcd1170e,0x779b9b1d1d2262cc,0x7d51df77aa6b6b11,0x9b39be51df517557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 233 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w1,w2,w29,w252,w56,w119],[w24,w15,w2,w29,w56,w119],[w24,w1,w2,w29,w211,w56,w119],[w24,w0,w2,w29,w44,w56,w119],[w24,w0,w1,w114,w29,w56,w119],[w24,w0,w1,w2,w159,w29,w56,w119],[w120,w24,w0,w1,w2,w29,w56,w119],[w209,w0,w1,w2,w29,w56,w119],[w210,w0,w1,w2,w29,w56,w119],[w0,w1,w15,w2,w29,w56,w65,w119],[w90,w0,w1,w15,w2,w29,w56,w119],[w0,w1,w2,w29,w253,w56,w119],[w34,w16,w0,w2,w29,w56,w119],[w0,w1,w2,w29,w254,w56,w119],[w31,w21,w1,w2,w29,w56,w119],[w30,w0,w1,w114,w29,w56,w119],[w113,w1,w2,w29,w211,w56,w119],[w0,w1,w2,w29,w211,w56,w65,w119],[w212,w0,w1,w2,w29,w56,w119],[w31,w0,w1,w114,w29,w56,w119],[w31,w120,w0,w1,w2,w29,w56,w119],[w0,w38,w2,w29,w56,w119],[w255,w0,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w256,w119],[w0,w1,w2,w29,w256,w119],[w0,w257,w1,w2,w29,w119],[w0,w1,w2,w29,w153,w56,w119],[w113,w1,w2,w29,w56,w119,w129],[w113,w0,w1,w114,w29,w56,w119],[w113,w0,w1,w2,w29,w65,w119],[w113,w0,w1,w2,w159,w29,w56,w119],[w120,w113,w0,w1,w2,w29,w56,w119],[w0,w258,w2,w29,w56,w119],[w0,w116,w2,w29,w56,w119],[w0,w1,w2,w29,w162,w56,w119],[w66,w0,w1,w114,w29,w56,w119],[w66,w0,w1,w2,w29,w65,w119],[w66,w0,w1,w2,w159,w29,w56,w119],[w66,w120,w0,w1,w2,w29,w56,w119],[w0,w259,w2,w29,w56,w119],[w260,w0,w2,w29,w56,w119],[w0,w1,w2,w29,w261,w56,w119],[w0,w1,w114,w29,w56,w129],[w0,w1,w217,w29,w56,w119],[w0,w1,w2,w29,w56,w65,w119,w129],[w90,w0,w1,w2,w29,w56,w119,w129],[w111,w0,w1,w2,w29,w56,w119],[w134,w0,w1,w2,w29,w56,w119],[w0,w1,w262,w29,w56,w119],[w0,w1,w2,w29,w263,w56,w119],[w0,w172,w2,w29,w56,w119],[w264,w0,w2,w29,w56,w119],[w0,w1,w2,w29,w219,w56,w119],[w0,w1,w2,w29,w56,w173,w119],[w220,w0,w1,w114,w29,w56],[w220,w0,w1,w2,w29,w56,w65,w119],[w0,w33,w1,w114,w29,w56,w119],[w0,w122,w2,w29,w44,w56,w119],[w0,w1,w2,w29,w44,w56,w65,w119],[w221,w0,w1,w2,w29,w56,w119],[w34,w0,w1,w114,w29,w56,w119],[w34,w120,w0,w1,w2,w29,w56,w119],[w265,w1,w2,w29,w56,w119],[w266,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w267,w119],[w0,w1,w2,w29,w267,w119],[w0,w1,w268,w2,w29,w119],[w0,w1,w2,w29,w175,w56,w119],[w0,w122,w2,w29,w56,w119,w140],[w0,w122,w1,w114,w29,w56,w119],[w0,w122,w1,w2,w29,w65,w119],[w0,w122,w1,w2,w159,w29,w56,w119],[w120,w0,w122,w1,w2,w29,w56,w119],[w269,w1,w2,w29,w56,w119],[w123,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w181,w56,w119],[w61,w0,w1,w114,w29,w56,w119],[w61,w0,w1,w2,w29,w65,w119],[w61,w0,w1,w2,w159,w29,w56,w119],[w61,w120,w0,w1,w2,w29,w56,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 233) (nx := stop_x_7) (decHints stop_P 4905 [0xb94b44b98e4b1e0b,0x40e0b4ae0b5e4b44,0x5bfcfb0dfb0c5e0b,0xd1eaebfb5bfcebfb,0xe0b0dfb0dfb10f0,0xea5a10f0c1b0c1ea,0xea1fc3fc3fc1fc52,0x91e0baae0b90b0b1,0xe8902e9a2e982f5e,0x3b4b4b5e01ea3e05,0x3b4b4b40e4b42e4b,0x9c1ebb1e4b6b2e4b,0xb93b3bacac9cfcac,0xbb3e03e6b90e3b93,0xe4b3e01ebb1e3b1e,0x3b6b1e3b1e01e6b0,0xe0b90b0b1e03b02e,0x2e0b90b0b40e0b42,0x9cfcac9c1e81e0ba,0x3e2b3ea3b5e9acdc,0xb1e82b2e81e91e8,0x2e9a1e91e2b1ea0e,0xd5bfb1e0801ea90,0xd2fb5b0d1bfb10f,0xd1bfb20d1bfb10f,0x31e010f0d1bfb10f,0xb3e082e0100d0303,0x2b2e01b2e01b2e01,0x82b81b2b2b82b1e0,0x1b2b2b82b81b2b2b,0x1fe1f34fe1f85e08,0xcb5ce1f02fcb5cf,0x61f2e05ccbcb5c08,0x11d1d10e02bcb2e0,0xb0c0bfc0cfc440b,0xc10f0c40c0c0e4fc,0x3b4b02b1e03307c0,0xc00c03b4b0c4b3b0,0x90b0c0b92b90b000,0xe1f80c006d2b0c2b,0x7f00ca0c47fa1e08,0x10f0b0b10c0e00c4,0x4b0b0b1b1fc1fcfc,0x92b0b4b4b1b0e3b0,0xe1f88e1f0b0b1b0e,0xe02b00ca81f7da00,0x1b41b10f411d1d10,0x2b1e033010f1b10f,0xb2b1b2b001b01b00,0x7d7d0061f081f001,0xb3b0b3b43b0e00c,0x8eb85b842e94943b,0x72f9c59c0e95b8eb,0x3b9003030e050e9c,0xe3b9c8e3b2e982f9,0xf3e05e85e99c8e95,0xb3b3b53b7e01e72,0xa4e9595a3b0b3b0b,0x49b5b8eb8eb85b85,0xe00e949c9c9b8d9c,0x3b2e9a93b9003030,0xe87e9a6e97e3ba6e,0xa7e00ea31faa3e07,0x4b6b4ba6b3ea6b0e,0xbaa6ba3bdb3b4b3b,0x29db90b90ba0baa6,0xa55a472fdb42cccc,0x9b99cdb9c531fadb,0xb6db79db99c9b9c9,0x8b8db840f90f90fd,0xdba8b8b0eadbaa8b,0x6b0e3bdb4bdb008b,0xb0ba0e9db0b4b4b,0xc9cdb49499db49c4,0xdbadbaa40f88db9,0x2aa6b3ea6b0ea8b0,0x5aa5472fdb42cccc,0x840df840dfdb6db7,0x3e98b8baadba8b8b,0x44b0b4b44b0b8e4b,0xe948e91e4b6b2e4b,0x5b8eb85b2e87e940,0x6b0e91e82b2e8eb8,0x2b52e6b56b1e2b1e,0xb1e6b12b32b32b1,0xb96e0b3b0b0b90b,0x42e93e0b02e0ba0b,0x9c1e81e9a2e940e9,0xe82b6e81e2b3ea1e,0xb1e0b1ea1e2b1ea1,0x3b43b93b48e3b0b3,0xb40e0b4ae0b5e3b9,0xbb5b2ebb1e0ba2e0,0xe01ebbebbb5bbbeb,0x2ea5a1e01ea0e0b3,0x3b4b4b3e03030e05,0x4b3b4e4b94b94b4b,0xe3b3e4b02e4b6b4b,0xe3b6b2e3b40e3b42,0x1e03e6b1e9c1ebb1,0x26e01e6b3e05ebb,0xb2e25b21b28280e2,0xe0cb0e26c0e20e05,0x2e025e0102030331,0x4c1b4c1b7e29e02,0x2e01e20bb07e272e,0x42e4bac2e4b72e02,0xb4b4b3b4b4b40e4b,0xc9cdc9c1ebb1e4b3,0xbb1e01e6bdc2e3bd,0xe4b3e01ebb1e3b1e,0xb1e00e6ba1f6b6b0,0xb1e03b03e3b6b2e3,0x1f6b6b0e46b441c6,0xb4b3b4b6b4b6b6ba,0xc1c6bdbadba3b1c3,0xcc2b40df4dc9cdc9,0x6b4ababbb2bb2cc2,0xb556bab46b46b0e4,0xb3b554b5b1f6b0c6,0x1c7553b4b6b4b3b6,0xb3b53b1c007441c6,0xc0b9b56b3b43b443,0xb0b8dac99b998df,0x5bbbebbbebbb5bbb,0x3b56b4b6b4b6b56b,0x3b6b3b003030e00e,0xfcac1ebb7e3b6bae,0x5ebb1e01e6bfcac,0x6e00e6bb1f6b6b3e,0x1b4c83c84c1b3c02,0x5b21b3c12f1b5b2,0x1b1b3c6c1b1b3c0e,0xb0101b030331e0cb,0xe01b3e02001b5e01,0x1b4c221b1bfd4c27,0xe24c2e04c1b4c1b2,0x20bb06c8c291f6c2,0x6c2e022f2e08c26c,0x3b334b333b4b04b,0xd1d11b2b2b1b443b,0x3007d1bf2f1b4011,0xb4b70e3b04b1070e,0x2bbbb29cdcdc9c4,0x401b446b7f2f6b4,0xf0022f021b401b44,0xe41e3b1e944044f2,0xe45e91e41e95e3b1,0xe0b1e05e43e01e81,0xb3e41e3b5e0b1e45,0x5e43e01ebb1e45e3,0xb56e3b1e45e3b1e0,0xb1e41ebb3e3b50e3,0xbac6b6bac6bfc0e6,0xe41e09fc0b9b99b0,0xb5bbbebbb5b6ebb1,0xe450e458e43e0ebb,0x1e45e3b003038e04,0xcfcac1e41ebb5e3b,0x3e01ebb1e41e0fca,0x3e45e3b1e51e05e4,0xe01e41ebbde51e3b,0xb4ee4b1e43e01e41,0xb6ea1e4b1e540e4,0xf0c1ea1e59a0ba9a,0x5b0c3c5cf5cf3c5c,0xf1e5eb3c5b1ceb3c,0xe55cf3c1b3c43f5c,0x36fb7f0c1b54f0c6,0x511c30c31c10c5e5,0x4bbb4b4bac2e4b1e,0xb3b4b4b02e4b3b6e,0x1e6bdc9cdc9c1eb,0xbb05ebbdc2e3b1e,0x1f6b6b3e3b2e0c1f,0x32f2e3b1e00e6b4,0x1b00e4b6b2e3b1e,0x3c1b4c83c84c1b3c,0xc5b1b1b3ce9f1b5b,0xe021b1b3c43f1b23,0x1b1e0101b030334,0xe01b2e01b2e01b2e,0xb1bfd4c1b1e0c1f3,0xb4c2c4c1b4c1b4c1,0xf64f20f4c2e02c1,0xb2cab74fab2c53f2,0x2cab84fab2c0bb0c,0xb55cb2e092f2e0cb,0xe563f5546e5a2e56,0xb2e6ba1f3e6b3ea1,0x1f6b6b3b0e6b95f3,0xf2c6cf0cdea0e6b4,0xf2c1c2c7c2c6cf6c,0xe56cf2cab2c84f6c,0x94f73f0caba5f0c0,0xb2b0c00c1c7c1c7c,0xc0c54511d1d16d2,0xc0c0e40c50c5b5f,0x330e0440c0c54f,0xb4b0c4b3b03b4b0c,0xcadca0e00c000c03,0xc51e0bb20fbb0cd,0xc00c550c0ca2f1c,0x510c0e00c0ca5f7c,0x51b11c183f1c20f5,0xca4b4b1b0e3b04b5,0x20fbbbb20fadcd,0x2b1b01b00c51c1c5,0xb7f1b411d1d11b2b,0x330e0441b1b36f,0x20f0e01b001b01b,0xdab94fab73f0092f,0x4baae4b3e90e00c7,0x6ba1e82b6e8de91e,0xe0b6ba6ba1e2ba6b,0xfbe50dfde0bde4b1,0xfe50df1eafbe50df,0xfaae50dffb1bfb93,0xab2f1b1ba4f0eaa3,0x44b58e4b8d2e4b1e,0x1e4b6b2e4b44b54b,0xdc9cdc9cdc9cdc9c,0x6b9dc0b9c9dc0b9c,0xdf3c0cdc9cdc9c1e,0xb8deb3c5b0c3c260,0x2f260df1e6beb3c5,0xe4b260df3c1b3c4,0x56b52f0c1b0c3e6b,0x1b10c56b3b6b3b6b,0xc01b01e6b18d30c3,0xb4c83c2b81b4c1b3,0xcb3f1b5b3c93f1b1,0xc42f1b23c5b1b1b3,0x1b030334e021b1b3,0x1b3e01b5e01b010,0x1b4c1b1bfd4c1b8e,0xc2e04c661b4c1b4c,0x68cb4f03fc2f03f4,0xf68c0bb06c8c6c5f,0x2e0d2f2e06c8c662,0xfa6ba0e6baa0e56c,0xb46b42e6b42e6ba3,0xa1e6b443b6b6b3b6,0xb6b3b8e6baa6b6ba,0xdba7ba1e6bc7f3b6,0xadbadba9ba0cadba,0xc7cf7cf7b7cf0cdb,0xb62f7cf7b9b9b7b0,0x646f0c0e57cf7b67,0xc9b69b6e2fc4f0c,0xa4f6d0c0e2b0c0c0,0x8d0c0c444b11d1d1,0x40c0c0e40c4b0c4b,0xb4b3b4b00c0330e0,0xbb0cdcadca0e00c3,0xc3f9b0c51e0bb03f,0xc46f60c00c550c9b,0xf1b4b14b0c0e00c0,0x1b111b4b1b4b8dd0,0xb2f1b1b0e2b1b1b0,0xe041b52f411d1d1,0xdcdca4b3b3b4b033,0x9b50003fbbbb03fa,0xf0e01b01b00c59b,0xf6e2f6c4f00d2f0d,0xe55e3b1e90e00cf2,0xe81e91e55e91e3b1,0x1e51e01e53e01e51,0xb5e3b1e0b1e5be0b,0xebb3b01e3b3e53b6,0x1e51e01e53e01e51,0xe53b3b40e3b4ce3b,0xb2ea1ebb1e3b53b1,0xbb1e01e59a0ba9a0,0xebbb5bbbebbb5b4e,0x5e53e06e53e01e5,0x5e02b01e5003030e,0x13031e0c1f3e0d5f,0x82e35e2b177f0e2b,0x1d4f87f1f5f1e5f1,0x4f6c3b60df3d3f6c,0xf2e305f2e36cf4fe,0xe35e3b3e5b1e3b06,0x6e5b1e35e2b1e5b1,0x38d2e3f2eb0e5beb,0xb41f0e6b1c1c6b5e,0xc3b4b3b4b6b4b6b6,0xc6b1c6b1c0e6b3b1,0xfdbadba2b9c2b9c1,0xf644fbb1bb144f44,0xccc2cce3f1c266e4,0x660e6b1c6b6b90f1,0xb04f1cf3f41c41c4,0xaf1c6b56b56b51c6,0x339b16f1c1c13312,0xb6b6b97f1c9b331c,0xc9c4b4b6b0e3b1c4,0xbbbb1ac9c1c0e2b1,0x1c413316b1c6b6b1,0xbf9f1c1c434331c4,0xa1c6b1c3e6b1c1c6,0xc266f4f60e7dbadb,0xb1c6bcc1ccc2cc21,0xf1c741c41c4666b6,0xe3b43b0e6b56b5a7,0xb2b92b92b0b2b42,0x5bbbebbbebbb5bbb,0xfd7f3af25f58d0e3,0xb2b3b42e34358d97,0xebb1e31e3b32fce3,0x3bb35ebb1e37e2b1,0x7f704ff3f72e305f,0x56b4e3b53b7e38da,0xd2b92b992b2b0b2b,0xbbbebbb5bbb0b0b8,0x7f9b8d8d49b5bbbe,0x6b3b52e351e348d9,0xebb1e33e3b6bae3b,0x1e36b2b1e6b1e2b1,0x6b2e306f3bb35ebb,0x1e4b7e30e6b2af6b,0xe5b4b2e35e4b3e5b,0x6e5b1e31e6b1e2b1,0xb5e31e6beb0e5beb,0x4b40e4b4ae4b02e4,0xb92b0b6e2b1e302e,0xc0c1e31e6b92b0b2,0xc5b7eb3c5b0c3c73,0xe33e6b6e31e6beb3,0x342e34352e6b56b3,0x5e8de9de3b1e91e,0x8d74af72e056f08,0xb3b0de3b02fe0b5e,0xce3b5e01ea3e05eb,0xbb5e3b33b43b33b4,0xfc0bacfcacfcac1e,0xfcacfcac9fc0bac9,0xbbbebbb5b2ebb1e0,0xdcf0bb01ebbebbb5,0x7573e01e70e3b2e0,0x4b040404b050e71b,0x53b33b501fe3b1e0,0xcfcac1ebb1e3b33b,0x9b99b0bac1e6bfca,0xbb5b8ebb1e09fc0b,0x7f0bb0ebbb5bbbeb,0x70e6bf7f6b6b2e0e,0xb1e08d1b49b1b9b4,0x34b050504b4e00e3,0xb0eb3e056f80e00e,0x8e0e7f2e0dcf0e0e,0x1b2b1b2b73e16e01,0x6c766f77e12b1b2b,0x1cdb4afdb1ca6b1c,0x1c541c742cccc2aa,0xb1c3b556b6bf7f6b,0xc1c3b9b3b1b9b1c3,0xb3b4b3b4b1e6b1b1,0xb9c2b9c1c0e6b1c6,0x7766f77bb1bb1772,0x1c6b770e6b1c6b6b,0x82b021b200e21331,0xb72e2b1e1b7e22b8,0x20e85b2e25b22b22,0x2b2b12bcb0e2cb0e,0xb2b82b1122b32b33,0xb82b8822b2b0e822,0xe87e2882b882b82,0xe0b72e2b22e2b1e2,0xac9cac9c1e80bdc1,0x2e0b1e2b1eaac2e9,0x90b0b90b0b40e0b4,0x82b2e81e91e81e0b,0x2b0ea45faa0e0b1e,0xb2ea92b3e9a2e91e,0xac9cdba1c6bdb6bd,0xa45faa0e4a44ac9c,0xdf49db90b90ba0ba,0xb8b8282cc2cc2f60,0xa55a8b4a4a0e4a48,0xb9a9550b555fadb,0xb744db6db75590ba,0xb3bbdfc4b9bdb2b2,0x9594b4bbddc3b9b3,0xb8eb85b85a949449,0xe95a0ba0ba5a5b8e,0x9a912b32b32b12b0,0x1eafcdcfcdc1e81e,0x2b6e87e9a6e91e2b,0xa1e2b0ea55faa1e8,0x1b1b0fb01b1bfb1e,0xbfb08f1b5b22b22b,0xbcb1b1bfb0e85b21,0x332b2b12bcb1b1bf,0xb881b2b111b2b32b,0x1b221b1b9d1b22b2,0x82b1b2e2b1e1b21b,0xb2b1e822b81b2b2b,0x82b882b2b82b81b2,0xe8cb5c276fcb2e28,0x2b86f2e2b5c2cb20,0x330b3390b10bcb2e,0x1d1d1441b001b919,0x32b17d1b7d1b42b1,0xb0b9cacac9c1170e,0x42b28820b0b70e92,0xb41b42b1b44a77da,0xb2b86f2b22b1b442,0x1e3b1e9442b447d2,0x5e91e41e95e3b1e4,0x91e05e43e01e81e4,0x1e95e4b1e41e4b1e,0xe82b2e81e45e93e4,0xe41e81e91e6b5e41,0xb4bdcaadcafc0ea1,0x91e2b3bfc4b9b3b9,0x3e950e956e91e41e,0xb85b8eb85b6e81e4,0x450e458e41e82b8e,0xb12b2b0ea2b0ea4e,0xe41e81e912b32b32,0x1e91e2bfcdcfcdc1,0xe82b2e81e45e91e4,0xe81e51e91e2b5e41,0xe41e91e51e6b1e41,0x1e82b81e49e51e93,0xb6b4b6e6b1e0b1e4,0x1e6b1e53b6b4b6b3,0xe0b1e540e0b4ae0b,0xfb8cf8cffb8cf7c1,0xebfb5bdbebfb5b7c,0xffb1bfb18f8cf1e5,0xcf7c1b96f7c6e58c,0x37c3db17c5e528fe,0xe80bdc1e0b1e51db,0x1e2b1eaac9cac9c1,0xb96e0b80b0bac2e9,0x6f2b7e890b0b12e0,0xb0ea65faa3e92e8a,0xa2e91eab6f2e91e2,0xb1b1b01b1bfb0e0b,0x9d0e1b2b82b82b0f,0x2e2b2c1b1b2c4e1b,0xcf1b5bfb2b1b2b1b,0x8f1b2fb5b1b1bfbf,0x2b12b0e821b1bfb1,0x82b111b2b32b332b,0x1b2b2b82b81b2b2b,0xb882b881b2b2b0e8,0xdf30f882b2ba6f2,0xb8af8b2c6af30fef,0xb38f8b2c0e8cb2c8,0x2e2b48f2e2bcb2c8,0xb0ea6baa56b1e5cb,0x558f5546e5a55de6,0xac6f92ea45f3ea1e,0x9cf7c0ea65faa90e,0xdb2c7c2c9cf9cf2c,0xcf2c8b2c38f9cf2c,0xaaf7c8b9af7c0e59,0xc00cdb7cdb7cbaf,0xb7cac6bac6b6d2b0,0xdf7cdb54511d1d12,0x7c7c0e4db57c5801,0x3312b2b447c7c96f,0x2b90b7c0b92b90b1,0xf87c0e2b7c2b2b7c,0x1dfdb7c51e2b830,0xf7c7c2b7c557cdb9,0xac6b7c0e2b7c7c9a,0x1cafdb30f5516bac,0x1b0e92b0b551b1db,0x2b2b30f8830f0b0b,0x1b01b2b7c5dbdb5,0xb411d1d12b1b1b2b,0xb2b441b1b28fecf1,0xb1b2b2b1b2b13312,0xf2b2b48f2b30f0e2,0xe2b7c7d8bbaf8baa,0xe0bde3b0b3b1e0b0,0x1ea3e05ebb1e0baa,0xfde0bde4b1e0b5e0,0x1eafbe70dffbe70d,0xdffb1bfb68fe70df,0x1bdaf0ea78faae70,0xbd1e0b1eae01df1b,0x9cac9cac9cac9c0b,0xac4b9c3bac4b9cac,0xe0bac9cac9c1ea3b,0xa2e0b40b50b40b58,0xdfb280dffb6d1e0b,0xaebfb5bbdebfb5b6,0xfb1bfbeaf280df1e,0x1b6d3ea0e0b280df,0x16d5a9a9a5a88f6d,0x1bfb1ea1bd36d31b,0x2b68f0e1b0fb000e,0xbfb98f1b5bfb2b1b,0xbfbeaf1b2fb5b1b1,0x332b2b12b0e821b1,0xb881b2b111b2b32b,0xb665e1b9d1b1b2b2,0x1b2b2b82b1b2e2b1,0x2b1e81b2b82b82b8,0x3ffaf13f882b882b,0x8cb5c6b8f65ca8f1,0xe2bcb5c6d6f65c0e,0xf6b4eacb2e2b24f2,0xa4a42ea42ea0e578,0x7b6ba6b5ea449aa9,0x9b6b1c6b1c6b1c6b,0x98ea1c6b1c6b1c6b,0x7bacf6d1ea75f9aa,0x7b9b9b7b7bacfacf,0xe5acf7b67bd6facf,0xb6d8fc8f66e6f6d0,0xf0c6d0e06d0c9b69,0x440b11d1d12b7cda,0xe46d0b6d0bbd6d6d,0x6d13312b2b46d6d0,0x90b90bac6bac6b2b,0xe2b813f86d0e2b7c,0xd556d9b0bf9b6d51,0xe2b6d6e6f66d2b6,0xbbde0f1b0b10b6d,0xb0e01b1b111b0b1b,0xd1d12b1be01df1b1,0x3312b2b41b88f411,0xf0b990b6bacac6b1,0x9b9b52b2b13f8813,0xf0e2b1b2b1b2b6d5,0xf6c8f2b2b24f2be0,0xe2b6d7d6d8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w270,w1,w2,w29,w56,w119],[w271,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w272,w56,w119],[w0,w1,w114,w29,w56,w140],[w0,w1,w226,w29,w56,w119],[w0,w1,w2,w29,w56,w65,w119,w140],[w90,w0,w1,w2,w29,w56,w119,w140],[w121,w0,w1,w2,w29,w56,w119],[w143,w0,w1,w2,w29,w56,w119],[w0,w1,w273,w29,w56,w119],[w0,w1,w2,w29,w274,w56,w119],[w188,w1,w2,w29,w56,w119],[w275,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w228,w56,w119],[w0,w1,w2,w29,w56,w189,w119],[w229,w0,w1,w114,w29,w56],[w229,w0,w1,w2,w29,w56,w65,w119],[w1,w114,w230,w29,w56,w119],[w165,w0,w1,w114,w29,w56,w119],[w165,w1,w114,w29,w56,w119],[w0,w114,w232,w29,w56,w119],[w166,w0,w1,w114,w29,w56,w119],[w166,w0,w114,w29,w56,w119],[w0,w1,w114,w29,w126,w56,w119],[w127,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w29,w56,w130,w119],[w0,w1,w114,w29,w130,w119],[w167,w0,w1,w114,w29,w56,w119],[w167,w0,w1,w114,w29,w119],[w0,w1,w114,w276,w29,w56,w119],[w0,w1,w114,w29,w56,w65,w119],[w90,w0,w1,w114,w29,w56,w119],[w206,w0,w1,w114,w29,w56,w119],[w0,w1,w114,w29,w56,w191],[w120,w0,w1,w114,w29,w56],[w0,w1,w114,w29,w56,w192],[w237,w0,w1,w114,w29,w56],[w0,w1,w2,w29,w56,w65,w214,w119],[w216,w0,w1,w2,w29,w56,w65,w119],[w0,w1,w2,w29,w56,w65,w223,w119],[w225,w0,w1,w2,w29,w56,w65,w119],[w0,w1,w2,w159,w56,w65,w119],[w0,w1,w2,w29,w56,w65,w119,w191],[w120,w0,w1,w2,w29,w56,w65,w119],[w120,w0,w1,w2,w56,w65,w119],[w0,w1,w2,w29,w56,w65,w119,w192],[w237,w0,w1,w2,w29,w56,w65,w119],[w0,w1,w2,w29,w56,w249,w65,w119],[w0,w1,w2,w29,w56,w65,w119,w190],[w247,w0,w1,w2,w29,w56,w65,w119],[w238,w0,w1,w2,w29,w56,w65,w119],[w277,w1,w2,w29,w56,w119],[w239,w1,w2,w29,w56,w119],[w0,w278,w2,w29,w56,w119],[w0,w240,w2,w29,w56,w119],[w90,w120,w0,w1,w2,w56,w119],[w90,w0,w1,w2,w29,w56,w119,w192],[w206,w0,w1,w2,w29,w56,w119,w191],[w206,w120,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w160,w119],[w0,w1,w246,w29,w56,w119],[w242,w0,w1,w2,w29,w56,w119],[w0,w1,w279,w29,w56,w119],[w0,w1,w2,w29,w56,w280,w119],[w0,w1,w2,w29,w56,w199,w119],[w0,w1,w2,w29,w56,w281,w119],[w0,w1,w248,w29,w56,w119],[w147,w0,w1,w2,w29,w56,w119],[w0,w1,w282,w29,w56,w119],[w0,w1,w2,w29,w283,w56,w119],[w0,w1,w2,w283,w56,w119],[w0,w1,w2,w284,w56,w119],[w200,w1,w2,w29,w56,w119],[w285,w1,w2,w29,w56,w119],[w0,w201,w2,w29,w56,w119],[w0,w286,w2,w29,w56,w119],[w0,w1,w2,w29,w202,w56,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 233) (nx := stop_x_7) (decHints stop_P 4662 [0xe91e3b1e55e3b1e9,0x3e01e51e81e91e55,0x6e4b2e91e51e01e5,0x93e59a5e91e4b1e5,0x1e82b81e51e89a1e,0x1e81e91e51e2b1e5,0x6b4b6b3b6b4b2e6b,0xe948e91e6b1e53b,0x5b4e81e9591e5994,0x82b81e5eb85b8eb8,0xb12b5e53e2b6e51e,0xbf7e01e512b32b32,0xe8f6f1e802e36e01,0xf1e8f13831e8a6f3,0x329fcb119f09f1f8,0xcb2bf39fcb3b80df,0xb1e94bf2e33bf2e3,0x5e93e5b1e35e01e5,0x2eb0e5beb6e5b1e3,0xcdbadba5e3bd249f,0xadb1c6bdb6b09c09,0x90b90ba0baa65f0e,0x7f57fdbadb0ea9db,0xb26639f657f81815,0xaa90fdbcc2cc49fd,0x9f4db4db4660eadb,0xba5a5a5dba69fdb5,0xb5bfdbdb133107fd,0xaa85fdb9b33db339,0xb0bdc9cdb0e0db9c,0xbaa18810b0ba0e9d,0x3433db4db41331ad,0xb6bdbad21dfdbdb4,0x7dbadb3eadb1c6bd,0xc2cc2db2662bf60e,0x4db466aadbaccdbc,0xea5a56bfdb74db,0x2e9494b03b03b04b,0xe35b8eb8eb85b84,0x1df031dff21df5bd,0x942e3435bd85f13,0x9b6f8e91e3be01e9,0xe33bf3835e81e31e,0xe3bd6bf769f59f72,0xbd03b03b3b004b07,0xb85b85a4e9594b4b,0x9bbdbd49b5b8eb8e,0x952e351e34bd85f,0x3e9a6e91e3be01e9,0xa2e34bf3835e81e3,0x5b1e0b7e30ea07fa,0x5e0b3e5b1e35e01e,0xb0e5beb6e5b0b2e3,0xe00b01e0b5e31eae,0x31e03b04b03b04b6,0x2e0b40e0b4ae0b1e,0xb5b6dfb7fb6d1e3a,0x6e31eaebfb5b7ebf,0xe34352ea5a3e33ea,0x8de9de3b1e91e342,0x789f72e079f0805e,0xde9de4b1e95e08d,0x11e6b880016e89,0xcfcdc1e81e910011,0xc4bdc3bfc4bdcfcd,0xe91e1fcdcfcdc3bf,0x5b2e85e939493948,0x7bf13e8eb85b8eb8,0xb7573e11e70e92e8,0x10b141410b150e71,0xfcdcfcdc1e81e91e,0xc4b9b3b9b4bdc1ea,0x3959395ce91e13bf,0xb85b8eb85b8e81e9,0xa9bfaa2e88bf188e,0x1bd1b49b1b9b470e,0xb151510b4e10e91e,0x80e3880079f08080,0xf2e87bf0e8eb8eb8,0x700e1010801e88b,0x6e811e804c04c04c,0x1cdb6bcb799f77e1,0xc2adb6b6bdbdb89f,0x9bfadb54db742ccc,0xb91b9bdb9db955aa,0x9cdb0ea1bdbdb99,0xaadba90b90baa09c,0xbaa7799f77818177,0xe5b1331dba770ead,0x10f9d29d10f21e03,0x5b05b5b12e010f9d,0x2e0bbf2abf2ce09e,0x84c1b3c0e5b12e01,0x1b225b05b1b4c83c,0xc1b1b3c221b3ccbf,0x3300eb0cb1b1b3c6,0x1b0e01b0ebeb1030,0x200e5b05b00e5b00,0x1b0e01b0e01b0e0,0x4c23e5b12e0d5f4e,0xb12e04c1b4c1b21b,0xe012e08c26c209e5,0xb17f25b05b1e1b12,0xd5f016c1b6c1b21,0xfd1b21bfd23e5b11,0x9e5b1101bf01fd1b,0xd31df016c2a9f21,0x3e5b110e31df00e1,0xffd2fd10f22b882b,0x5b0e12b1110ffd10,0xb82b82b89e5b2b5b,0x31df288188182b82,0xe12b2e12b11dbf2f,0xb1b1b0fb01b1bfb0,0xb141df1b225b81e5,0xbfbcb1b1bfb221bf,0x11313388eb8cb1b1,0x2b2b82b81b2bebeb,0x1e1b21b1b23e5b1b,0x2b5b80e5b0e12b11,0xb81b2b2b822b0e5b,0x12b81b2b2b81b2b2,0xe5b118811f6f1881,0xb2e12b115c2cb289,0xf25b2b5b1e1b0e12,0x1cb1bcb1b21b241d,0x1b9d23e5b0e1f6f1,0xe177f119d1b9d1b2,0x1cb2341df219e5b0,0xe1541df2e1441df1,0xe5b80fd1f80f34f0,0x80f64f021b204e23,0x5b0e1e5f1180fc2f,0xef0df821b284e23e,0xe1e8f11d1ffafd1f,0x15e5b25b5b23e5b0,0xe22e120e11e20e5b,0x21eb1cb0e2641df0,0x41df11ebeb113133,0xe21b20200e20e17,0xe21e5b25b1b2828,0x321eb1cb0e2841df,0xf70ff1febeb11313,0xf53f1e23e5b70f71,0xe1f5f1170fb4f70,0xa8f71f6af1e23e5b,0x20e5b0e1f8f1171f,0xf4e120e11e218e5b,0xbab8b8bcb0e1941d,0xd674fab26cab23e5,0x6061babadabc5f6a,0xe5b0e187f110ab1b,0xf68af8b2cb8b23,0x6861b8b00f8bb8f6,0xe5b0e109f1188b1b,0x5b5bcb5b5bebfcb8,0x1dfcb22b41df6221,0x41df22641df622c4,0xe1f41df11e41dfd,0xe127f127f0e10e5b,0xbeb11313327f1eb4,0x23e5bad00fad02fe,0x1dfad051df291fad,0x3e5b0e1d4f11ad15,0xf251df276f00f2,0x5b0e119f1100ffbf,0xf20cf215b5bebf3e,0xe127f2e12cf111c,0x2c1b8c02c08c1b2c,0xcb5b1b5c82c85c1b,0x3cf751dfcbcb225b,0xe5b951df2cb2cb2c,0xbeb113133cb1eb10,0x6c23e5b5c8ccb5ce,0xc6c8c6c8ccb2c28c,0xb23e5b0e16c11cb2,0xcb5ccb5ccb2c25cc,0xb5e5b0e1cb11cb2c,0x1dfcb2212e5bebfc,0x1b51df11cb2c22a5,0xb6ccb3e1c9f1cb3e,0xf25bebf5b1ecb6cc,0x51df2cbe51dfd51d,0x590dfcb0e1c9f11f,0x6c590df23e5bcb6c,0xdf23e5b0e1d3f112,0x5b0e129f112cb690,0xb5c0e1061df0e13e,0xe2021b206e25c8cc,0xe76c772c8c8c2c1,0x5c2c1e2821b286e2,0xe25b20e7cb772c5c,0x212cb2e2ccbe25b0,0x7e2cb22112232332,0xb8b8bcb772ccb72c,0xab22a9f6cabfab2a,0xbab62f6684fab26c,0xe4f670ab1b6061ba,0xfcbf31df8b266f76,0x38f8b2cb8b22341d,0x1b6861b8b8bd6f66,0xbc299f7639f6788b,0xfcb2b41df622bc22,0x5b2641df65b2a51d,0xf90f7261df161df,0xf6bc22ecb22cb229,0x561dfbc461df724c,0x61df66661df660e2,0xdf63633861df6167,0x1b2202001e211961,0xb22822b81e2a61df,0xe25b2e25b2b61df1,0x11223233221221f2,0xb66ab7e2ab8b8bcb,0x668b7e2776f4f67a,0x2ccbe27762bf678b,0xf66c61df74e2cb3e,0x2c08c1b2c766d61d,0xc82c85c1b2c1b8c0,0xb2ce61dfcb5b21b5,0x2c0e221fcbcb5b2c,0xc11cb732c33cbcb1,0xc8cbbf6c25c8ccb5,0x8c8ccb2c28c6c226,0xb26c78c6c6c72c6c,0xc25ccb22cb5cdbfc,0xcbcb72ccb5c5ccb2,0x2c41dfcb2e2cb75c,0x22cbcb220e2ccb2c,0x71df72f61df72cb,0xdf5e0cb72ccbcb2c,0xf0e2b102e36e0d31,0x12182e35e2b1441d,0xb51df12cff41df12,0x4cf23990df3061df,0x171df3e313f61df2,0x1eb0e18180e11e01,0xe1271df110e31eb,0xf0200e10102b061f,0xb23e10d2f092f022,0x2b24f2b48f2b86f2,0xf2561df461df29e1,0x31df5e0071dfc61d,0x1df0e2b102e36e0e,0x41df182e35e2b154,0xb127f27f1941df17,0x1dfcb3a90df3c9fc,0x71df2e3cbd61df66,0x100471df01013133,0x1eb1e181571df82e,0xe30e1671df0e1eb,0x6c0700e10102b0cb,0xbcb2b73e106c0cb0,0x1df77e12bcb2bcb2,0x95f6b6bdb6bcb776,0x6b9b6b3b9b3b3e6b,0xdba9bafc9b9bac9b,0xc9b9b2bb9bbb0e7b,0x663e6b9b6b6b7b6c,0xb6b6bb1f9b6b9b6b,0x6b9b9b69b69b0064,0xaa1cdb771dfdb1ca,0xe41c545542cccc2,0x71c61c4b6b6b556b,0xb6bc7f2e6b1c6bdb,0xc6b6b1c0e6b3b9b3,0x7c44f7cfcacfcac1,0x1c6b6bababbb1cbb,0x7c1c6bab7c0e6b,0xfc9b9bdc9badba1c,0x3eac6faa1c6b9b6b,0x289b80e7b9ba99b9,0x3ea9baa7b6cc9b9b,0x60baa55f9ba9ba66,0xdb6b9b69b69b2b2b,0xb6b6bdbdb871df1c,0x4db545542cccc2a9,0xb7db6db0baa55a0e,0xadbfcdcfcdcdbaad,0xadb0ea99b9a75f2e,0xa8b8b8db87c57f7c,0xb7cdba8b7c0eadba,0xc2ab8b8b47fdb2b2,0x6f66a5f7c1e42ccc,0xcc276677c667c7c4,0xe6f669af7c1e42cc,0xc1e476677c667c7c,0xc2cc2cc2cc2cc24b,0x4450e454bccc2ccb,0x33e60e4bc44971df,0xb1c6b0601b6ab636,0xdba2b62b1b68b1c6,0x4cf621d11d174dba,0xf6cc2cca71df6262,0xbc6460e46460e490,0x3116769b59b56544,0x9b535339b5151336,0xbdba6b1c1c6b4411,0xdf9b75462cccc2ad,0x139b35515579bb71,0xf4f2fab0e455319b,0x7d8b401b01bc4f73,0x42b1b2b1bc8faaf4,0x461df721d11d1477,0xe460e47d47d2e472,0xf7ab71337c3117c1,0xbc0e7bc77d78b7f2,0x636575bc7d6bc657,0xab8b8b7d0e4553bc,0xf6694fab723f23f7,0xf77667ab66ababe2,0xd8f66baf8b723f23,0xf66776678b668b8b,0x1dfbcbc723f66723,0xc2e60e4bc7bc6656,0x6b6b563c71df636b,0x7b7b6ea51e6b06b0,0x61df67b1d11d159b,0xb9bd71df9b27b7b6,0x60e59b5590f9bcc9,0xf9be71df49b49b46,0xb9b59b0e59b5f71d,0x339b4141339b3119,0xf6b9b6b55119b434,0x81dfa9ba1e6b081d,0xf79b429bcc9b1ea1,0x44159b449b9b281d,0x6b0e544319b139b3,0xd17b7b2ea506b06b,0x7b7b761df67b1d11,0x59b59b5660e59b55,0x6b67c1339b3119b5,0xa67c7c667c1c6b1c,0xc277c7c667cdbadb,0xe67c661d11d1cc2c,0x7c0e67c565454640,0x3669b9b664545bc6,0xc119b6381df60e9b,0xc6b9b6b09b01c9b1,0x9ba2b9b2bdb9bdb1,0x67b7b9b9b0e7bdba,0x81df9b27b7b861df,0xe9b790f9bcc9b9b4,0xdf9be71df669bcd0,0x381df69b71e9bf71,0x1c6b9b610e9b339b,0xfcc62adbdba6b1c,0x60e564581df26cc9,0x67c9b9b166544544,0xc2b62b7c67c0607c,0xe67c667c667cbc7,0xb66c71df67c0e67c,0x681df69b339b69b9,0xb9b9b781df1c9b6b,0xb9b881dfdb9ba6b6,0x1df79b29bcc9baa9,0x39b9bb71df9b9b28,0xb1c9b9b1c9b1c69b,0x17b7bdb9b9bdb9bd,0xb7b961df67b1d11d,0x10e9b669b70e9b77,0x45e3b681df69b9b1,0xc6b1e41ebb5e3b1e,0x1ebb1e41e06bacf,0xb1e45e4b1e05e43e,0x1e6b1e429cdc25e4,0x21e6b1e4dc9cdc9c,0x4c90dfcc2cca61df,0xa1e41e81e91e6b7e,0x91e41e91e2badcfc,0x5e41e82b2e81e45e,0x29cac21e0b2ba2ba,0xbac9cac9c1ea1e4,0x21ea1e45e0b1e41e,0x4d90dffb2fbb61df,0x4bc00fe47441ea7e,0x22cccc225e70e434,0xb8b8b7d0e4576657,0x667ab66ab2cccc2a,0x6678b668b2cccc27,0xcc61df722cc2cc27,0xe09b6b1e67cc22c,0x1d11ea2ba9ba0e6b,0x9b0e39b159b5511d,0x119b434339b41411,0x7b59b7b7b1ea1e6b,0x9b29b27b7bd61df6,0x466559b5cc9bcc9b,0xe5981df9b749b49b,0x1b1b001b559b59b0,0xe4611d1d11b2b2b,0x33cd5151170e3cd1,0x6b8d6bcdcd117535,0xdf727abda11f11f7,0xc2cca81df7272f61,0xd5757472e4642c7c,0x35337d515440e75c,0x2b2b1b1b001b1175,0x144bc47d11d1d11b,0xa6b78d6b1170e37d,0x7d75472cccc2a7bd,0xf2f7d445577b81df,0x7d472071df727d7d,0x11cdbdb47f4470e4,0x3f9b9ba2f1c1e41e,0xc4b9b3b9b4b1c1cc,0x901dfdb1e45e13b1,0x99b0bdbdb0bf9b9b,0x4e11e41e19db0b9b,0xe43e1eb15b1eb15b,0x15156e14e450e456,0x5b1e35e01e5b1e01,0xbeb6e5b1e35e2b1e,0x81df2a71df2eb0e5,0x3b03b3b004b05e3a,0x992b2b0b2b4b4b70,0x7b5b9b0b0b72b92b,0xb1759b5b7beb9beb,0xe053434351e35719,0xb77b71e39e2b1e3d,0x71df3737b9b9b7b7,0x9e3779b79b72e31,0xb1e31e01e41e5b1e,0x1e41e31e2b1e41e5,0x37e4eb0e5beb2e5b,0x3b04b4e01e45e01e,0x1e41e2b1e33b04b0,0x92b0b2b92b0b4e2b,0x5b2cc9b9b21e41e3,0x43e3ebcc5b9beb9b,0xe30e432e450e456e,0xe11cdbdb7d52e354,0xc9b9b1c1cf2f1c71,0xb1c4b9b3b9b4b1c1,0xb9bdbdb7ddb75e13,0xdb0b9b99b0bdbdb9,0x1eb15b1eb15bce19,0x1df9b72e1271df0e,0x39b57b81df7d9bb7,0x1514be13c81df59b,0x1e51e6b1e11ea415,0x3b6b4b6b3b6b4b6b,0xba9a0ba1e51ea5e1,0x1eb15b11e57e19a0,0xe53e16e53e1eb15b,0x1e5b1e0114140e19,0xe35e2b1e5b1e35e0,0xdf2eb0e5beb8e5b1,0x3b04b05e3cb2d71,0xb92b92b0b2b4b03b,0xeb23feb23f5b70b2,0x71c81df57d0e35b7,0xe3de043535343571,0xf723f2e71e39e2b1,0x72e3371df315f323,0x981df7f71dfe71df,0x51e01e5b1e07e37d,0x31e51ea1e5b1e31e,0xb5b0e55b551e5b1e,0x3e51e31e5eb0e5be,0xe53b04b03b04bee0,0x9a0ba9a0baea1e31,0xc72c2cbc7c1e31e5,0x5b7eb2c5b7c2c2cb,0x5e38e53e31e5eb2c,0x59e01e542e3435e5,0xbc1e31e55ea1e31e,0x31e53e31e52cbc2c,0xe31e51e45e01e51e,0x1e41e31e51e41ea1,0xb1e51e41e53e31e5,0xcacfcac1ebb02fe3,0x5ebb1e06bacfc6bf,0xdf6b2e0471df0bb0,0x102fe4b5e06b7081,0x11e6bdc9cdc9c1e,0x10011e6b11008e10,0xdcfcdc1e81e91001,0xe8de91e1adcfcafc,0x181dfa2e8571df17,0xac9c1e11e0b5e1a7,0xe1de0b1e11eaac9c,0x1fcd2a0df5e11eab,0xb73b74b2e71e1cd1,0x3a0dfcd2a0df3b74,0x70b7970b2e75e1cd,0x1f2a0df11f2a0df9,0x1eb15b1eb15b6e11,0x81df775e1671df4e,0x1573737573e10e72,0x1e15141415]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 157 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w24,w0,w1,w2,w29,w56,w119],[w0,w1,w15,w2,w29,w56,w119],[w16,w0,w1,w2,w29,w56,w119],[w21,w0,w1,w2,w29,w56,w119],[w30,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w211,w56,w119],[w31,w0,w1,w2,w29,w56,w119],[w40,w0,w1,w2,w29,w56,w119],[w113,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w99,w119],[w66,w0,w1,w2,w29,w56,w119],[w287,w0,w1,w2,w29,w56,w119],[w288,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w119,w129],[w289,w0,w1,w2,w29,w56,w119],[w220,w0,w1,w2,w29,w56,w119],[w0,w33,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w44,w56,w119],[w34,w0,w1,w2,w29,w56,w119],[w43,w0,w1,w2,w29,w56,w119],[w0,w122,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w103,w119],[w61,w0,w1,w2,w29,w56,w119],[w290,w0,w1,w2,w29,w56,w119],[w0,w291,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w56,w119,w140],[w292,w0,w1,w2,w29,w56,w119],[w229,w0,w1,w2,w29,w56,w119],[w0,w1,w114,w29,w56,w119],[w0,w1,w2,w276,w29,w56,w119],[w0,w1,w2,w29,w56,w65,w119],[w90,w0,w1,w2,w29,w56,w119],[w206,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w159,w29,w56,w119],[w0,w1,w2,w29,w56,w119,w191],[w293,w0,w1,w2,w29,w56,w119],[w120,w0,w1,w2,w29,w56,w119],[w0,w1,w2,w29,w294,w56,w119],[w0,w1,w2,w29,w56,w119,w192],[w295,w0,w1,w2,w29,w56,w119],[w237,w0,w1,w2,w29,w56,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 157) (nx := stop_x_8) (decHints stop_P 3358 [0xbeb0b5b1e0b90b0b,0xb82f0b40b5b0beb0,0xb50e0ba0b50b40e0,0xb4b0b10b30b30e0,0x4bf1f3e4b1e0b34f,0xe0b0e4b2b2e4ba2e,0xb02e0ba2e0b02f3,0x8a8630df8630df0e,0xdf80061f630df8a,0xaa1f0031f1ea63,0x2e0b9934f0b4b0ba,0x3b4b3b4b3b4b3b4b,0xb3b4b3b3b4b3ba4b,0xb90b90b90b0e93b4,0xb90b990b96b0b90,0x9495b9eb9eb95b99,0x912f0e95949b1f0e,0xa3e05e8993939095,0xe90e0b5e0a22f91f,0xf9495b9eb9eb95b1,0x950e96b95940e943,0xb0b990b0b193930e,0xb90b1e4baae4b0b4,0x990b954f0b990b90,0x6e8900b990b96b0b,0x2ba6b6ba88002b,0x1e0b90b0b6b00a2b,0xb5b0beb0beb0b5b,0xb50b40e0bb7f0b4,0xb30b30e0b50e0ba,0xb4b3b4b0b4b2e0b0,0x4b3b36f4b3b3b4b3,0xb3b3b4b3ba4b3b3b,0x8bb1e0baae0b3b04,0x1ea3e08bb8bb8bb,0x40b0e490e44b445e,0xb451e45b4eb4eb0e,0xe4b10e430e450e46,0xbbbb25e4b2e44b45,0xe4dc009c1e6b1e42,0xb00c1f2bb6bbb6b1,0xb6b006b5e4940dfb,0x3b4b3b3b4b3bf1f4,0xb2e44b4b44b43b4b,0x3b4b3b3b4b3b41f4,0x3b4acfc41ebb3b4b,0xfc6b93b0b3b93b0b,0xb3b4bbbb41e06bac,0xebbeb3b5b3beb3b5,0x46b432f40e4b3e01,0x53be9f0e3b53b040,0x1e03b3b33b33b03b,0xb4b94b94b0b4b0e4,0xb4beb4beb4b5b4b0,0x4b6b4b54b3b4b4b5,0x4b14b34b30e4b50e,0x44b4b441e4b36f2e,0xb9c1e4b6b2e4b44b,0xc1e6b49cdc4dcbbb,0x6b4c40dfbb4dc009,0x64fc40dfbb6bbb,0x4046b46b4c40dfbb,0x1e43b446b006b53f,0xb0e484f0b1e474f9,0x92f4451e45b4eb4e,0xe430e495f51e463f,0x4b3b4b3b4b3b4b00,0x3b4b3b4b44b2e43b,0xb1e41ebb3b4b3b4b,0xebb1e41e06bacfc6,0xe54b551e05e43e01,0x5eb5eb0e50b0e590,0x33e540e5a5f0e55b,0x41f6e4ba4b4b10e5,0x3f4b4b2e54b50e4b,0x1e52eabbbba0e4b7,0x850dfbb850dfa00a,0xb0094f850df1e5bb,0x2f0e5b5f55850dfb,0x4b3ba4b1e583f00a,0x3b4b3b4b3b4b3b3b,0xb2e54b4b54b53b4b,0xcafca1ebb3b4b3b4,0xb3b93b0b3b5aa5f,0x5bbbb51ebb1e093b,0xeb3b5b3beb3b5b3b,0xe3b43b56b6b53e0,0x5050e4b1e06b3b4,0xe53b3b33b33b03b,0xb94b93f94b4b0b4b,0xeb4b5b4ba3f0b4b4,0xa4f4b44b5b4beb4b,0x30e4b3b4b4b40e4b,0x55e4ba2e4b14b34b,0xbba1e4b54b54b4b5,0xa5aa5dcadcadcbb,0xb560dfbb560dfdc0,0xb2f560df56bbb5b,0x6b42f6b5560dfbb0,0x6b505b3f0052f6b5,0xb1e5c2f91e53b55,0xe55b5eb5eb0e5b4f,0xe533e540e5c5f0,0xb3b4b3ba4b3b3b4b,0x53b6b4b3b3b4b3b4,0x3b04b3b3b4b54b2e,0xebb1e01e51ea1ebb,0x1e51e01e53e01e51,0xb4b94b94b0b4b0e3,0xb4beb4beb4b5b4b0,0xb54b40e4b04b44b5,0xe4b3b4b4b50e4b04,0xbbbb14b4b0e34b3d,0x3301e6b2b9c2b9c1,0x300bb1bb1bb1bb10,0xb033003301e6b003,0xb3b4b3b3b4b3b2b4,0xb3b4b3b4b3bbb4b3,0x34b33b3b4b3b73f4,0xb6b1e2b1ebb33b3e,0xbb92e30b2e36b2b2,0xf35b3e362f3bb35e,0x6beb3eb35b3eb3d2,0x40e342e36b46fc7f,0xe2f350e352e3c4f3,0xb30b0e390e34b2e3,0x3f5b33eb3ebeb335,0x6b35340e3d5f343c,0x4b4b02e4b0e350e3,0xbbb134b2e309e4b0,0xbb11e31e6b1e2b1b,0x1e6b3e3bb1bb1bb1,0xb77f93b3b0b3b8e3,0xb5b3be5f0b3b3b93,0x3b43b5b3beb3beb3,0x87f3b53b40e3bf5f,0xb3b4b3b1e4b50e3b,0xb3b4b3b4b3b4b3b4,0x4b0e34b4b3b4b3b4,0xb6b2bac2bac1ebb3,0xbb05ebb03306bac2,0xb7d3f6b0e033d4f0,0xb43b0e4033003306,0xea1e428821e0b444,0xe40b44ac2b2b9c1,0xe4a451e45b4eb4eb,0xb41e0b10e430e450,0x28a8a1e45e0b2e40,0xa5e4d60df82b8e4f,0x41e80b0e902f0b1e,0xfca3b2e94b94dcfc,0xb490b90b1e2badc,0xb9f4f0b2e40b0b4,0x95b9488490b90b99,0x1e82b2e8eb95b9eb,0x2b42b4a405f40e0b,0x3939195906f0e959,0xb3b0e0b2ba2ba99,0xbeb0b5b0b0e44b0e,0xb50b90b0b5b0beb0,0xb30b30e0b50e0ba0,0xc889c0b54f1e0b10,0x2b2b9c1ea49cac4a,0x40b40b0b441e0bac,0x70df841e0ba2e0b,0x2b8e3f070df8a8a4,0x3f42b4a4a4070df8,0xb1e404f3b1e41eaf,0x4eb4eb0e49442af4,0xe497f16f4451e45b,0x90b10e430e4f9f51,0xbadcfca1e41e80b9,0xb40b2e490b90b1e2,0xe81e490b90b90b90,0x52ba2ba5e41e82b2,0xb6b0b0b554b53b0e,0x6b1e52e6b886b0e0,0xb5eb5eb0e50b551e,0x533e540e5a7f0e55,0xb50e0bf4f3e0b10e,0xf0e0b25f0b0b2e50,0xdf1e58870df8870d,0x5870df82b83af870,0xaf2b2b56f0e5d7f5,0xb1e80b0e9a0b1e54,0xe94b95aa5fc6bfc6,0xb90b2b6b2b6b3b2,0x50b0b50b590b90b9,0x958851e890b90b2e,0xe82b8eb95b9eb95b,0xe2ba940e9495aa51,0x9393919a5a50e0b1,0x4b1e0bdcf3b1e0b9,0xbeb0b5b0b0e5e7f,0xbf7f0b40b5b0beb,0x30b30e0b90b0b40e,0xc886b0b6b1e0b10b,0xb6b5aa5ac6bac6ba,0x50b0b555e0bac6b2,0xdf8580df1e0b50b,0x866f580df5a85858,0xa5a45fa5580df82b,0xe5a5a508f2b2b55f,0x5586f4b1e576f3b1,0xf0e55b5eb5eb0e59,0xb10e533e540e518,0x1e51e6b1e8a0b0e9,0xb990b90b90b1e6b,0x9a0b990b50b2e59a,0xb1e51e82b81e51e8,0x4b0b3b0e0b1e51e2,0xa09c09c08013e0b,0xb0b5b0b0e303300a,0x2b0b40b5b0beb0be,0x50e0ba0b50b40e0b,0xb0e30b39e0b90b0b,0x83311818181810b0,0x900b133113311ea1,0xb2e34b2e39e00b0e,0xb90b90b980b990b3,0x93e30b3990b925f0,0x35b3e396f3835e83,0xaeb3eb35b3eb3ecf,0x340e342e3aa6f28f,0x3b6f350e352e365f,0x5b30b334b0e33b3e,0xfcf5b33eb3ebeb33,0xa35340e3ef0df343,0xe00b01e0b0e350e3,0x3a9e0b1d0b0b1e39,0x3e38181818130b2e,0xe96af3b1e95e31ea,0x9eb95b90e38af4b1,0x940e938f9495b9eb,0xb991e0b50e948f95,0xdc0a0dc0dc08080,0x90b90b90b90b0330,0x30b0e30b0b90b90b,0xc6fa0e83358f17e8,0x2b061f13311331a7,0xf5bbafaaf9af05b0,0xb2f094f064f0c1,0x1df2b5bd4f0362f3,0xbe4f5bcaf901df80,0x2b66f2b3af2be3f2,0xb68f5b58f1396f31,0x5be01dfdaf5b78f5,0xfaf98f0eeb88feaf,0x24f13d6f31b8fa8f,0xe6b1eae6f1375f31,0xe51e4554b53b0e51,0x50b590e51ea1e6b1,0x5eb0e51ea1e51e45,0xc98f21e51e4eb55b,0x33e5455b90dfcc2c,0xa1e51e42e54510e5,0x21f6b90f6ba6b91f,0xf6b6bb5f546b32f4,0x4b6b3bc8f4b6b542,0xad3f6bc7f6b3bd8f,0x7f54a05f421fa90f,0xba90bf0ba545faad,0x1f4c6fa28fa91bf0,0xf90f5421f21f90f2,0x21feb90f5b21f521,0x90ffaf21feb90f5b,0xe54454521f90f21f,0x409ff8f4e8ff6f42,0xbf139f29f519f50e,0xf3b1e414bf33bf32,0x9f91e459f4b1e449,0xb4eb0e407f0b1e46,0x30e421f440e55b4e,0xbcc6ba6b22fa10e4,0x46f6b56b6b51e426,0xa5aa51e42acca76b,0xc54e90df1e47aa6f,0x90dfcc2cca8f252c,0xf55bf2e45454455e,0xe54b0e53b0e57585,0x5eb5eb0e50b0e590,0xa10e533e521f555b,0xb1e546b6b41e6b1e,0x1e54aa41ea1e6b56,0xe54f90df2c41ea5a,0xf90df2cb8ff90df1,0x1df4542e5f90df2c,0x2b031f1e56bf4d2,0xf3e44b43b0e40101,0xe41e10330052f0a2,0x55f2b56f3e40b490,0xb45b4eb0e413312b,0x451e411333e11e4e,0x6f4414450e4f21df,0x45e013311e432e4f,0x3b2e34b2e31e0400,0x1e2b42b2b411d1d1,0xd1411d492e30b2e3,0xe3d6f30a0df31d11,0x35b3eb3031df35b3,0x4d21df4e8f4eb3eb,0x50e353e310e34434,0x4b0e43b3e4131df3,0xebeb1e40b0e490e4,0xf451e479f5b44eb4,0x1e45e034450e489,0x2b1e411d1d11e31e,0xe31d11d11e41e31e,0x3b03b04b12e37e43,0x5b10b191910b14b1,0xf1510e35b1eb1eb1,0x2b0a1f0e450e17b,0x3f083f453f040101,0x4f3f2b41e103300b,0x1413312b08f2b4af,0x8f40e13324f4e141,0x433446bf5bf409ff,0x6b01010a0a133134,0x3e54b53b0e506b0,0xb590e51ea1e1033,0xb5eb0e52e13313e5,0xe51133111e5eb55,0x12e513313e5458bf,0x2e350059e01e5355,0xa2ba1a1d13b2e34b,0x192e30b2e35aa52b,0xf31d511d1d51d11d,0x39bf35b3e375f327,0xf19f5eb3eb35b3eb,0x599f340e342e3585,0xe53b3e5310e35535,0xb1e50b0e590e54b0,0x1e5abf5b55eb5ebe,0x2e517f41e5cbfbbf,0xea1aa11e31e59e03,0xd551d11d11e31e51,0x3e51e31e53e30e51,0x113b0a9f3b104b13,0x1df9110b1d31df4b,0x5b1f31df0b1191e3,0x1dbf1415b1eb1eb1,0x106b0a0e50e340e,0x33056b0506b06b01,0x315aa52ba2ba1e10,0x33e6f0e151152e13,0x35513315729f50e1,0x3553]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 41 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w29,w56,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 41) (nx := stop_x_9) (decHints stop_P 49 [0x1eeb02ff1f34f82f,0xf12fb1fa1f31f61f,0x6fb7f54f43f22f91,0x9f32f41f1eebc1f3,0x92f84f74f53f64fe,0x6eeb73fa5f95f63f,0x83fa2fb5f1eeb94f,0xf42fb2fa4fa3f93f,0xb4fc2fb3f52]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xf808f00f888800ee
def wit : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [8, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 19) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130708__k13

theorem PEqualNP.Outside.V_meta_130708__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872799070725603566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872799070725603566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130708__k13.upper, PEqualNP.Outside.V_meta_130708__k13.lower⟩
