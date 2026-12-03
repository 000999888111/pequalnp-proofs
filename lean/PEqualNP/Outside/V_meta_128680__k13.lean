import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128680__k13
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
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool × KwD
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1, q)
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
  r1.1 && (bif q.2.2.2.2.2.2.2.2.1 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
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

theorem live_agree {u T k S} (h : Live u T k S) {r s : Row}
    (ag : ∀ t ∈ S, bit r t = bit s t) : bit r T = bit s T :=
  Classical.byContradiction fun hne => by
    obtain ⟨a, ha, hd⟩ := live_row_difference h hne
    exact hd (ag a ha)
def n2aG (d : Nat) (x y : Bool) : Bool :=
  if d = 0 then x && y else if d = 1 then x || y else if d = 2 then x && !y else !x && y
theorem bit_n2aG (i : Row) (d : Nat) (a b : Sig) : bit i (bin d a b) = n2aG d (bit i a) (bit i b) := bit_bin i d a b
theorem n2a_four {X1 Y1 X2 Y2 : Bool} (h1 : X1 ≠ Y1) (h2 : X2 ≠ Y2) (s : X1 = X2) :
    (X1 = false ∧ Y1 = true ∧ X2 = false ∧ Y2 = true) ∨ (X1 = true ∧ Y1 = false ∧ X2 = true ∧ Y2 = false) := by
  revert h1 h2 s; cases X1 <;> cases Y1 <;> cases X2 <;> cases Y2 <;> decide
theorem n2a_dirA (d : Nat) (x y : Bool) (hx : n2aG d false x ≠ n2aG d true x) (hy : n2aG d false y ≠ n2aG d true y) :
    n2aG d false x = n2aG d false y := by
  unfold n2aG at *; split_ifs at hx hy ⊢ <;> revert hx hy <;> cases x <;> cases y <;> decide
theorem n2a_dirB (d : Nat) (x y : Bool) (hx : n2aG d x false ≠ n2aG d x true) (hy : n2aG d y false ≠ n2aG d y true) :
    n2aG d x false = n2aG d y false := by
  unfold n2aG at *; split_ifs at hx hy ⊢ <;> revert hx hy <;> cases x <;> cases y <;> decide
theorem live_unate_bit {u T k S} (h : Live u T k S) : S.card = k + 1 →
    ∀ w ∈ S, ∀ p q p' q' : Row, (∀ t ∈ S, t ≠ w → bit p t = bit q t) → (∀ t ∈ S, t ≠ w → bit p' t = bit q' t) →
    bit p w = false → bit q w = true → bit p' w = false → bit q' w = true →
    bit p T = false → bit q T = true → bit p' T = true → bit q' T = false → False := by
  induction h using Live.ind with
  | stop hp =>
    intro _ w hw p q p' q' _ _ _ _ wp' _ _ _ tp' _
    rw [Finset.mem_singleton.mp hw] at wp'
    exact Bool.false_ne_true (wp'.symm.trans tp')
  | @binary k U a b d hd ha hb hab hf tail ih =>
    intro tight w hw p q p' q' e1 e2 wp wq wp' wq' tp tq tp' tq'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have sc := live_size tail
    rw [Finset.card_insert_of_notMem hu] at sc
    have c1 := Finset.card_insert_le b U
    have aU : a ∉ insert b U := fun hm => by rw [Finset.card_insert_of_mem hm] at tight; omega
    have bU : b ∉ U := fun hm => by
      rw [Finset.card_insert_of_notMem aU, Finset.card_insert_of_mem hm] at tight; omega
    rw [Finset.card_insert_of_notMem aU, Finset.card_insert_of_notMem bU] at tight
    have hI := ih (by rw [Finset.card_insert_of_notMem hu]; omega)
    have mU : ∀ t ∈ U, t ∈ insert a (insert b U) := fun t ht =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    have cE : ∀ P Q : Row, (∀ t ∈ U, bit P t = bit Q t) → ∀ t ∈ insert (bin d a b) U, t ≠ bin d a b →
        bit P t = bit Q t := fun P Q hU t ht hne => hU t ((Finset.mem_insert.mp ht).resolve_left hne)
    have fin : ∀ P Q P' Q' : Row, (∀ t ∈ U, bit P t = bit Q t) → (∀ t ∈ U, bit P' t = bit Q' t) →
        bit P (bin d a b) = false → bit Q (bin d a b) = true → bit P' (bin d a b) = false →
        bit Q' (bin d a b) = true → bit P T = false → bit Q T = true → bit P' T = true → bit Q' T = false →
        False := fun P Q P' Q' u1 u2 =>
      hI _ (Finset.mem_insert_self _ _) P Q P' Q' (cE P Q u1) (cE P' Q' u2)
    have zd : ∀ P Q : Row, (∀ t ∈ U, bit P t = bit Q t) → bit P T ≠ bit Q T →
        bit P (bin d a b) ≠ bit Q (bin d a b) := fun P Q hU hT hz => hT (live_agree tail fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | htU
      · exact hz
      · exact hU t htU)
    have tne : bit p T ≠ bit q T := by rw [tp, tq]; decide
    have tne' : bit p' T ≠ bit q' T := by rw [tp', tq']; decide
    rcases Finset.mem_insert.mp hw with hwa | hw'
    · rw [hwa] at e1 e2 wp wq wp' wq'
      have nA : ∀ t ∈ U, t ≠ a := by rintro t ht rfl; exact aU (Finset.mem_insert_of_mem ht)
      have u1 : ∀ t ∈ U, bit p t = bit q t := fun t ht => e1 t (mU t ht) (nA t ht)
      have u2 : ∀ t ∈ U, bit p' t = bit q' t := fun t ht => e2 t (mU t ht) (nA t ht)
      have eb := e1 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Ne.symm hab)
      have eb' := e2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Ne.symm hab)
      have z1 := zd p q u1 tne
      have z2 := zd p' q' u2 tne'
      rw [bit_n2aG, bit_n2aG, wp, wq, eb] at z1
      rw [bit_n2aG, bit_n2aG, wp', wq', eb'] at z2
      rcases n2a_four z1 z2 (n2a_dirA d _ _ z1 z2) with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
      · exact fin p q p' q' u1 u2 (by rw [bit_n2aG, wp, eb]; exact a1) (by rw [bit_n2aG, wq]; exact a2)
          (by rw [bit_n2aG, wp', eb']; exact a3) (by rw [bit_n2aG, wq']; exact a4) tp tq tp' tq'
      · exact fin q' p' q p (fun t ht => (u2 t ht).symm) (fun t ht => (u1 t ht).symm)
          (by rw [bit_n2aG, wq']; exact a4) (by rw [bit_n2aG, wp', eb']; exact a3)
          (by rw [bit_n2aG, wq]; exact a2) (by rw [bit_n2aG, wp, eb]; exact a1) tq' tp' tq tp
    rcases Finset.mem_insert.mp hw' with hwb | hwU
    · rw [hwb] at e1 e2 wp wq wp' wq'
      have nB : ∀ t ∈ U, t ≠ b := by rintro t ht rfl; exact bU ht
      have u1 : ∀ t ∈ U, bit p t = bit q t := fun t ht => e1 t (mU t ht) (nB t ht)
      have u2 : ∀ t ∈ U, bit p' t = bit q' t := fun t ht => e2 t (mU t ht) (nB t ht)
      have ea := e1 a (Finset.mem_insert_self _ _) hab
      have ea' := e2 a (Finset.mem_insert_self _ _) hab
      have z1 := zd p q u1 tne
      have z2 := zd p' q' u2 tne'
      rw [bit_n2aG, bit_n2aG, wp, wq, ea] at z1
      rw [bit_n2aG, bit_n2aG, wp', wq', ea'] at z2
      rcases n2a_four z1 z2 (n2a_dirB d _ _ z1 z2) with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
      · exact fin p q p' q' u1 u2 (by rw [bit_n2aG, wp, ea]; exact a1) (by rw [bit_n2aG, wq]; exact a2)
          (by rw [bit_n2aG, wp', ea']; exact a3) (by rw [bit_n2aG, wq']; exact a4) tp tq tp' tq'
      · exact fin q' p' q p (fun t ht => (u2 t ht).symm) (fun t ht => (u1 t ht).symm)
          (by rw [bit_n2aG, wq']; exact a4) (by rw [bit_n2aG, wp', ea']; exact a3)
          (by rw [bit_n2aG, wq]; exact a2) (by rw [bit_n2aG, wp, ea]; exact a1) tq' tp' tq tp
    · have wa : w ≠ a := by rintro rfl; exact aU hw'
      have wb : w ≠ b := by rintro rfl; exact bU hwU
      have zA : ∀ P Q : Row, (∀ t ∈ insert a (insert b U), t ≠ w → bit P t = bit Q t) →
          ∀ t ∈ insert (bin d a b) U, t ≠ w → bit P t = bit Q t := fun P Q e t ht hne => by
        rcases Finset.mem_insert.mp ht with rfl | htU
        · rw [bit_n2aG, bit_n2aG, e a (Finset.mem_insert_self _ _) (Ne.symm wa),
            e b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Ne.symm wb)]
        · exact e t (mU t htU) hne
      exact hI w (Finset.mem_insert_of_mem hwU) p q p' q' (zA p q e1) (zA p' q' e2) wp wq wp' wq' tp tq tp' tq'
theorem live_unate {u : Bool} {T : Sig} {k : Nat} {S : Finset Sig}
    (h : Live u T k S) (tight : S.card = k + 1) (w : Sig) (hw : w ∈ S) (p q p' q' : Fin 64)
    (e1 : ∀ t ∈ S, t ≠ w → t.getLsbD p = t.getLsbD q) (e2 : ∀ t ∈ S, t ≠ w → t.getLsbD p' = t.getLsbD q')
    (w1 : w.getLsbD p = false ∧ w.getLsbD q = true) (w2 : w.getLsbD p' = false ∧ w.getLsbD q' = true)
    (t1 : T.getLsbD p = false ∧ T.getLsbD q = true) (t2 : T.getLsbD p' = true ∧ T.getLsbD q' = false) : False :=
  live_unate_bit h tight w hw p q p' q' e1 e2 w1.1 w1.2 w2.1 w2.2 t1.1 t1.2 t2.1 t2.2
def n2aK1 (p q p' q' x : Nat) : Bool := x.testBit p == x.testBit q && x.testBit p' == x.testBit q'
def n2aK2 (p q p' q' x : Nat) : Bool := !x.testBit p && x.testBit q && !x.testBit p' && x.testBit q'
def n2aChk (T : Nat) (kid : List Nat) (p q p' q' : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.blt p' 64 && Nat.blt q' 64 &&
  !T.testBit p && T.testBit q && T.testBit p' && !T.testBit q' &&
  kid.all (fun x => n2aK1 p q p' q' x || n2aK2 p q p' q' x) &&
  Nat.beq (kid.filter (n2aK2 p q p' q')).length 1
theorem n2a_sound {u : Bool} {T k : Nat} {kid : List Nat} {p q p' q' : Nat}
    (nd : (kid.map W).Nodup) (tight : kid.length = k + 1)
    (h : n2aChk T kid p q p' q' = true) : Impossible u (W T) k (kid.map W).toFinset := by
  simp only [n2aChk, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hp'⟩, hq'⟩, tp⟩, tq⟩, tp'⟩, tq'⟩, hall⟩, hone⟩ := h
  obtain ⟨w, hwf⟩ : ∃ w, kid.filter (n2aK2 p q p' q') = [w] := by
    revert hone
    cases kid.filter (n2aK2 p q p' q') with
    | nil => intro h; exact absurd h (by decide)
    | cons w r => cases r with
      | nil => intro _; exact ⟨w, rfl⟩
      | cons _ _ => intro h; simp only [List.length_cons] at h; omega
  have wm := List.mem_filter.mp (hwf ▸ List.mem_singleton_self w)
  have uq : ∀ x ∈ kid, n2aK2 p q p' q' x = true → x = w := fun x hx h2 =>
    List.mem_singleton.mp (hwf ▸ List.mem_filter.mpr ⟨hx, h2⟩)
  have card : (kid.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, tight]
  have eq : ∀ P Q : Row, (∀ x, n2aK1 p q p' q' x = true → x.testBit P.val = x.testBit Q.val) →
      ∀ t ∈ (kid.map W).toFinset, t ≠ W w → bit P t = bit Q t := by
    intro P Q f t ht hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    rw [bit_W, bit_W]
    rcases hall x hx with h1 | h2
    · exact f x h1
    · exact absurd (congrArg W (uq x hx h2)) hne
  have k2 := wm.2
  simp only [n2aK2, Bool.and_eq_true, Bool.not_eq_true'] at k2
  intro k' hk' run
  have sz := live_size run
  rw [card] at sz
  obtain rfl : k' = k := by omega
  refine live_unate_bit run card (W w) (List.mem_toFinset.mpr (List.mem_map_of_mem wm.1))
    ⟨p, hp⟩ ⟨q, hq⟩ ⟨p', hp'⟩ ⟨q', hq'⟩ (eq _ _ fun x h => ?_) (eq _ _ fun x h => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [bit_W, k2, tp, tq, tp', tq']
  · simp only [n2aK1, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  · simp only [n2aK1, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

def n2cE (S : Finset Sig) (T w : Sig) (p q : Row) : Prop :=
  (∀ t ∈ S, t ≠ w → bit p t = bit q t) ∧ bit p w ≠ bit q w ∧ bit p T ≠ bit q T
def n2cS (T w : Sig) (p : Row) : Bool := bit p w == bit p T
def n2cBin (S : Finset Sig) (T w : Sig) : Prop :=
  ∃ p q p' q' : Row, n2cE S T w p q ∧ n2cE S T w p' q' ∧ n2cS T w p ≠ n2cS T w p'
def n2cCor (S : Finset Sig) (T w1 w2 : Sig) (p1 q1 p2 q2 : Row) : Prop :=
  n2cE S T w1 p1 q1 ∧ n2cE S T w2 p2 q2 ∧ ∀ t ∈ S, t ≠ w1 → t ≠ w2 → bit p1 t = bit p2 t
private theorem n2c_nf {x y : Bool} (h : x ≠ y) (hx : x = false) : y = true := by
  subst hx; revert h; cases y <;> decide
private theorem n2c_flip (a b c d : Bool) (h1 : a ≠ b) (h2 : c ≠ d) : (a == c) = (b == d) := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> cases d <;> decide
private theorem n2c_b1 (v1 z1 t1 v2 z2 t2 : Bool) (h1 : (v1 == z1) = (v2 == z2)) (h2 : (z1 == t1) = (z2 == t2)) :
    (v1 == t1) = (v2 == t2) := by
  revert h1 h2; cases v1 <;> cases z1 <;> cases t1 <;> cases v2 <;> cases z2 <;> cases t2 <;> decide
private theorem n2c_b2 (v1 z1 t1 v2 z2 t2 s1 s2 : Bool) (h1 : (v1 == z1) = (v2 == z2))
    (h2 : ((z1 == t1) == s1) = ((z2 == t2) == s2)) : ((v1 == t1) == s1) = ((v2 == t2) == s2) := by
  revert h1 h2; cases v1 <;> cases z1 <;> cases t1 <;> cases v2 <;> cases z2 <;> cases t2 <;> cases s1 <;> cases s2 <;> decide
private theorem n2c_L (a z t b z' t' : Bool) (h : (z == t) = (z' == t')) :
    ((a == t) == (b == t')) = ((a == z) == (b == z')) := by
  revert h; cases a <;> cases z <;> cases t <;> cases b <;> cases z' <;> cases t' <;> decide
private theorem n2c_sig (z1 z2 z3 t1 t2 t3 : Bool) (d1 : z1 = z2 → t1 = t2) (d2 : z1 = z3 → t1 = t3) (hz : z2 ≠ z3)
    (ht : t2 ≠ t3) : (z1 == t1) = (z2 == t2) := by
  revert d1 d2 hz ht; cases z1 <;> cases z2 <;> cases z3 <;> cases t1 <;> cases t2 <;> cases t3 <;> decide
private theorem n2c_sw (x y x' y' : Bool) (h : (y == x) = (y' == x')) : (x == y) = (x' == y') := by
  revert h; cases x <;> cases y <;> cases x' <;> cases y' <;> decide
private theorem n2c_epsA (d : Nat) (a1 a2 b1 a3 a4 b3 : Bool) (h1 : a1 ≠ a2) (h2 : n2aG d a1 b1 ≠ n2aG d a2 b1)
    (h3 : a3 ≠ a4) (h4 : n2aG d a3 b3 ≠ n2aG d a4 b3) : (a1 == n2aG d a1 b1) = (a3 == n2aG d a3 b3) := by
  unfold n2aG at *; split_ifs at h2 h4 ⊢ <;> revert h1 h2 h3 h4 <;>
    cases a1 <;> cases a2 <;> cases b1 <;> cases a3 <;> cases a4 <;> cases b3 <;> decide
private theorem n2c_epsB (d : Nat) (b1 b2 a1 b3 b4 a3 : Bool) (h1 : b1 ≠ b2) (h2 : n2aG d a1 b1 ≠ n2aG d a1 b2)
    (h3 : b3 ≠ b4) (h4 : n2aG d a3 b3 ≠ n2aG d a3 b4) : (b1 == n2aG d a1 b1) = (b3 == n2aG d a3 b3) := by
  unfold n2aG at *; split_ifs at h2 h4 ⊢ <;> revert h1 h2 h3 h4 <;>
    cases b1 <;> cases b2 <;> cases a1 <;> cases b3 <;> cases b4 <;> cases a3 <;> decide
theorem n2c_unate {u T k S} (h : Live u T k S) (tight : S.card = k + 1) {w : Sig} (hw : w ∈ S) {p q p' q' : Row}
    (e : n2cE S T w p q) (e' : n2cE S T w p' q') : n2cS T w p = n2cS T w p' := by
  have ori : ∀ p q, n2cE S T w p q → ∃ P Q, n2cE S T w P Q ∧ bit P w = false ∧ n2cS T w P = n2cS T w p := by
    intro p q e
    cases hb : bit p w
    · exact ⟨p, q, e, hb, rfl⟩
    · refine ⟨q, p, ⟨fun t ht hne => (e.1 t ht hne).symm, Ne.symm e.2.1, Ne.symm e.2.2⟩, ?_, ?_⟩
      · have := e.2.1; rw [hb] at this; revert this; cases bit q w <;> decide
      · exact n2c_flip _ _ _ _ (Ne.symm e.2.1) (Ne.symm e.2.2)
  obtain ⟨P, Q, E, hP, sP⟩ := ori p q e
  obtain ⟨P', Q', E', hP', sP'⟩ := ori p' q' e'
  rw [← sP, ← sP']
  have hQ := n2c_nf E.2.1 hP
  have hQ' := n2c_nf E'.2.1 hP'
  have key : ∀ P Q P' Q' : Row, n2cE S T w P Q → n2cE S T w P' Q' → bit P w = false → bit Q w = true →
      bit P' w = false → bit Q' w = true → bit P T = false → bit P' T = true → False :=
    fun P Q P' Q' E E' a1 a2 a3 a4 t1 t3 => live_unate_bit h tight w hw P Q P' Q' E.1 E'.1 a1 a2 a3 a4 t1
      (n2c_nf E.2.2 t1) t3 (by have := E'.2.2; rw [t3] at this; revert this; cases bit Q' T <;> decide)
  unfold n2cS; rw [hP, hP']
  cases h1 : bit P T <;> cases h2 : bit P' T
  · rfl
  · exact (key P Q P' Q' E E' hP hQ hP' hQ' h1 h2).elim
  · exact (key P' Q' P Q E' E hP' hQ' hP hQ h2 h1).elim
  · rfl
theorem n2c_nobin {u T k S w} (h : Live u T k S) (tight : S.card = k + 1) (hw : w ∈ S) (B : n2cBin S T w) :
    False := by
  obtain ⟨p, q, p', q', e, e', hs⟩ := B; exact hs (n2c_unate h tight hw e e')
private theorem n2c_ztr {u T k} {S S' : Finset Sig} {z v : Sig} {p q : Row} (h : Live u T k S')
    (hz : ∀ t ∈ S', t ≠ z → t ∈ S ∧ t ≠ v) (e : n2cE S T v p q) : n2cE S' T z p q := by
  have ag : ∀ t ∈ S', t ≠ z → bit p t = bit q t := fun t ht hne => e.1 t (hz t ht hne).1 (hz t ht hne).2
  refine ⟨ag, fun hzz => e.2.2 (live_agree h fun t ht => ?_), e.2.2⟩
  by_cases htz : t = z
  · rw [htz]; exact hzz
  · exact ag t ht htz
private theorem n2c_wtr {T : Sig} {S S' : Finset Sig} {z w : Sig} {p q : Row} (hz : ∀ t ∈ S', t ≠ z → t ∈ S)
    (zz : bit p z = bit q z) (e : n2cE S T w p q) : n2cE S' T w p q :=
  ⟨fun t ht hne => by
    by_cases htz : t = z
    · rw [htz]; exact zz
    · exact e.1 t (hz t ht htz) hne, e.2.1, e.2.2⟩
private theorem n2c_bintr {T : Sig} {S S' : Finset Sig} {v z : Sig} (tr : ∀ p q, n2cE S T v p q → n2cE S' T z p q)
    (fol : ∀ p q p' q', n2cE S T v p q → n2cE S T v p' q' → (bit p v == bit p z) = (bit p' v == bit p' z))
    (B : n2cBin S T v) : n2cBin S' T z := by
  obtain ⟨p, q, p', q', e, e', hs⟩ := B
  refine ⟨p, q, p', q', tr p q e, tr p' q' e', fun hh => hs ?_⟩
  unfold n2cS at hh ⊢; exact n2c_b1 _ _ _ _ _ _ (fol p q p' q' e e') hh
private theorem n2c_bmap {T : Sig} {S S' : Finset Sig} {w : Sig} (tr : ∀ p q, n2cE S T w p q → n2cE S' T w p q)
    (B : n2cBin S T w) : n2cBin S' T w :=
  let ⟨p, q, p', q', e, e', hs⟩ := B; ⟨p, q, p', q', tr _ _ e, tr _ _ e', hs⟩
private theorem n2c_corsw {S : Finset Sig} {T w1 w2 : Sig} {p1 q1 p2 q2 : Row} (C : n2cCor S T w1 w2 p1 q1 p2 q2) :
    n2cCor S T w2 w1 p2 q2 p1 q1 := ⟨C.2.1, C.1, fun t ht h2 h1 => (C.2.2 t ht h1 h2).symm⟩
private theorem n2c_folA {S : Finset Sig} {T a b : Sig} {d : Nat} {p q p' q' : Row} (hb : b ∈ S) (hab : a ≠ b)
    (e : n2cE S T a p q) (e' : n2cE S T a p' q') (zd : bit p (bin d a b) ≠ bit q (bin d a b))
    (zd' : bit p' (bin d a b) ≠ bit q' (bin d a b)) :
    (bit p a == bit p (bin d a b)) = (bit p' a == bit p' (bin d a b)) := by
  have eb := e.1 b hb (Ne.symm hab)
  have eb' := e'.1 b hb (Ne.symm hab)
  rw [bit_n2aG, bit_n2aG, ← eb] at zd
  rw [bit_n2aG, bit_n2aG, ← eb'] at zd'
  rw [bit_n2aG, bit_n2aG]
  exact n2c_epsA d _ _ _ _ _ _ e.2.1 zd e'.2.1 zd'
private theorem n2c_folB {S : Finset Sig} {T a b : Sig} {d : Nat} {p q p' q' : Row} (ha : a ∈ S) (hab : a ≠ b)
    (e : n2cE S T b p q) (e' : n2cE S T b p' q') (zd : bit p (bin d a b) ≠ bit q (bin d a b))
    (zd' : bit p' (bin d a b) ≠ bit q' (bin d a b)) :
    (bit p b == bit p (bin d a b)) = (bit p' b == bit p' (bin d a b)) := by
  have ea := e.1 a ha hab
  have ea' := e'.1 a ha hab
  rw [bit_n2aG, bit_n2aG, ← ea] at zd
  rw [bit_n2aG, bit_n2aG, ← ea'] at zd'
  rw [bit_n2aG, bit_n2aG]
  exact n2c_epsB d _ _ _ _ _ _ e.2.1 zd e'.2.1 zd'
theorem live_two_binate {u T k S} (h : Live u T k S) : S.card = k → ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 →
    n2cBin S T w1 → n2cBin S T w2 → ∀ pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 : Row,
    n2cCor S T w1 w2 pA1 qA1 pA2 qA2 → n2cCor S T w1 w2 pB1 qB1 pB2 qB2 →
    (n2cS T w1 pA1 == n2cS T w2 pA2) = (n2cS T w1 pB1 == n2cS T w2 pB2) := by
  induction h using Live.ind with
  | stop hp => intro hc; rw [Finset.card_singleton] at hc; exact absurd hc (by decide)
  | @binary k U a b d hd ha hb hab hf tail ih =>
    intro hc w1 h1 w2 h2 n12 B1 B2 pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 CA CB
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have sc := live_size tail
    rw [Finset.card_insert_of_notMem hu] at sc
    have aS : a ∈ insert a (insert b U) := Finset.mem_insert_self _ _
    have bS : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have mU : ∀ t ∈ U, t ∈ insert a (insert b U) := fun t ht =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    have hzU : ∀ t ∈ insert (bin d a b) U, t ≠ bin d a b → t ∈ U := fun t ht hne =>
      (Finset.mem_insert.mp ht).resolve_left hne
    have zS : bin d a b ∈ insert (bin d a b) U := Finset.mem_insert_self _ _
    have zag : ∀ p q : Row, bit p a = bit q a → bit p b = bit q b → bit p (bin d a b) = bit q (bin d a b) :=
      fun p q e1 e2 => by rw [bit_n2aG, bit_n2aG, e1, e2]
    have trW : ∀ w p q, w ≠ a → w ≠ b → n2cE (insert a (insert b U)) T w p q →
        n2cE (insert (bin d a b) U) T w p q := fun w p q wa wb e =>
      n2c_wtr (fun t ht hne => mU t (hzU t ht hne)) (zag p q (e.1 a aS (Ne.symm wa)) (e.1 b bS (Ne.symm wb))) e
    have trA : a ∉ U → ∀ p q, n2cE (insert a (insert b U)) T a p q → n2cE (insert (bin d a b) U) T (bin d a b) p q :=
      fun haU p q e => n2c_ztr tail (fun t ht hne => ⟨mU t (hzU t ht hne), fun (hta : t = a) => haU (hta ▸ hzU t ht hne)⟩) e
    have trB : b ∉ U → ∀ p q, n2cE (insert a (insert b U)) T b p q → n2cE (insert (bin d a b) U) T (bin d a b) p q :=
      fun hbU p q e => n2c_ztr tail (fun t ht hne => ⟨mU t (hzU t ht hne), fun (htb : t = b) => hbU (htb ▸ hzU t ht hne)⟩) e
    have folA : a ∉ U → ∀ p q p' q', n2cE (insert a (insert b U)) T a p q → n2cE (insert a (insert b U)) T a p' q' →
        (bit p a == bit p (bin d a b)) = (bit p' a == bit p' (bin d a b)) := fun haU p q p' q' e e' =>
      n2c_folA bS hab e e' (trA haU p q e).2.1 (trA haU p' q' e').2.1
    have folB : b ∉ U → ∀ p q p' q', n2cE (insert a (insert b U)) T b p q → n2cE (insert a (insert b U)) T b p' q' →
        (bit p b == bit p (bin d a b)) = (bit p' b == bit p' (bin d a b)) := fun hbU p q p' q' e e' =>
      n2c_folB aS hab e e' (trB hbU p q e).2.1 (trB hbU p' q' e').2.1
    have nbU : (insert (bin d a b) U).card = k + 1 → ∀ w ∈ U, w ≠ a → w ≠ b →
        n2cBin (insert a (insert b U)) T w → False := fun tt w hw wa wb B =>
      n2c_nobin tail tt (Finset.mem_insert_of_mem hw) (n2c_bmap (fun p q e => trW w p q wa wb e) B)
    have nbA : (insert (bin d a b) U).card = k + 1 → a ∉ U → n2cBin (insert a (insert b U)) T a → False :=
      fun tt haU B => n2c_nobin tail tt zS (n2c_bintr (trA haU) (folA haU) B)
    have nbB : (insert (bin d a b) U).card = k + 1 → b ∉ U → n2cBin (insert a (insert b U)) T b → False :=
      fun tt hbU B => n2c_nobin tail tt zS (n2c_bintr (trB hbU) (folB hbU) B)
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · rw [Finset.card_insert_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_mem hbU] at hc; omega
    · rw [Finset.card_insert_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hc
      have tt : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem hu]; omega
      have nb : ∀ w ∈ insert a (insert b U), w ≠ a → n2cBin (insert a (insert b U)) T w → False := by
        intro w hw wa B
        rcases Finset.mem_insert.mp hw with hh | hw'
        · exact wa hh
        rcases Finset.mem_insert.mp hw' with hh | hwU
        · rw [hh] at B; exact nbB tt hbU B
        · exact nbU tt w hwU wa (fun hh => hbU (hh ▸ hwU)) B
      by_cases w1a : w1 = a
      · exact (nb w2 h2 (fun hh => n12 (w1a.trans hh.symm)) B2).elim
      · exact (nb w1 h1 w1a B1).elim
    · have aU' : a ∉ insert b U := fun hm => (Finset.mem_insert.mp hm).elim hab haU
      rw [Finset.card_insert_of_notMem aU', Finset.card_insert_of_mem hbU] at hc
      have tt : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem hu]; omega
      have nb : ∀ w ∈ insert a (insert b U), w ≠ b → n2cBin (insert a (insert b U)) T w → False := by
        intro w hw wb B
        rcases Finset.mem_insert.mp hw with hh | hw'
        · rw [hh] at B; exact nbA tt haU B
        rcases Finset.mem_insert.mp hw' with hh | hwU
        · exact wb hh
        · exact nbU tt w hwU (fun hh => haU (hh ▸ hwU)) wb B
      by_cases w1b : w1 = b
      · exact (nb w2 h2 (fun hh => n12 (w1b.trans hh.symm)) B2).elim
      · exact (nb w1 h1 w1b B1).elim
    · have aU' : a ∉ insert b U := fun hm => (Finset.mem_insert.mp hm).elim hab haU
      rw [Finset.card_insert_of_notMem aU', Finset.card_insert_of_notMem hbU] at hc
      have hI := ih (by rw [Finset.card_insert_of_notMem hu]; omega)
      have c1 : ∀ v w, v ∈ insert a (insert b U) → w ∈ U → v ≠ w → n2cBin (insert a (insert b U)) T v →
          n2cBin (insert a (insert b U)) T w → ∀ pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 : Row,
          n2cCor (insert a (insert b U)) T v w pA1 qA1 pA2 qA2 → n2cCor (insert a (insert b U)) T v w pB1 qB1 pB2 qB2 →
          (n2cS T v pA1 == n2cS T w pA2) = (n2cS T v pB1 == n2cS T w pB2) := by
        intro v w hv hw nvw Bv Bw pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 CA CB
        have wa : w ≠ a := fun hh => haU (hh ▸ hw)
        have wb : w ≠ b := fun hh => hbU (hh ▸ hw)
        have Bw' := n2c_bmap (fun p q e => trW w p q wa wb e) Bw
        have wS : w ∈ insert (bin d a b) U := Finset.mem_insert_of_mem hw
        have zw : bin d a b ≠ w := fun hh => hu (hh ▸ hw)
        have br : (∀ p q, n2cE (insert a (insert b U)) T v p q → n2cE (insert (bin d a b) U) T (bin d a b) p q) →
            (∀ p q p' q', n2cE (insert a (insert b U)) T v p q → n2cE (insert a (insert b U)) T v p' q' →
              (bit p v == bit p (bin d a b)) = (bit p' v == bit p' (bin d a b))) → (∀ t ∈ U, t ≠ v) →
            (n2cS T v pA1 == n2cS T w pA2) = (n2cS T v pB1 == n2cS T w pB2) := by
          intro tr fol nU
          have cor : ∀ p1 q1 p2 q2, n2cCor (insert a (insert b U)) T v w p1 q1 p2 q2 →
              n2cCor (insert (bin d a b) U) T (bin d a b) w p1 q1 p2 q2 := fun p1 q1 p2 q2 C =>
            ⟨tr _ _ C.1, trW w _ _ wa wb C.2.1,
              fun t ht hz hw2 => C.2.2 t (mU t (hzU t ht hz)) (nU t (hzU t ht hz)) hw2⟩
          have r := hI _ zS w wS zw (n2c_bintr tr fol Bv) Bw' pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2
            (cor _ _ _ _ CA) (cor _ _ _ _ CB)
          unfold n2cS at r ⊢
          exact n2c_b2 _ _ _ _ _ _ _ _ (fol _ _ _ _ CA.1 CB.1) r
        rcases Finset.mem_insert.mp hv with hva | hv'
        · subst hva; exact br (trA haU) (folA haU) (fun t ht hh => haU (hh ▸ ht))
        rcases Finset.mem_insert.mp hv' with hvb | hvU
        · subst hvb; exact br (trB hbU) (folB hbU) (fun t ht hh => hbU (hh ▸ ht))
        · have va : v ≠ a := fun hh => haU (hh ▸ hvU)
          have vb : v ≠ b := fun hh => hbU (hh ▸ hvU)
          have cor : ∀ p1 q1 p2 q2, n2cCor (insert a (insert b U)) T v w p1 q1 p2 q2 →
              n2cCor (insert (bin d a b) U) T v w p1 q1 p2 q2 := fun p1 q1 p2 q2 C =>
            ⟨trW v _ _ va vb C.1, trW w _ _ wa wb C.2.1, fun t ht h1 h2 => by
              by_cases htz : t = bin d a b
              · rw [htz]; exact zag _ _ (C.2.2 a aS (Ne.symm va) (Ne.symm wa)) (C.2.2 b bS (Ne.symm vb) (Ne.symm wb))
              · exact C.2.2 t (mU t (hzU t ht htz)) h1 h2⟩
          exact hI v (Finset.mem_insert_of_mem hvU) w wS nvw (n2c_bmap (fun p q e => trW v p q va vb e) Bv) Bw'
            pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 (cor _ _ _ _ CA) (cor _ _ _ _ CB)
      have c2 : ∀ pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 : Row, n2cCor (insert a (insert b U)) T a b pA1 qA1 pA2 qA2 →
          n2cCor (insert a (insert b U)) T a b pB1 qB1 pB2 qB2 →
          (n2cS T a pA1 == n2cS T b pA2) = (n2cS T a pB1 == n2cS T b pB2) := by
        intro pA1 qA1 pA2 qA2 pB1 qB1 pB2 qB2 CA CB
        have sig : ∀ p1 q1 p2 q2, n2cCor (insert a (insert b U)) T a b p1 q1 p2 q2 →
            (bit p1 (bin d a b) == bit p1 T) = (bit p2 (bin d a b) == bit p2 T) := by
          intro p1 q1 p2 q2 C
          have uA : ∀ t ∈ U, bit p1 t = bit p2 t := fun t ht =>
            C.2.2 t (mU t ht) (fun hh => haU (hh ▸ ht)) (fun hh => hbU (hh ▸ ht))
          have uB : ∀ t ∈ U, bit p2 t = bit q2 t := fun t ht => C.2.1.1 t (mU t ht) (fun hh => hbU (hh ▸ ht))
          have D1 : bit p1 (bin d a b) = bit p2 (bin d a b) → bit p1 T = bit p2 T := fun hz =>
            live_agree tail fun t ht => by
              by_cases htz : t = bin d a b
              · rw [htz]; exact hz
              · exact uA t (hzU t ht htz)
          have D2 : bit p1 (bin d a b) = bit q2 (bin d a b) → bit p1 T = bit q2 T := fun hz =>
            live_agree tail fun t ht => by
              by_cases htz : t = bin d a b
              · rw [htz]; exact hz
              · exact (uA t (hzU t ht htz)).trans (uB t (hzU t ht htz))
          exact n2c_sig _ _ _ _ _ _ D1 D2 (trB hbU _ _ C.2.1).2.1 C.2.1.2.2
        unfold n2cS
        rw [n2c_L _ _ _ _ _ _ (sig _ _ _ _ CA), n2c_L _ _ _ _ _ _ (sig _ _ _ _ CB),
          folA haU _ _ _ _ CA.1 CB.1, folB hbU _ _ _ _ CA.2.1 CB.2.1]
      rcases Finset.mem_insert.mp h2 with h2a | h2'
      · subst h2a
        rcases Finset.mem_insert.mp h1 with h1a | h1'
        · exact absurd h1a n12
        rcases Finset.mem_insert.mp h1' with h1b | h1U
        · subst h1b; exact n2c_sw _ _ _ _ (c2 _ _ _ _ _ _ _ _ (n2c_corsw CA) (n2c_corsw CB))
        · exact n2c_sw _ _ _ _ (c1 _ _ h2 h1U (Ne.symm n12) B2 B1 _ _ _ _ _ _ _ _ (n2c_corsw CA) (n2c_corsw CB))
      rcases Finset.mem_insert.mp h2' with h2b | h2U
      · subst h2b
        rcases Finset.mem_insert.mp h1 with h1a | h1'
        · subst h1a; exact c2 _ _ _ _ _ _ _ _ CA CB
        rcases Finset.mem_insert.mp h1' with h1b | h1U
        · exact absurd h1b n12
        · exact n2c_sw _ _ _ _ (c1 _ _ h2 h1U (Ne.symm n12) B2 B1 _ _ _ _ _ _ _ _ (n2c_corsw CA) (n2c_corsw CB))
      · exact c1 _ _ h1 h2U n12 B1 B2 _ _ _ _ _ _ _ _ CA CB
def n2cD (p q x : Nat) : Bool := x.testBit p != x.testBit q
def n2cSg (T w p : Nat) : Bool := w.testBit p == T.testBit p
def n2cIs (kid : List Nat) (p q w : Nat) : Bool :=
  match kid.filter (n2cD p q) with
  | [x] => Nat.beq x w
  | _ => false
def n2cH (kid : List Nat) (p q : Nat) : Nat := (kid.filter (n2cD p q)).headD 0
def n2cR (T : Nat) (kid : List Nat) (w1 w2 pA1 qA1 pA2 qA2 r1 s1 pB1 qB1 pB2 qB2 r2 s2 : Nat) : Bool :=
  Nat.blt pA1 64 && (
  Nat.blt qA1 64 && (
  Nat.blt pA2 64 && (
  Nat.blt qA2 64 && (
  Nat.blt r1 64 && (
  Nat.blt s1 64 && (
  Nat.blt pB1 64 && (
  Nat.blt qB1 64 && (
  Nat.blt pB2 64 && (
  Nat.blt qB2 64 && (
  Nat.blt r2 64 && (
  Nat.blt s2 64 && (
  !(Nat.beq w1 w2) && (
  n2cIs kid pA1 qA1 w1 && (
  n2cIs kid pB1 qB1 w1 && (
  n2cIs kid r1 s1 w1 && (
  n2cIs kid pA2 qA2 w2 && (
  n2cIs kid pB2 qB2 w2 && (
  n2cIs kid r2 s2 w2 && (
  n2cD pA1 qA1 T && (
  n2cD pB1 qB1 T && (
  n2cD r1 s1 T && (
  n2cD pA2 qA2 T && (
  n2cD pB2 qB2 T && (
  n2cD r2 s2 T && (
  kid.all (fun x => Nat.beq x w1 || Nat.beq x w2 || x.testBit pA1 == x.testBit pA2) && (
  kid.all (fun x => Nat.beq x w1 || Nat.beq x w2 || x.testBit pB1 == x.testBit pB2) && (
  !(n2cSg T w1 pA1 == n2cSg T w1 pB1 && n2cSg T w1 pA1 == n2cSg T w1 r1) && (
  !(n2cSg T w2 pA2 == n2cSg T w2 pB2 && n2cSg T w2 pA2 == n2cSg T w2 r2) && (
  !((n2cSg T w1 pA1 == n2cSg T w2 pA2) == (n2cSg T w1 pB1 == n2cSg T w2 pB2)))))))))))))))))))))))))))))))
def n2cChk (T : Nat) (kid : List Nat) : KwD × KwD → Bool
  | ((pA1, qA1, pA2, qA2, r1, s1), (pB1, qB1, pB2, qB2, r2, s2)) =>
    n2cR T kid (n2cH kid pA1 qA1) (n2cH kid pA2 qA2) pA1 qA1 pA2 qA2 r1 s1 pB1 qB1 pB2 qB2 r2 s2
private theorem n2c_Is {kid : List Nat} {p q w : Nat} (h : n2cIs kid p q w = true) : kid.filter (n2cD p q) = [w] := by
  unfold n2cIs at h
  split at h
  · rename_i x hx; rw [Nat.beq_eq] at h; rw [hx, h]
  · exact absurd h (by decide)
private theorem n2c_edge {T : Nat} {kid : List Nat} {p q w : Nat} (hp : p < 64) (hq : q < 64)
    (hf : kid.filter (n2cD p q) = [w]) (hT : n2cD p q T = true) :
    n2cE (kid.map W).toFinset (W T) (W w) ⟨p, hp⟩ ⟨q, hq⟩ := by
  have wm := List.mem_filter.mp (hf ▸ List.mem_singleton_self w)
  refine ⟨fun t ht hne => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    rw [bit_W, bit_W]
    by_contra hd
    exact hne (congrArg W (List.mem_singleton.mp (hf ▸ List.mem_filter.mpr ⟨hx, by
      simp only [n2cD, bne_iff_ne, ne_eq]; exact hd⟩)))
  · rw [bit_W, bit_W]; have := wm.2; simp only [n2cD, bne_iff_ne, ne_eq] at this; exact this
  · rw [bit_W, bit_W]; simp only [n2cD, bne_iff_ne, ne_eq] at hT; exact hT
private theorem n2c_sgW (T w p : Nat) (hp : p < 64) : n2cS (W T) (W w) ⟨p, hp⟩ = n2cSg T w p := by
  unfold n2cS n2cSg; rw [bit_W, bit_W]
private theorem n2c_cor {T : Nat} {kid : List Nat} {w1 w2 p1 q1 p2 q2 : Nat} {hp1 : p1 < 64} {hq1 : q1 < 64}
    {hp2 : p2 < 64} {hq2 : q2 < 64} (e1 : n2cE (kid.map W).toFinset (W T) (W w1) ⟨p1, hp1⟩ ⟨q1, hq1⟩)
    (e2 : n2cE (kid.map W).toFinset (W T) (W w2) ⟨p2, hp2⟩ ⟨q2, hq2⟩)
    (hall : kid.all (fun x => Nat.beq x w1 || Nat.beq x w2 || x.testBit p1 == x.testBit p2) = true) :
    n2cCor (kid.map W).toFinset (W T) (W w1) (W w2) ⟨p1, hp1⟩ ⟨q1, hq1⟩ ⟨p2, hp2⟩ ⟨q2, hq2⟩ := by
  refine ⟨e1, e2, fun t ht n1 n2 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  have := List.all_eq_true.mp hall x hx
  simp only [Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at this
  rw [bit_W, bit_W]
  rcases this with (hh | hh) | hh
  · exact absurd (congrArg W hh) n1
  · exact absurd (congrArg W hh) n2
  · exact hh
private theorem n2c_s3 (a b c : Bool) (h : (!(a == b && a == c)) = true) : a ≠ b ∨ a ≠ c := by
  revert h; cases a <;> cases b <;> cases c <;> decide
private theorem n2c_s2 (x y : Bool) (h : (!(x == y)) = true) : x ≠ y := by
  revert h; cases x <;> cases y <;> decide
theorem n2c_sound {u : Bool} {T k : Nat} {kid : List Nat} {cert : KwD × KwD}
    (nd : (kid.map W).Nodup) (len : kid.length = k)
    (h : n2cChk T kid cert = true) : Impossible u (W T) k (kid.map W).toFinset := by
  obtain ⟨⟨pA1, qA1, pA2, qA2, r1, s1⟩, ⟨pB1, qB1, pB2, qB2, r2, s2⟩⟩ := cert
  simp only [n2cChk] at h
  generalize n2cH kid pA1 qA1 = w1 at h
  generalize n2cH kid pA2 qA2 = w2 at h
  simp only [n2cR, Bool.and_eq_true] at h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hn, i1, i2, i3, i4, i5, i6, d1, d2, d3, d4, d5, d6,
    allA, allB, sg1, sg2, sgP⟩ := h
  rw [Nat.blt_eq] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  have f1 := n2c_Is i1
  have n12 : w1 ≠ w2 := fun e => by rw [e, Nat.beq_refl] at hn; exact absurd hn (by decide)
  have w1k := (List.mem_filter.mp (f1 ▸ List.mem_singleton_self w1)).1
  have w2k := (List.mem_filter.mp (n2c_Is i4 ▸ List.mem_singleton_self w2)).1
  have eA1 := n2c_edge b1 b2 f1 d1
  have eB1 := n2c_edge b7 b8 (n2c_Is i2) d2
  have eX1 := n2c_edge b5 b6 (n2c_Is i3) d3
  have eA2 := n2c_edge b3 b4 (n2c_Is i4) d4
  have eB2 := n2c_edge b9 b10 (n2c_Is i5) d5
  have eX2 := n2c_edge b11 b12 (n2c_Is i6) d6
  have Bin1 : n2cBin (kid.map W).toFinset (W T) (W w1) := by
    rcases n2c_s3 _ _ _ sg1 with e | e
    · exact ⟨_, _, _, _, eA1, eB1, by rw [n2c_sgW, n2c_sgW]; exact e⟩
    · exact ⟨_, _, _, _, eA1, eX1, by rw [n2c_sgW, n2c_sgW]; exact e⟩
  have Bin2 : n2cBin (kid.map W).toFinset (W T) (W w2) := by
    rcases n2c_s3 _ _ _ sg2 with e | e
    · exact ⟨_, _, _, _, eA2, eB2, by rw [n2c_sgW, n2c_sgW]; exact e⟩
    · exact ⟨_, _, _, _, eA2, eX2, by rw [n2c_sgW, n2c_sgW]; exact e⟩
  have card : (kid.map W).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  have m1 : W w1 ∈ (kid.map W).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem w1k)
  have m2 : W w2 ∈ (kid.map W).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem w2k)
  have nW : W w1 ≠ W w2 := fun e => n12 (List.inj_on_of_nodup_map nd w1k w2k e)
  intro k' hk' run
  have sz := live_size run
  rw [card] at sz
  rcases (by omega : k' = k ∨ k' + 1 = k) with rfl | e
  · have r := live_two_binate run card _ m1 _ m2 nW Bin1 Bin2 _ _ _ _ _ _ _ _
      (n2c_cor eA1 eA2 allA) (n2c_cor eB1 eB2 allB)
    rw [n2c_sgW, n2c_sgW, n2c_sgW, n2c_sgW] at r
    exact n2c_s2 _ _ sgP r
  · exact n2c_nobin run (by rw [card, e]) m1 Bin1

def opB (d : Nat) (x y : Bool) : Bool :=
  if d = 0 then x && y else if d = 1 then x || y else if d = 2 then x && !y else !x && y
theorem cl_bit (i : Row) (d) (a b : Sig) : bit i (bin d a b) = opB d (bit i a) (bit i b) := bit_bin i d a b
def SenseL (T : Sig) (S : Finset Sig) (w : Sig) (p : Row) : Prop :=
  ∃ q : Row, bit p T ≠ bit q T ∧ ∀ t ∈ S, t ≠ w → bit p t = bit q t
def ClashL (T : Sig) (S : Finset Sig) (i j : Sig) : Prop :=
  i ≠ j ∧ ∃ x y, SenseL T S i x ∧ SenseL T S j x ∧ SenseL T S i y ∧ SenseL T S j y ∧
    (bit x i ≠ bit y i ∨ bit x j ≠ bit y j)
def PalL (R : Sig → Sig → Prop) (S : Finset Sig) (k : Nat) : Prop :=
  ∃ c : Sig → Nat, (∀ t ∈ S, c t < k) ∧ ∀ i ∈ S, ∀ j ∈ S, R i j → c i ≠ c j
theorem cl_add {T : Sig} {S0 S : Finset Sig} {k} (h : PalL (ClashL T S0) S k) (a : Sig) :
    PalL (ClashL T S0) (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (hrel.1 rfl).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
theorem cl_pull {R Q : Sig → Sig → Prop} {A B : Finset Sig} {k : Nat}
    (mu : Sig → Sig) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : PalL Q B k) : PalL R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
theorem cl_agree {u T k S} (h : Live u T k S) (p q : Row) :
    (∀ w ∈ S, bit p w = bit q w) → bit p T = bit q T := by
  induction h using Live.ind with
  | stop _ => exact fun ag => ag T (Finset.mem_singleton_self _)
  | @binary k U a b d hd ha hb hab hf tail ih =>
    intro ag; apply ih; intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [cl_bit, cl_bit, ag a (by simp), ag b (by simp)]
    · exact ag z (by simp [hz])
theorem cl_vary {u T k S t} {r q : Row} (h : Live u T k S) (sep : bit r T ≠ bit q T)
    (others : ∀ z ∈ S, z ≠ t → bit r z = bit q z) : bit r t ≠ bit q t := fun e =>
  sep (cl_agree h r q fun z hz => if h : z = t then (by subst h; exact e) else others z hz h)
def sL (d : Nat) (c : Bool) : Prop := opB d false c ≠ opB d true c
def sR (d : Nat) (c : Bool) : Prop := opB d c false ≠ opB d c true
theorem cl_op (d : Nat) : ∀ x y c c' : Bool,
    (opB d x c ≠ opB d y c → sL d c) ∧ (opB d c x ≠ opB d c y → sR d c) ∧
    (sL d c → sL d c' → c = c') ∧ (sR d c → sR d c' → c = c') ∧
    (sL d c → x ≠ y → opB d x c ≠ opB d y c) ∧ (sR d c → x ≠ y → opB d c x ≠ opB d c y) := by
  unfold sL sR
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ (d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2) := by omega
  rcases this with rfl | rfl | rfl | ⟨h0, h1, h2⟩
  all_goals try simp only [opB, h0, h1, h2, ↓reduceIte]
  all_goals intro x y c c'; cases x <;> cases y <;> cases c <;> cases c' <;> decide
def clOpt (s : Finset Sig) (keep : Bool) (a : Sig) : Finset Sig := if keep then insert a s else s
theorem cl_opt {tail : Finset Sig} {keep : Bool} {a z : Sig} :
    z ∈ clOpt tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [clOpt, or_comm]
def clOld (a b : Sig) (tail : Finset Sig) := insert a (insert b tail)
def clKid (d : Nat) (a b : Sig) (ka kb : Bool) (tail : Finset Sig) :=
  insert (bin d a b) (clOpt (clOpt tail kb b) ka a)
theorem cl_bm {d a b ka kb tail v} :
    v ∈ clKid d a b ka kb tail ↔
    v = bin d a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [clKid,Finset.mem_insert,cl_opt,or_assoc]
def clCore (a b : Sig) (ka kb : Bool) (tail : Finset Sig) := clOpt (clOpt tail (!kb) b) (!ka) a
theorem cl_cm {a b ka kb tail i} :
    i ∈ clCore a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [clCore,cl_opt,or_assoc]
theorem cl_map {T : Sig} {S S' K : Finset Sig} (mu : Sig → Sig)
    (inj : ∀ i ∈ K, ∀ j ∈ K, ClashL T S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, SenseL T S i p → SenseL T S' (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, SenseL T S i p → SenseL T S i q →
      bit p i ≠ bit q i → bit p (mu i) ≠ bit q (mu i))
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : ClashL T S i j) :
    ClashL T S' (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def clMap (d : Nat) (a b i : Sig) := if i = a ∨ i = b then bin d a b else i
theorem cl_lift {T a b : Sig} {row : Row} {i tail d ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Live true T s (clKid d a b ka kb tail)) (h : SenseL T (clOld a b tail) i row) :
    SenseL T (clKid d a b ka kb tail) (clMap d a b i) row ∧
      (i = a → sL d (bit row b)) ∧ (i = b → sR d (bit row a)) := by
  obtain ⟨q,different,same⟩ := h
  have others : ∀ z ∈ clKid d a b ka kb tail, z ≠ clMap d a b i → bit row z = bit q z := by
    intro z hz ne
    rcases cl_bm.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [clMap,inside])).elim
      · have ea := same a (by simp [clOld]) (fun e => inside (Or.inl e.symm))
        have eb := same b (by simp [clOld]) (fun e => inside (Or.inr e.symm))
        rw [cl_bit, cl_bit, ea, eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [clMap,inside])
    · subst z
      apply same b (by simp [clOld])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [clOld])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  have change := cl_vary child different others
  refine ⟨⟨q,different,others⟩,?_,?_⟩
  · intro ia
    have eb := same b (by simp [clOld]) (fun e => ab (ia.symm.trans e.symm))
    unfold clMap at change
    rw [ite_eq_left (Or.inl ia), cl_bit, cl_bit, ← eb] at change
    exact (cl_op d _ _ _ false).1 change
  · intro ib
    have ea := same a (by simp [clOld]) (fun e => ab (e.trans ib))
    unfold clMap at change
    rw [ite_eq_left (Or.inr ib), cl_bit, cl_bit, ← ea] at change
    exact (cl_op d _ _ _ false).2.1 change
theorem cl_core {T a b : Sig} {d ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : bin d a b ∉ clOld a b tail)
    (child : Live true T s (clKid d a b ka kb tail))
    (pal : PalL (ClashL T (clKid d a b ka kb tail)) (clKid d a b ka kb tail) k) :
    PalL (ClashL T (clOld a b tail)) (clCore a b ka kb tail) k := by
  let K := clCore a b ka kb tail
  have before (i : Sig) (hi : i ∈ K) : i ∈ clOld a b tail := by
    rcases cl_cm.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [clOld,eb]
    · simp [clOld,ea]
  have dropA (i : Sig) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases cl_cm.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Sig) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases cl_cm.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Sig) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b) (wi : w = a ∨ w = b)
      {p q} (sp : SenseL T (clOld a b tail) v p) (sq : SenseL T (clOld a b tail) v q) :
      bit p w = bit q w := by
    have tp := cl_lift ab an bn (dropA v hv) (dropB v hv) child sp
    have tq := cl_lift ab an bn (dropA v hv) (dropB v hv) child sq
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · rw [wb]; exact (cl_op d false false _ _).2.2.1 (tp.2.1 va) (tq.2.1 va)
    · rw [wa]; exact (cl_op d false false _ _).2.2.2.1 (tp.2.2 vb) (tq.2.2 vb)
    · exact (ne (vb.trans wb.symm)).elim
  apply cl_pull (clMap d a b) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [clMap,inside,clKid]
    · have ti : i ∈ tail := by
        rcases cl_cm.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact cl_bm.mpr (by simp [clMap,inside,ti])
  · intro i hi j hj edge
    apply cl_map (K:=K) (clMap d a b) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := other w v hw (Ne.symm ne) wi vi wp wq
        have sw := other v w hv ne vi wi vp vq
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [clMap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [clMap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [clMap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (cl_lift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have tp := cl_lift ab an bn (dropA v hv) (dropB v hv) child sp
      have tq := cl_lift ab an bn (dropA v hv) (dropB v hv) child sq
      by_cases va : v = a
      · have e := (cl_op d false false _ _).2.2.1 (tp.2.1 va) (tq.2.1 va)
        rw [clMap, ite_eq_left (Or.inl va), cl_bit, cl_bit, ← e]
        exact (cl_op d _ _ _ false).2.2.2.2.1 (tp.2.1 va) (va ▸ neq)
      · by_cases vb : v = b
        · have e := (cl_op d false false _ _).2.2.2.1 (tp.2.2 vb) (tq.2.2 vb)
          rw [clMap, ite_eq_left (Or.inr vb), cl_bit, cl_bit, ← e]
          exact (cl_op d _ _ _ false).2.2.2.2.2 (tp.2.2 vb) (vb ▸ neq)
        · simpa [clMap,va,vb] using neq
theorem cl_step {T a b : Sig} {d ka kb tail n} (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
    (fresh : bin d a b ∉ clOld a b tail) (child : Live true T n (clKid d a b ka kb tail))
    (ih : ∃ m, PalL (ClashL T (clKid d a b ka kb tail)) (clKid d a b ka kb tail) m ∧
      m + (clKid d a b ka kb tail).card ≤ n + 2) :
    ∃ m, PalL (ClashL T (clOld a b tail)) (clOld a b tail) m ∧
      m + (clOld a b tail).card ≤ n + 1 + 2 := by
  obtain ⟨k,pal,lb⟩ := ih
  have hcore := cl_core ab an bn fresh child pal
  have nt : bin d a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha : bin d a b ≠ a := fun e => fresh (by rw [e]; simp [clOld])
  have hb : bin d a b ≠ b := fun e => fresh (by rw [e]; simp [clOld])
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [clOld,clCore,clOpt] using hcore
    · simp [clKid,clOld,clOpt,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext := cl_add hcore b
      simpa [clOld,clCore,clOpt,Finset.insert_comm] using ext
    · simp [clKid,clOld,clOpt,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext := cl_add hcore a
      simpa [clOld,clCore,clOpt] using ext
    · simp [clKid,clOld,clOpt,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext := cl_add (cl_add hcore b) a
      simpa [clOld,clCore,clOpt] using ext
    · simp [clKid,clOld,clOpt,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
theorem cl_color {T : Sig} {k S} (h : Live true T k S) :
    ∃ m, PalL (ClashL T S) S m ∧ m + S.card ≤ k + 2 := by
  induction h using Live.ind with
  | stop _ =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    exact (e.1 ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  | @binary k U a b d hd ha hb hab hf tail ih =>
    have e1 : insert a (insert b U) = clOld a b ((U.erase a).erase b) := by
      ext x; by_cases xa : x = a <;> by_cases xb : x = b <;>
        first | exact absurd (xa.symm.trans xb) hab | simp [clOld, xa, xb, hab]
    have e2 : insert (bin d a b) U =
        clKid d a b (decide (a ∈ U)) (decide (b ∈ U)) ((U.erase a).erase b) := by
      ext x; by_cases xa : x = a <;> by_cases xb : x = b <;>
        first | exact absurd (xa.symm.trans xb) hab | simp [clKid, cl_opt, xa, xb, hab, Ne.symm hab]
    rw [e1]; rw [e2] at ih tail
    exact cl_step hab (by simp) (by simp) (by rw [← e1]; exact hf) tail ih
theorem live_clique {T : Sig} {k : Nat} {S : Finset Sig} (h : Live true T k S)
    (C : Finset Sig) (hC : C ⊆ S) (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ClashL T S i j) :
    S.card + C.card ≤ k + 2 := by
  obtain ⟨m, ⟨c, lt, diff⟩, lb⟩ := cl_color h
  have hc : C.card ≤ (Finset.range m).card :=
    Finset.card_le_card_of_injOn c (by intro i hi; exact Finset.mem_range.2 (lt i (hC (Finset.mem_coe.1 hi))))
      (by
        intro i hi j hj e
        by_contra ne
        exact diff i (hC (Finset.mem_coe.1 hi)) j (hC (Finset.mem_coe.1 hj))
          (hcl i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) ne) e)
  rw [Finset.card_range] at hc
  omega
theorem cl_symm {T : Sig} {S i j} (h : ClashL T S i j) : ClashL T S j i := by
  obtain ⟨ne, x, y, a, b, c, d, e⟩ := h
  exact ⟨ne.symm, x, y, b, a, d, c, e.symm⟩
def dw (kid : List Nat) (r s : Nat) : Nat := (kid.filter fun w => w.testBit r != w.testBit s).headD 0
def sOK (T : Nat) (kid : List Nat) (i r s : Nat) : Bool :=
  Nat.blt r 64 && Nat.blt s 64 && T.testBit r != T.testBit s && kid.any (fun w => w == i) &&
    kid.all fun w => w == i || w.testBit r == w.testBit s
def cPr (kid : List Nat) (e : Nat × Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  (dw kid e.1 e.2.2.1, dw kid e.1 e.2.2.2.1)
def cE (T : Nat) (kid : List Nat) (e : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  sOK T kid (cPr kid e).1 e.1 e.2.2.1 && sOK T kid (cPr kid e).2 e.1 e.2.2.2.1 &&
    sOK T kid (cPr kid e).1 e.2.1 e.2.2.2.2.1 && sOK T kid (cPr kid e).2 e.2.1 e.2.2.2.2.2 &&
    ((cPr kid e).1.testBit e.1 != (cPr kid e).1.testBit e.2.1 ||
      (cPr kid e).2.testBit e.1 != (cPr kid e).2.testBit e.2.1)
def cC (kid : List Nat) (cert : List (Nat × Nat × Nat × Nat × Nat × Nat)) : List Nat :=
  ((cert.map (cPr kid)).flatMap fun p => [p.1, p.2]).dedup
def clashChk (T k : Nat) (kid : List Nat) (cert : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  cert.all (cE T kid) && Nat.blt (k + 2) (kid.length + (cC kid cert).length) &&
    (cC kid cert).all fun i => (cC kid cert).all fun j => i == j ||
      (cert.map (cPr kid)).any (fun p => p.1 == i && p.2 == j || p.1 == j && p.2 == i)
theorem cl_sOK {T : Nat} {kid : List Nat} {i r s : Nat} (h : sOK T kid i r s = true) :
    ∃ hr : r < 64, i ∈ kid ∧ SenseL (W T) (kid.map W).toFinset (W i) ⟨r, hr⟩ := by
  simp only [sOK, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq, List.any_eq_true,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr, hs⟩, hT⟩, ⟨w0, hw0, rfl⟩⟩, ha⟩ := h
  refine ⟨hr, hw0, ⟨s, hs⟩, ?_, ?_⟩
  · rw [bit_W, bit_W]; exact hT
  · intro t ht ne
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    rw [bit_W, bit_W]
    rcases ha w hw with e | e
    · exact (ne (congrArg W e)).elim
    · exact e
theorem clash_sound {T k : Nat} {kid : List Nat} {cert}
    (nd : (kid.map W).Nodup) (sub : ∀ x ∈ kid, x < 2 ^ 64)
    (h : clashChk T k kid cert = true) : Impossible true (W T) k (kid.map W).toFinset := by
  intro k' hk' live
  simp only [clashChk, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨hE, hlen⟩, hC⟩ := h
  have edge : ∀ e ∈ cert, (cPr kid e).1 ∈ kid ∧ (cPr kid e).2 ∈ kid ∧
      ((cPr kid e).1 ≠ (cPr kid e).2 →
        ClashL (W T) (kid.map W).toFinset (W (cPr kid e).1) (W (cPr kid e).2)) := by
    intro e he
    have h1 := hE e he
    simp only [cE, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, dif⟩ := h1
    obtain ⟨hx, i1, S1⟩ := cl_sOK s1
    obtain ⟨_, j1, S2⟩ := cl_sOK s2
    obtain ⟨hy, _, S3⟩ := cl_sOK s3
    obtain ⟨_, _, S4⟩ := cl_sOK s4
    refine ⟨i1, j1, fun ij => ⟨fun e => ij (W_inj (sub _ i1) (sub _ j1) e), _, _, S1, S2, S3, S4, ?_⟩⟩
    rw [bit_W, bit_W, bit_W, bit_W]; exact dif
  have Cin : ∀ i ∈ cC kid cert, i ∈ kid := by
    intro i hi
    obtain ⟨p, hp, hip⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hi)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    have := edge e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hip
    rcases hip with rfl | rfl
    · exact this.1
    · exact this.2.1
  have Cnd : ((cC kid cert).map W).Nodup :=
    (List.nodup_dedup _).map_on fun a ha b hb e => W_inj (sub a (Cin a ha)) (sub b (Cin b hb)) e
  have := live_clique live ((cC kid cert).map W).toFinset
    (by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨i, Cin i hi, rfl⟩))
    (by
      intro s hs t ht ne
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
      have ij : i ≠ j := fun e => ne (e ▸ rfl)
      rcases hC i hi j hj with e | ⟨p, hp, q⟩
      · exact (ij e).elim
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · subst q1 q2; exact (edge e he).2.2 ij
        · subst q1 q2; exact cl_symm ((edge e he).2.2 (Ne.symm ij)))
  rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup Cnd, List.length_map,
    List.length_map] at this
  omega
def kwRun (kwms : List (List KwM)) : Nat → Nat → List KwD
  | _, 0 => []
  | j, m + 1 => match get16 kwms j with
    | some q => q.2.2.2.2.2.2.2.2.2 :: kwRun kwms (Nat.add j 1) m
    | none => []
def kwHit (T k : Nat) (kd : List Nat) (kwms : List (List KwM)) (j : Nat) (e : KwD) : Bool :=
  bif Nat.blt 63 e.1 then (match kwRun kwms (Nat.add j 1) 1 with
    | f :: _ => Nat.beq kd.length k && n2cChk T kd ((Nat.sub e.1 64, e.2), f)
    | [] => false)
  else bif Nat.beq e.2.2.2.2.1 64 then Nat.beq kd.length (Nat.add k 1) && n2aChk T kd e.1 e.2.1 e.2.2.1 e.2.2.2.1
  else clashChk T k kd (kwRun kwms j (Nat.div (Nat.mul (Nat.sub (Nat.add k 3) kd.length) (Nat.sub (Nat.add k 2) kd.length)) 2))
theorem kwHit2 {T k : Nat} {kd : List Nat} {kwms : List (List KwM)} {j : Nat} {e : KwD}
    (nd : (kd.map W).Nodup) (sub : ∀ x ∈ kd, x < 2 ^ 64)
    (h : (bif Nat.beq e.2.2.2.2.1 64 then Nat.beq kd.length (Nat.add k 1) && n2aChk T kd e.1 e.2.1 e.2.2.1 e.2.2.2.1
      else clashChk T k kd (kwRun kwms j (Nat.div (Nat.mul (Nat.sub (Nat.add k 3) kd.length) (Nat.sub (Nat.add k 2) kd.length)) 2))) = true) :
    Impossible true (W T) k (kd.map W).toFinset := by
  cases hm : Nat.beq e.2.2.2.2.1 64
  · rw [hm, Bool.cond_false] at h; exact clash_sound nd sub h
  · rw [hm, Bool.cond_true, Bool.and_eq_true] at h
    exact n2a_sound nd (Nat.eq_of_beq_eq_true h.1) h.2
theorem kwHit_sound {T k : Nat} {kd : List Nat} {kwms : List (List KwM)} {j : Nat} {e : KwD}
    (nd : (kd.map W).Nodup) (sub : ∀ x ∈ kd, x < 2 ^ 64) (h : kwHit T k kd kwms j e = true) :
    Impossible true (W T) k (kd.map W).toFinset := by
  unfold kwHit at h
  cases hc : Nat.blt 63 e.1
  · rw [hc, Bool.cond_false] at h
    exact kwHit2 nd sub h
  · rw [hc, Bool.cond_true] at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact n2c_sound nd (Nat.eq_of_beq_eq_true h.1) h.2
    · exact Bool.noConfusion h
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (T : Nat) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    bif u then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwHit T k (kidRaw rest a b z ka kb) kwms (Nat.sub i n0) q.2.2.2.2.2.2.2.2.2
      | none => false
    else if Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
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
def chkBr (u : Bool) (T : Nat) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | c :: rest => if hintOK u T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h (bif u then n1 else n0) then h else c) :: hs') else none
      | [] => none
    | [] => none
def chkOpKill (u : Bool) (T : Nat) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (T : Nat) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false T allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false T allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (T : Nat) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (T : Nat) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u T allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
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
    goAK u T allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ (u || t.kws.all (kwOK T)) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (u : Bool) (T : Nat) (t : Tabs) : Bool :=
  (u || t.kws.all (kwOK T)) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK u T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases u
      · rw [Bool.cond_false] at hi
        split at hi
        · rename_i hlen
          cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some qm =>
            rw [hg] at hi
            dsimp only at hi
            rw [← kidRaw_fin]
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
            have hall : t.kws.all (kwOK T) = true := by have h0 := ht.2.1; rwa [Bool.false_or] at h0
            have hqok : kwOK T q = true := List.all_eq_true.mp hall q hq
            have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
              rw [kidRaw_len]
              have e := Nat.eq_of_beq_eq_true hlen
              cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
            exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
        · exact Bool.noConfusion hi
      · rw [Bool.cond_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          exact kwHit_sound (kidRaw_nd nk) sub hi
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
theorem chkBr_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons c rest =>
      cases hi : hintOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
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
  cases h1 : chkBr u T allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u T allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u T allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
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
    (hpk : pairKill u T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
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
        else chkOpKill false T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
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
        else chkOpKill true T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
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
theorem goBK_ok {u : Bool} {T : Nat} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
        cases hpk_eq : pairKill u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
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
            have hgo'' : goBK u T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {T : Nat} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u T allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u T allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u T allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
        cases hbk0 : goBK u T allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u T allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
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
            have hgo' : goAK u T allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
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
    have hgo' : goAK u T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u T (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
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

def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
def goK : Nat → Nat → List KwD → List KwD
  | 0, _, acc => acc.reverse
  | n + 1, w, acc =>
    let w1 := Nat.div w 128; let w2 := Nat.div w1 128; let w3 := Nat.div w2 128
    let w4 := Nat.div w3 128; let w5 := Nat.div w4 128
    goK n (Nat.div w5 128) ((Nat.mod w 128, Nat.mod w1 128, Nat.mod w2 128, Nat.mod w3 128, Nat.mod w4 128, Nat.mod w5 128) :: acc)
def decK (n w : Nat) : List KwD := goK n w []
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

theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = cutRest true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold cutRest
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) :
    cutEvalQ k rest a b z ka kb c = cutEval true k rest a b z ka kb c := by
  unfold cutEvalQ cutEval; rw [cutRestQ_eq]
  cases cutRest true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = get16 cs i := by
  unfold get16Q get16; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (T k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else hintOK true T k n0 n1 nl cuts kwms perms nx rest a b z ka kb i
theorem hintQ_eq (T k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ T k n0 n1 nl cuts kwms perms nx rest a b z ka kb i = hintOK true T k n0 n1 nl cuts kwms perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold hintOK; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16 cuts i) : Bool) = (match get16 cuts i with | some c => cutEval true k rest a b z ka kb c | none => false)
    cases get16 cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def bindQ (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m allM)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ T k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ T k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb h then some ((bif Nat.blt h n1 then h else p) :: hs2) else none) hs') hs
theorem chkBrQ_eq (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs = chkBr true T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs := by
  unfold chkBrQ chkBr
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m allM
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif hintOK true T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some (p :: hs') else _) = (if hintOK true T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p = true then _ else _)
        cases hintOK true T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif hintOK true T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then _ else none) = (if hintOK true T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h = true then _ else none)
            cases hintOK true T k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (chkBrQ T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  bindQ (chkBrQ T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) fun hs2 =>
  bindQ (chkBrQ T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) fun hs3 =>
  chkBrQ T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false (Nat.lor kRest kz) hs3
theorem chkOpQ_eq (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    chkOpQ T allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs = chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs := by
  unfold chkOpQ chkOpKill
  simp only [chkBrQ_eq]
  cases chkBr true T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change bindQ (chkBr true T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) _ = _
    dsimp only
    cases chkBr true T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change bindQ (chkBr true T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) _ = _
      dsimp only
      cases chkBr true T allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ T allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs
theorem zQ_eq (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    zQ T allM k rlen n0 n1 nl cuts kwms perms nx s a b z kaM kbM kRest kz prefWs bsWs hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (zQ T allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) fun hs1 =>
  bindQ (zQ T allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) fun hs2 =>
  bindQ (zQ T allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) fun hs3 =>
  zQ T allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
theorem pairQ_eq (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) :
    pairQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = pairKill true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs := by
  unfold pairQ pairKill
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [bindQ]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else chkOpKill true T allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih prefWs bsW sfs prefK hs => List.rec (some hs) (fun _ bsWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (pairQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
        fun hs' => ih (x.1 :: prefWs) bsWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs prefWs bsW sfs prefK hs = goBK true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro prefWs bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w bsWs =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change bindQ (pairQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
          (fun hs' => goBQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, bindQ (pairKill true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs)
            (fun hs' => goBQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') =
            (match pairKill true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
              | none => none
              | some hs' => goBK true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases pairKill true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih prefWs asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (goBQ T allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs prefWs asWs sf' prefK hs)
        fun hs' => ih (x.1 :: prefWs) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (T allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ T allM k rlen n0 n1 nl cuts kwms perms nx s as_ prefWs asW sfs prefK hs = goAK true T allM k rlen n0 n1 nl cuts kwms perms nx s prefWs as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro prefWs asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change bindQ (goBQ T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM xs prefWs asWs sf' prefK hs)
          (fun hs' => goAQ T allM k rlen n0 n1 nl cuts kwms perms nx s xs (a :: prefWs) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true T allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ T allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s (s.map (mkWI true blkM pow2N repM allM PM QM)) [] s (suffOr (s.map (mkWI true blkM pow2N repM allM PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs = stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs = levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold levelLoop; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs') (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold levelLoop
    cases stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem stepQ {R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN true T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),decK 0 0,[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [0x2103]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := stepQ (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 0x0ac80ac80ac80ac8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [0x10000]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),decK 2 75678419467252799734913,[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 4 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s1_P_4 : List (List Nat) := [[0,1,2,3]]
def s1_d_4 : List (List Nat) := decS s1_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := stepQ (nl := 0) (nx := []) (decH s1_P_4 4 [0x3120]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxHeartbeats 0 in
theorem s1_n_4 : 1 = s1_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)
def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),decK 0 0,[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := decS s2_W 1 [0x2103]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := stepQ (nl := 0) (nx := []) (decH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)
def s3_T : Nat := 0x88b088b088b088b0
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [0x10000]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),decK 2 75613498420560715122051,[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,32,128,2048,32768]
def s3_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 4 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s3_P_4 : List (List Nat) := [[1,2,3]]
def s3_d_4 : List (List Nat) := decS s3_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := stepQ (nl := 0) (nx := []) (decH s3_P_4 3 [0x201]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)
def s4_T : Nat := 0x2aea2aea2aea2aea
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0x0]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),decK 0 0,[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s4_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s4_P_3 : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := decS s4_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := stepQ (nl := 0) (nx := []) (decH s4_P_3 1 [0x0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)
def s5_T : Nat := 0xaaecaaecaaecaaec
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),decK 0 0,[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s5_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_3 : List (List Nat) := []
def s5_d_3 : List (List Nat) := decS s5_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := stepQ (nl := 0) (nx := []) (decH s5_P_3 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 0x02ee02ee02ee02ee
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),decK 0 0,[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512]
def s6_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P_3 : List (List Nat) := []
def s6_d_3 : List (List Nat) := decS s6_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := stepQ (nl := 0) (nx := []) (decH s6_P_3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T : Nat := 0x02cefaca02cefaca
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (252645135,4,[0,1,4,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (16711935,4,[1,0,4,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (4278255360,4,[0,2,1,4],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_10 : SliceProp true s7_R s7_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_11 : SliceProp true s7_R s7_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1431655765,5,[1,2,3,4],false),(2863311530,5,[4,3,2,1],true),(252645135,4,[0,1,4,3],false),(16711935,4,[1,0,4,2],false),(4278255360,4,[0,2,1,4],false),(1347440720,3,[1,3,4],false),(1145324612,3,[2,4,3],false),(2863267840,3,[3,2,1],true),(202116108,3,[0,4,3],false),(855651072,3,[0,2,4],false),(13107,3,[3,0,2],false),(252641280,3,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,s7_s_3,s7_s_4,s7_s_5,s7_s_6,s7_s_7,s7_s_8,s7_s_9,s7_s_10,s7_s_11,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 16 [0x60050020010000,0x121000800b032211,0x1000900a00300403,0x70100110202]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),decK 18 39078942698737093644030569466408398558577721798777704511867842505497673252751259169974123474159205488830035461975656055710966835027244105249379590969196257663133255715986594613083829855318743850302000375789286668935429944954323,[[]],[1,3,6,7,9,11,12,13,14,15,17,18,19,22,23,25],[0,2,4,5,8,10,16,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,33554432]
def s7_QM : List Nat := [1,4,16,32,256,1024,65536,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 16 34 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xa0a0a0a0a0a0a0a,0xaaaaaaaaaaaaaaaa,0xfafafafafafafafa]]
def s7_P_6 : List (List Nat) := [[2,3,0,1,16,18,19,21,28]]
def s7_d_6 : List (List Nat) := decS s7_W 2 [0x321045326105]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := stepQ (nl := 0) (nx := []) (decH s7_P_6 39 [0x1010102653401410,0x1010650102328310,0x8170710]) s7_cfg (LevelN_nil true s7_T 5) rfl rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxHeartbeats 0 in
theorem s7_n_6 : 2 = s7_d_6.length := by decide +kernel
def s7_P_7 : List (List Nat) := [[0,1,28,31,16,21,26,34,35]]
def s7_d_7 : List (List Nat) := decS s7_W 1 [0x321055]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := stepQ (nl := 2) (nx := s7_x_6) (decH s7_P_7 26 [0x1010101807101010,0x2523263410]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxHeartbeats 0 in
theorem s7_n_7 : 1 = s7_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)
def s8_T : Nat := 0x2efe2efe2efe2efe
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [0x10000]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),decK 2 75697152181106754355712,[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,256,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 4 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P_4 : List (List Nat) := [[2,3]]
def s8_d_4 : List (List Nat) := decS s8_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := stepQ (nl := 0) (nx := []) (decH s8_P_4 2 [0x10]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)
def s9_T : Nat := 0x024e024e024e024e
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (255,3,[1,0,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [0x10000]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),decK 2 75622860238703690924288,[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,64,512]
def s9_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 4 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_4 : List (List Nat) := [[0,1,2,3]]
def s9_d_4 : List (List Nat) := decS s9_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := stepQ (nl := 0) (nx := []) (decH s9_P_4 4 [0x3120]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)
def s10_T : Nat := 0xaac0aac0aac0aac0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0x0]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),decK 0 0,[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_3 : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := stepQ (nl := 0) (nx := []) (decH s10_P_3 1 [0x0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)
def s11_T : Nat := 0xa8cca8cca8cca8cc
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),decK 0 0,[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s11_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P_3 : List (List Nat) := []
def s11_d_3 : List (List Nat) := decS s11_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := stepQ (nl := 0) (nx := []) (decH s11_P_3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 0x024ef2fe024ef2fe
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (16711935,5,[1,0,2,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (2863311530,4,[4,1,3,2],true) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3435973836,4,[4,3,0,2],true) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(16711935,5,[1,0,2,4],false),(4294901760,5,[0,1,2,3],false),(2863311530,4,[4,1,3,2],true),(3435973836,4,[4,3,0,2],true),(3342387,3,[0,2,4],false),(3855,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,s12_s_4,s12_s_5,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 9 [0x10050030020040,0x31211000020211,0x3201]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),decK 5 25719695326944730311838812599705697537203437121648751454339328,[[]],[1,2,3,4,5,6,7,9,12,13,14,15,17,18,19,22,25],[0,8,10,11,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,4096,8192,16384,32768,131072,262144,524288,4194304,33554432]
def s12_QM : List Nat := [1,256,1024,2048,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 9 14 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s12_P_6 : List (List Nat) := [[0,2,3,1,6,4,9,10,12]]
def s12_d_6 : List (List Nat) := decS s12_W 1 [0x432105]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := stepQ (nl := 0) (nx := []) (decH s12_P_6 23 [0x107401016320130,0x5282401]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6 : 1 = s12_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)
def s13_T : Nat := 0x808a808a808a808a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),decK 0 0,[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,32768]
def s13_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := stepQ (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)
def s14_T : Nat := 0x2aee2aee2aee2aee
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),decK 0 0,[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s14_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := stepQ (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)
def s15_T : Nat := 0xa8eca8eca8eca8ec
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),decK 0 0,[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := stepQ (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)
def s16_T : Nat := 0x0aaac8ea0aaac8ea
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (2863311530,4,[3,2,4,1],true) := mkSlice (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (65535,4,[1,0,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(4278255360,5,[0,1,2,4],false),(2863311530,4,[3,2,4,1],true),(3435973836,4,[0,2,3,4],false),(65535,4,[1,0,2,3],false),(3422604288,3,[0,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,s16_s_1,s16_s_2,s16_s_3,s16_s_4,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 7 [0x202100020010,0x31210004003]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),decK 5 322308810599541469266840329082575906141621443243992401217733378,[[]],[1,3,5,6,7,11,14,15,17,19,21,23,25,27],[0,2,4,8,9,10,12,13,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s16_QM : List Nat := [1,4,16,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 12 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccc0000cccc,0xcccccccccccccccc,0xffffccccffffcccc]]
def s16_P_5 : List (List Nat) := [[1,4,7,8,6]]
def s16_d_5 : List (List Nat) := decS s16_W 2 [0x321045632105]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := stepQ (nl := 0) (nx := []) (decH s16_P_5 9 [0x324010312]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 2 = s16_d_5.length := by decide +kernel
def s16_P_6 : List (List Nat) := [[4,7,0,3,9,1,2,8,10,12,13]]
def s16_d_6 : List (List Nat) := decS s16_W 1 [0x321505]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := stepQ (nl := 2) (nx := s16_x_5) (decH s16_P_6 18 [0x9109504120362841,0x7031]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1 = s16_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)
def s17_T : Nat := 0xacfcacfcacfcacfc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_s_0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0x0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),decK 0 0,[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s17_QM : List Nat := [1,2,256,512,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := stepQ (nl := 0) (nx := []) (decH s17_P_3 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3 : 1 = s17_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)
def s18_T : Nat := 0xaefeaefeaefeaefe
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),decK 0 0,[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s18_QM : List Nat := [1,256,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_3 : List (List Nat) := []
def s18_d_3 : List (List Nat) := decS s18_W 1 [0x32104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := stepQ (nl := 0) (nx := []) (decH s18_P_3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 1 = s18_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)
def s19_T : Nat := 0xaaecffecaaecffec
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (858993459,4,[0,3,2,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(858993459,4,[0,3,2,4],false),(252645135,4,[0,1,3,4],false),(4042322160,4,[0,1,3,4],false),(4294901760,4,[0,1,2,3],false),(84215045,3,[1,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_s_0,s19_s_1,s19_s_2,s19_s_3,s19_s_4,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [0x40030020010]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),decK 0 0,[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,16,17,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s19_QM : List Nat := [1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xff000000ff000000,0xffccffccffccffcc,0xffff0000ffff0000]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 1 [0x54104]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := stepQ (nl := 0) (nx := []) (decH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3 : 1 = s19_d_3.length := by decide +kernel
def s19_P_4 : List (List Nat) := [[5]]
def s19_d_4 : List (List Nat) := decS s19_W 2 [0x241305652105]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := stepQ (nl := 1) (nx := s19_x_3) (decH s19_P_4 1 [0x0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4 : 2 = s19_d_4.length := by decide +kernel
def s19_P_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
def s19_d_5 : List (List Nat) := decS s19_W 1 [0x621305]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := stepQ (nl := 2) (nx := s19_x_4) (decH s19_P_5 12 [0x260145013210]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5 : 1 = s19_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)
def stop_T : Nat := 0x777f77442f2fff00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,20,21),(1,21,23),(2,16,20),(3,0,8),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,5,4,0,1],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,7,[3,4,5,2,0],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,7,[4,5,1,2,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,6,[5,3,1,4,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,8,[3,5,4,0,1],false),(14757395258967641292,7,[3,4,5,2,0],false),(71777214294589695,7,[4,5,1,2,0],false),(6148914691236517205,6,[5,3,1,4,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 9 [0x30430130000010,0x41212041112002,0x2021002011]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),decK 668 2298216287562900304184225927101218806922002310020940515596251849348316387661446130731396580871764786673485382827337811544750899713839721799915285907480260333475006607104071265155547886146395078155784737096044249215128791980570981856213569193266414541849853880288772968511953251360426229353879513467224197907629060369136334987834025815348811274885296037573230542673477346366449290903288529577803001257623118692020677271766039484304027791600053245263493557459577406977691421833344122252782814223003917270779703322731525625365236235606567449122039161292255554191000395556857856267827392549905706979337681156303333141152324226881498238275163159492129276060534218769087717940437977148310917671521942179935800343211027675406707529717705828506914731537393480803455196363314904100412872817488837177092536017772527407404753017708555074026883727658520297014007996706519865070340496976356110126123123252988955841703711052235174728291602998887109197071398705719713413326787924313193798851318380158681362788857249737885498109656017834265210130915363501115020692876899310729813923722261432562817082858970703585962427709495138748193283741501743727027512160392555473141744470608980121522749355975702212071583856393600749781738863683609051237024612690953074504196713554839125237092113288275342208021787628633386490429460526628724176471482774434605500783759837482073339300190757109890932607075836249855444733372220579795820461412350608671865229573526429672675915205972068173596413389972749373194690380868188748721707032046023167996660920747605439926228556444596223218057868299161192326627186132323969279146744303391467361891447747594738226502291797370742635476800380328869145490329495715372820587398753319027743870429740911425593490382217417011100739205887589894977055940404145249363708623334060172121131103183979600231808472306336550610106513275432171913108902624574579204555769469074031401119806946202808672679667851669914188473909927036262637646869179881592152439843739149963455317968663984428408927306037539120239028194588151340936955272405631991932899435844742575522883974983302484179336289199705313951003173825424608343354131870749414105540432709657666456998823618478717039162412764630185469705786168919414821662300331103501430592428864135153343546226091476536775361425173863337914603343747390259780460616576915605370077907310088945720416454015912634418922176073876709074400989603382804145764352237648772076331545961513199675226757555679038041996028253331907421422077177309161652760185598741365720555704065108601299770458560329997558451501232474245654817914103417560989268055225874946639928647608474772666963295271623631684816461448426351517826825239644278325193362307351254483163660911225570905504371927232340858657028669406581023047709468702532295311091026812214819247401316946429130932779622712670207223871618979546705402012095599547524403329633165796343763084665846148305155760956893849820188190146529944723992221636449093667316681547405883379161884510873700515705342529476534729527641287248006706047556971634101426974258759435735674536500957570817964129463559584186612140778448153944909064086825236154333202559222262800200706841449945361789669691201581933297978783058907265948497613757365064496541515224260024484894507220678242389961526339931786989771409089969780910375693390040621272077259629090746727932601165354210591227869832534180256218237263089267361018366553124376340710616399127275930831796210894696624432126781914499125098157797606912629794452404485076598542018196957414327407600789219623431472334681327478001101774626201966051321163041994603732999163993188286950060454961448989635863543337513924817922074582556396900727435087023736749360306411939451525886386331641596607071441744779762922956509946996652129653233874131281493024624833766619086202270323214543938384049801375668578990915887685143810508017648615659182630047634493185881941293053505668852167265726075911929893322801862760476440073560338119751855857856889577806754700384341757407140539211396498689232085663489261207538240056030087115054733224789436499691521647461483064377145410022453939673793820847699694004432174607257387000493667262692251970492716128637686208118022828656537607931276839555977125587799213759785972245044985739854322028630630089799353622891613563719210950717347179910741883377939183947630020439526187498815299746459168920947716702147436827273430831684945417939259602545059732116176382072635173107030265387916496064477984831586526251468605286453274532993988718413722992298837245923540910356211731693867777023770259965059715397132253176556919120477388239454915179207318664588933373202590322016157802473903518392163848230573310077348361393415501162020139365453611586857895831040418753007838342602123387162873719654128744742302668185973759102726531825550561251542533009519952396640197424982355074584888089342917970382910831935587411800007742090881285303816305458181113886139094231343587394164188606130399602107716911342243632591180102982398987364568987001339214619987757057934333946964634283654060881268781055198436969463460819081179580091461176614081578101326077855800381292344294729830978650056128585651137192241151978357999656277096080667121376324427594142816818475411756861314991370141973669778361824812452782682469774324303513188660340785261413542160600628060808075467519561040785703013843274757225617617723106220019203008312856454857878458089358469048239824573057701444536740357656222703433338260351041029513523946445443223792812570540742576492124261661478251732109394330888786663837772975542922792904878894950010041625755969713472114121302107078724767487405724451494556328938823643498895257486489071360084222067943808027049164018235322126953091052119515820474973336335977487823113010231036797612865918125415967437932556179661887001284948212132733802243944402018344740506314006975519636332207286474412543306288337415676939401755911111561811119481444888838135253173962057771892859371660659876514402826686605351142451049004366060250461220179221573396938712572957575769936231188790629348015174813071006571126533824106042542227125817378614495704338222982752706752052667897902177997342010986370226132403244624411853524921252972522317517531743897899126763464682755023498302521564298190920761961888997546885308285567677575974601626894104500889601240888981643123730353653115998542565510616780933232106225889370840175940301157270562868849278507762193386935949471948310721305512192503845127574337071543246074090648790482314110382498809105789844736360967966717316982172378407712764944697918215025302068601393008501741608037627000765035365601423118738336145794699788023808895969314365279171642888904177681746190546484261414834060426761379030095660023880957753019329901869648919192736276914443436816031580053393375014813628759308818025715319269210285134921788038017735384054840952780870539172448649470272901866332471357692679758789373551521454303910955813872637160459045020621260299153634211580895629647815197362381327128076255211886447503679238312242458188640867248441932522308791113971431595913820164537834074693226372036364416701263698315115078128700790317701261080822583033168530222934720760321250519788332360452427486572345321590863367275460412125106986736798787594246667807838099624932391108725413633443502702562204938893696148453804929201990949641082590388131210485063507544775815165783480748459574701374678155644444765237908934615061369122051251125374428601237391070860760451217617630770744364343434184570947053058437629699898415761303447044835020408582160541840214182510253757329949877836338779989539659646327291499131435318394500014325080406399345046104374627280665373432979796047669942765896492237075738082904038107956922263096352052577408717972517308083238558263796778188408759852383182967483997315463394138711825213584385665410316439468853428521527700494840268571146466081293389853032238071296310608511662764356439380986252999531723870059784883746137744023114360352180564191948280185297665895472191840624096859028876545523856081043647517895424342057068196425947633573122336055828141561266886275103342425420821146087295341213283787745329336098077055379119981046928046405778486692477426132256122124552657229713495375392248604671065691360975941556308331165913379334593397558693046046053254215117982458492402478829150254271679806883913893237785454916976604997704977653255019363230805386579920889870285000883365514911923631335779480256109604175937631254166851798772557938791645439645021237636253070011197316646699361436371546767432401109872752618033529888775904695714,[[]],[8,9,10,11,12,13,14,15,16,17,18,19,21,24,25,26,27,29,34,38,40,41,42,44,45,46,48,49,50,51,52,53,54,56,57,58,60,61,62],[0,1,2,3,4,5,6,7,20,22,23,28,30,31,32,33,35,36,37,39,43,47,55,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,16777216,33554432,67108864,134217728,536870912,17179869184,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,1048576,4194304,8388608,268435456,1073741824,2147483648,4294967296,8589934592,34359738368,68719476736,137438953472,549755813888,8796093022208,140737488355328,36028797018963968,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 9 677 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xffffffff00000000,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xf0f00000f0f00000,0xffffff00ffffff00,0x5555555500000000,0xff000000ff0000,0xcccccccc00000000,0xffffffffaaaaaaaa,0x8888888888888888,0xf0f00000f0f0000,0x2222222222222222,0xff00ff0000000000],[0x4444444444444444,0xcc00cc00cc00cc,0xff000000ff00,0xaaaaaaaa00000000,0xeeeeeeeeeeeeeeee,0xaaaaaaaa,0xff000000ff000000,0x5555000055550000,0xfff0ff00f0f00000,0xaaaa0000aaaa0000,0xffffffffffff0000,0xff33ff3300000000,0xfff0ff00fff0ff00,0xcc00cccccccccc,0xffff0000,0x7777777722222222],[0xcccccccc,0x5050505050505050,0xa0a0a0a0a0a0a0a0,0xddddccccddddcccc,0xffffffff22222222,0xaa00aa00aa00aa,0xf00ff000f00ff00,0x3333333322222222,0xd0d0d0d0d0d0d0d0,0xf0f0f0f0f0f00000,0xff55ff5500000000,0xffff000000000000,0xf0f0f0f0,0xaaaa0000aaaa,0xffff00000000,0xffffaaaaffffaaaa],[0x3333333333330000,0x5555555555550000,0x8888cccc8888cccc,0xaaaaaaaa22222222,0xbbbbbbbb00000000,0xcccccccccccc0000,0xff55ff00ff55ff00,0xff0000ffff0000,0xff00ff00000000,0xaaaaaaaaaaaa0000,0xc0c0c0c0c0c0c0c0,0xff00ff00,0xaa00aaaaaaaaaa,0x3333333300000000,0x44444444cccccccc,0xa0a0a0a0f0f0f0f0],[0xaa00ff00aa00ff00,0xcc00cc00cc00cc00,0xffffcccc00000000,0xffffccccffffcccc,0xffffff00ffff0000,0xcccc0000cccc,0xf0f00000f0f0,0x5555444455554444,0xaa00aa00aa00aa00,0xaa00aa00aaaaaaaa,0xaa22aa22aa22aa22,0xaaaaaaaaeeeeeeee,0xbbbbbbbbaaaaaaaa,0xcccc0000cccc0000,0xdddddddd00000000,0xf0f0f0f000000000],[0xff00ff000000ff00,0xffaaffaaffaaffaa,0xffffccccffff0000,0xffffffff00aa00aa,0xffffcccc,0xcc00ccaaeeaaee,0xee00eeeeeeeeee,0xf0fff000f0fff00,0x22aa22aa22aa22aa,0x3333000033330000,0x5050000050500000,0x5500550055005500,0x88888888aaaaaaaa,0xa0a00000a0a00000,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa00],[0xcccccccc88888888,0xddd0dd00d0d00000,0xf0f0a0a0f0f0a0a0,0xf0f0f000f0f0f000,0xff00ff00ffffff00,0xffccffccffccffcc,0xffff00ccffff00cc,0xffffffffa0a00000,0xffffffffcccccccc,0xfffffffff0f00000,0xffffffffff00ff00,0xf0f00000,0xf000f000f000f0,0xc0ccccc0c0ccccc,0x3030303030303030,0x3300330033003300],[0x33330000ffff0000,0x5555550055555500,0x88cc88cc88cc88cc,0xa0aa00aaa0aa00aa,0xaaa0aa00aaa0aa00,0xcc00ff00cc00ff00,0xccccccccc0c00000,0xd0d00000d0d00000,0xdcdcccccdcdccccc,0xddccddccddccddcc,0xdddd0000dddd0000,0xf0f00000f0f0f0f0,0xf0f000f0f0f000f0,0xf0f05050f0f05050,0xfcfcccccf0f00000,0xff33ff00ff33ff00],[0xa000a0f0f0f0f0,0xf0000000f00000,0xf00000f0f00000,0xf000f0f0f0f0f0,0xa0aaaaa0a0aaaaa,0xf0f0000ffff0000,0xf0f0f0f0f0f0000,0xf0fffff00000000,0xfff00000fff0000,0x22222222aaaaaaaa,0x33ff000033ff0000,0x3f3f00003f3f0000,0x5555555550500000,0x55ff000055ff0000,0x5f5f00005f5f0000,0x5f5fffff00000000],[0x7777777700000000,0x8888888800000000,0x8c8ccccc8c8ccccc,0xaaaa00aaaaaa00aa,0xaaaaaaaaa0a00000,0xaaff0000aaff0000,0xafaf0000afaf0000,0xc0c00000c0c00000,0xc0c0c0c0f0f0f0f0,0xcccccccc00cc00cc,0xcccccccc44444444,0xccff0000ccff0000,0xcfcf0000cfcf0000,0xddddddccddddddcc,0xeeeeeeee00000000,0xf000f000f000f000],[0xf0f0000000000000,0xf0f03030f0f03030,0xf0f0c0c0f0f00000,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f00000,0xfafaaaaafafaaaaa,0xfcfccccc00000000,0xff0f0000ff0f0000,0xff330000ff330000,0xff50ff00ff50ff00,0xffa0ff00ffa0ff00,0xffc0ff00ffc0ff00,0xffccffcc00000000,0xfff0ff00ff00ff00,0xfff3ff33f0f00000,0xffff000000ff0000],[0xffff00000f0f0000,0xffff0000ffffff00,0xffff3300ffff3300,0xffff5500ffff5500,0xffffaa00ffffaa00,0xffffcc00ffffcc00,0xfffff000fffff000,0xffffffff0000ff00,0xf0f0,0x50505050,0x55550000,0x88888888,0xa0a0a0a0,0xaaaa0000,0xc0c0c0c0,0xcccc0000],[0xeeeeeeee,0xfcfccccc,0xffaaffaa,0xffccffcc,0xffffaaaa,0xffffff00,0xaa000000aa,0x505000005050,0xaaaaaaaaaaaa,0xcccccccccccc,0xeeee0000eeee,0xf0f0f0f0f0f0,0xffaa0000ffaa,0xffcc0000ffcc,0xffff0000aaaa,0xffff0000cccc],[0xffff0000ff00,0xf00000f0f0000,0x44004400440044,0x50005000500050,0x55000000550000,0x55005500000000,0x88008800880088,0xa000a000a000a0,0xaa000000aa0000,0xaa00aa00000000,0xaaaaaa00aaaaaa,0xc000c000c000c0,0xc000c0f0f0f0f0,0xf00000f0f0f0f0,0xf000f000000000,0xf0f0f000f0f0f0],[0xff00ccffffcccc,0xffffff00000000,0xa0a0a0aaaaaaaaa,0xaaa0aaa0aaa0aaa,0xc0c0c0ccccccccc,0xc0ccccc00000000,0xccc0ccc0ccc0ccc,0xf00ff00ff00ff00,0xf0f0a0a0f0f0a0a,0xf0f0f000f0f0000,0xf0f0f000f0f0f00,0xf0faaaa0f0faaaa,0xf0fffff0f0f0000,0xfff0fff00000000,0x2222aaaa2222aaaa,0x2222ff222222ff22],[0x2a2a2a2a2a2a2a2a,0x2f2f00002f2f0000,0x2f2f22222f2f2222,0x3030000030300000,0x30303030f0f0f0f0,0x3030f0f03030f0f0,0x30f030f030f030f0,0x3333333330300000,0x3333ffff00000000,0x3f00ff003f00ff00,0x3f3f00000f0f0000,0x3f3f0000ffff0000,0x3f3f33330f0f0000,0x3f3f3f3f00000000,0x4040404040404040,0x4444000044440000],[0x4444444400000000,0x4444cccc4444cccc,0x4c4c4c4c4c4c4c4c,0x5050505000000000,0x50505050f0f0f0f0,0x5050f0f05050f0f0,0x50f050f050f050f0,0x5454444454544444,0x5544554455445544,0x5555000000000000,0x55550000ffff0000,0x5555444455550000,0x5555555510101010,0x5555555544444444,0x5555555555005500,0x5555ff005555ff00],[0x5555ffff00000000,0x555f0000555f0000,0x55dd000055dd0000,0x55dd00cc55dd00cc,0x55ff55ff00000000,0x5f00ff005f00ff00,0x5f5f00000f0f0000,0x5f5f55550f0f0000,0x5f5f5f5f00000000,0x5f5fff005f5fff00,0x7070707070707070,0x7777000077770000,0x8080808080808080,0x80808080f0f0f0f0,0x8888000088880000,0x88888888cccccccc],[0x888888cc888888cc,0x8888aaaa8888aaaa,0x8888cccc88888888,0x8888cccccccccccc,0x88aa88aa88aa88aa,0x88cc88cc88888888,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0xa0a00000f0f00000,0xa0a00000f0f0f0f0,0xa0a0a0a000000000,0xa0a0a0a0f0f0a0a0,0xa0a0f0f0a0a0f0f0,0xa0a0f0f0f0f0f0f0,0xa0f0a0f0a0f0a0f0,0xa8a88888a8a88888],[0xaa00aaaaaa00aaaa,0xaa0aaa0aaa0aaa0a,0xaa88aa88aa88aa88,0xaaaa000000000000,0xaaaa0000aaaaaaaa,0xaaaa0000ffff0000,0xaaaa0a0aaaaa0a0a,0xaaaa2222aaaa2222,0xaaaaaa00ffffff00,0xaaaaaaaa0000aaaa,0xaaaaaaaa00aa00aa,0xaaaaaaaa0a0a0a0a,0xaaaaaaaa20202020,0xaaaaaaaa22220000,0xaaaaaaaa2222aaaa,0xaaaaaaaa2a2a2a2a],[0xaaaaaaaa88888888,0xaaaaaaaaaa00aa00,0xaaaaaaaafafafafa,0xaaaaaaaaffaaffaa,0xaaaaaaaaffffaaaa,0xaaaaeeeeaaaaeeee,0xaaaafafaaaaafafa,0xaaaaffaaaaaaffaa,0xaaaaffff00000000,0xaaaaffffaaaaaaaa,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xaaffaaaaaaffaaaa,0xaaffaaff00000000,0xaaffaaffaaaaaaaa,0xaf00ff00af00ff00],[0xafafafaf00000000,0xafafff00afafff00,0xb0b0b0b0b0b0b0b0,0xb0b0b0b0f0f0f0f0,0xbabababababababa,0xbbaabbaabbaabbaa,0xbbbb0000bbbb0000,0xbbbb0000ffff0000,0xbbbbaaaabbbbaaaa,0xc0c00000f0f00000,0xc0c0c0c000000000,0xc0c0f0f0c0c0f0f0,0xc0f0c0f0c0f0c0f0,0xcc00ff000000ff00,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44],[0xcc88cc88cc88cc88,0xcc88cccccc88cccc,0xcccc000000000000,0xcccc0000ffff0000,0xcccccccc0000cccc,0xcccccccc0c0c0c0c,0xcccccccc80808080,0xccccffcc0000ff00,0xccccffff00000000,0xccffccff00000000,0xcf00ff00cf00ff00,0xcfcfcfcf00000000,0xd0d05050d0d05050,0xdd550000dd550000,0xdd55dd5500000000,0xdddddddddddd0000],[0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xeeaaeeaaeeaaeeaa,0xeeee0000eeee0000,0xeeeeaaaaeeeeaaaa,0xeeeeeeeeaaaaaaaa,0xf0000000f0000000,0xf000f000f0f0f0f0,0xf000f0f0f000f0f0,0xf030f030f030f030,0xf050f050f050f050,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0f0f0f0,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f000f0,0xf0f00000f0f0a0a0],[0xf0f00000f0f0c0c0,0xf0f00030f0f00030,0xf0f00050f0f00050,0xf0f000a0f0f000a0,0xf0f000c0f0f000c0,0xf0f000f0f0f00000,0xf0f02020f0f02020,0xf0f03030f0f00000,0xf0f04040f0f04040,0xf0f05050f0f00000,0xf0f08080f0f08080,0xf0f0a000f0f0a000,0xf0f0a0a0f0f00000,0xf0f0aaaaf0f0aaaa,0xf0f0c000f0f0c000,0xf0f0ccccf0f0cccc],[0xf0f0f0f00000f0f0,0xf0f0f0f000f000f0,0xf0f0f0f030303030,0xf0f0f0f050505050,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xf0f0fafaf0f0fafa,0xf0f0fffff0f00000,0xf0f0fffff0f0f0f0,0xf0ff0000f0ff0000,0xf2f22222f2f22222,0xf3f33333f0f00000,0xf5f55555f0f00000,0xf5f5f5f5f0f0f0f0,0xfaaafaaafaaafaaa],[0xfafafafaaaaaaaaa,0xfcfcccccfcfccccc,0xff000000ffff0000,0xff00ff000f00ff00,0xff00ff00fff0ff00,0xff00ffaaff00ffaa,0xff00ffff00000000,0xff0f00000f0f0000,0xff0fff000f0f0000,0xff0fff0f00000000,0xff22ff2222222222,0xff30ff00ff30ff00,0xff33ff33aa22aa22,0xff3f0000ff3f0000,0xff44ff00ff44ff00,0xff44ff44ff00ff00],[0xff44ff44ff44ff44,0xff50ff50ff50ff50,0xff550000ff550000,0xff55ff00ff00ff00,0xff55ff00ffffff00,0xff55ff55ff00ff00,0xff55ffff00000000,0xff5fff5f00000000,0xff77ff00ff77ff00,0xff77ff7700000000,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaa00000000],[0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffc0ffc0ff00ff00,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xfff0fff0ff00ff00,0xfff5fff5f0f0f0f0,0xffff000033330000,0xffff000055550000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000ff000000,0xffff0000ffffaaaa,0xffff0000ffffcccc,0xffff0000fffff0f0,0xffff00aaffff00aa],[0xffff00f0ffff00f0,0xffff00ff00000000,0xffff00ffffff0000,0xffff0f0f00000000,0xffff2222ffff2222,0xffff3030ffff3030,0xffff333300000000,0xffff3333ffff0000,0xffff4444ffff4444,0xffff5050ffff5050,0xffff555500000000,0xffff5555ffff0000,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0xffffaaaa00000000,0xffffaaaaaaaaaaaa],[0xffffaaaaffff0000,0xffffc0c0ffffc0c0,0xfffff0f0ffff0000,0xffffff0000000000,0xffffffff0000aaaa,0xffffffff0000cccc,0xffffffff0000f0f0,0xffffffff00cc00cc,0xffffffff00f000f0,0xffffffff00ff0000,0xffffffff22aa22aa,0xffffffff30303030,0xffffffff33003300,0xffffffff33330000,0xffffffff44444444,0xffffffff50505050],[0xffffffff55005500,0xffffffff55550000,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffc0c0c0c0,0xffffffffcccc0000,0xfffffffff000f000,0xffffffffff000000]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := decS stop_W 2 [0x781d0847f906a4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := stepQ (nl := 0) (nx := []) (decH stop_P_3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[678,677]]
def stop_d_4 : List (List Nat) := decS stop_W 8 [0x4f9206a5769606a5,0xf9b9085297f90395,0x281d0857f9085957,0x7f907951781d0354,0x29]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := stepQ (nl := 2) (nx := stop_x_3) (decH stop_P_4 4 [0x1]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 8 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[677,12,240,679,680,681,684,114,472,678,13,682,683,104,396]]
def stop_d_5 : List (List Nat) := decS stop_W 27 [0x72606a614266a896,0x9606a612606a0961,0x3967469506a6426,0x294f920396297696,0x96b908617f903396,0x3d0d64f92b908676,0x59617f9b90361760,0x64f9208596769608,0x4281d03617f90359,0x2079629769607961,0x3617f903796294f9,0x2976034a62972a60,0x7603c0d6297f9035,0x60384a672a603861,0x1756d0357f903857]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := stepQ (nl := 8) (nx := stop_x_4) (decH stop_P_5 46 [0x1830932000090492,0x1395290951904443,0x5916327866639295,0x875419721]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 27 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[13,36,12,343,240,157,104,286,153,495,486,40,114,87,137,302],[682,685,689,693,185,396,677,678,679,680,681,696,697,700,701,106],[472,530,683,684,686,687,688,690,691,694,695,698,699,702,2,259],[577,703,191,318,692]]
def stop_d_6_0 : List (List Nat) := decS stop_W 58 [0x25196a514256a896,0x42506a7142606a64,0x6a6142506a09717,0x2914263989742695,0x390972917260397,0x2942696039729126,0x89c9729746950397,0x1726039c97142639,0x6339712603909c97,0x61742a53397142a2,0x2619339717633989,0x3971261933909717,0x4263394a71769603,0x394a714f92033971,0x71726b90a9717453,0x6b9087126b90a909,0x87126b908097172,0x4695b908742696b9,0x3d0d717696b90377,0x714f92b903714260,0x2fa1985174503d0d,0xe2d0364269fa0864,0x3612e2d03096172,0x97ba2603096ba726,0x60a95971426a9598,0x971260a959097172,0x7260859714268598,0x859712608590971,0x7746950859742696,0x6193597142a26359,0x9712619359097172,0x263594a717696035,0xbb3714f920359714,0x71260bb309717260,0x6079097291726079,0x294269607972912]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := stepQ (nl := 27) (nx := stop_x_5) (decH stop_P_6 203 [0x77b719697d919519,0x952957575195197b,0xaf9e9b929d9b9562,0xb91a75e965b96950,0xa0a19ab19f961975,0x7916e969d91391a8,0x791a799a490a16f9,0x7a14141439169169,0xa4796a207a867a46,0x6b449aa9a204492a,0xadaca898989ba892,0x2902908acadabac,0x7029529575758a7,0x101010101010808,0x9640e94d95904041,0x991a99ea00a60f99,0x2020286046043959,0xfaea20bb242fa499,0xa90ba9121]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 57 [0x79c9729746950797,0x12607909c9717260,0x793c71769603797,0x3514f92037971426,0x961726aa3671b60,0x71726035c7126aa3,0x3a9897126035c09,0x372942a26037176,0x42a50399729742a5,0x1937291760389729,0x9260193097297260,0x63ea09617263ea62,0x34a729769603612,0xa7294f9203629426,0x2603c0d729745034,0x9c97174503c0d714,0x742a260387176038,0xa5038997742a5038,0x1938717603889742,0x8626019380977260,0x64260384a7769603,0x7450384a74f92038,0x60310d617603f0d6,0xa60361456d203617,0x36143a53d036172,0xe1d2603096e1d726,0x26f2d36126030dd6,0xe36126f2d309617,0xd517603b2d612608,0x3a6038cd613a03e0,0x645d3617603a2d61,0x34a6176033c6172,0x300d617f9035176,0x176]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := stepQ (nl := 27) (nx := stop_x_5) (decH stop_P_6 201 [0x1b0b1ba96a236ba9,0x9309309310920921,0x3934010101012130,0x2612613412a2a32a,0xbc93a2a979c91c91,0x492bc920b9a3a492,0x39595b413b3b3b3a,0x34a0315914a5914a,0x9892092632634384,0x4beaba25a5b4b5a9,0x90828289b23025a0,0x8358b34a2a048b33,0x1010101010101080,0x1010101010101010,0x9030101010901013,0xadaaa35a3a4306a0,0x10130934b2b01bf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 115 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[343,249,157,36,13,495,185,175,12,120,472,256,2,191,1,170],[153,530,577,54,7,4,0,3,8,396,286,104,277,201,302,464],[74,114,370,134,6,220,5,146,82,40,68,76,108,172,106,107],[683,684,685,686,687,688,689,690,693,694,695,696,700,701,702,703],[704,705,706,712,713,716,717,718,719,720,721,722,723,725,726,727],[732,733,734,735,736,737,738,746,750,751,752,755,761,765,766,767],[768,87,137,240,563,677,678,679,680,681,682,691,692,697,699,710],[711,714,715,724,728,730,731,739,741,742,743,744,745,747,748,749],[753,754,756,758,762,763,764,769,771,772,773,775,783,786,788,789],[791,98,140,186,280,305,475,698,707,708,709,729,740,757,759,760],[770,776,777,778,780,781,784,787,790,197,327,774,779,782,785]]
def stop_d_7_0 : List (List Nat) := decS stop_W 70 [0x214e036407e25036,0x6e5036142539b614,0xab614260384d714f,0xd7142034dd614250,0x539e989714260374,0x39897142506a6142,0x2942519396291425,0x9503982914260397,0x917425039829142d,0x982914250399982,0x6950397291425039,0x714253989c972942,0x5039c981426039c9,0x142503909c981742,0x533971d1d4253397,0x71426339897142a2,0x2539ec6174533989,0x533979c425339614,0x1426193397190d42,0x3398142d95193398,0x5193399981742519,0x6142519339098142,0x2603397142530d39,0x3398126033909717,0x4695033981426960,0xa9714253394a717,0x7425b90a981426b9,0x871425b90a90981,0x42d95b90881426b9,0x899817425b90881,0x425b9080981425b9,0x5d03742695b90871,0x971726b903714265,0x696b9038126b9030,0xd7174695b9038142,0x42fa0a96142503d0,0x2fa1936142fa0861,0x38ad6142e2d03614,0x37142d9fa0371420,0x42fa039971742fa0,0xfa037142fa030971,0x37142d3e03614269,0x13d03097172513d0,0x1936ba4250a96125,0xba425]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 869 [0x505050505034e939,0x5905903439339050,0x7070343474743030,0x2e9398280392390,0x8207070207070707,0x8724924980990990,0x929792979384d382,0x9299229992999297,0x29d4d292e9992299,0xd1d1b21b2d4d2c1d,0xe1d21a21a21b21b2,0x1d12d02df1d2b27a,0x29a4d292291a22bb,0x1a293295a1a7bc1d,0xd1db1d291a291a29,0x1a21a2b1d2291a29,0xa2a2fa2fa2fa2fa2,0xfa7b6e1d22afa2af,0x1a22b2ab9b8b6096,0x8b32a1a65af1d32a,0xb621a262626bb1a6,0x2d291a68a32a5a2,0x92981d12d299b32a,0x2298abb2989ab298,0x623909395a89cb29,0x8965a89393ebdbcb,0xa2993eb8963896db,0x2999298929892327,0x1d32dd91a22d291a,0x7b22d7937329229a,0xd93fb795a32dfbcb,0x9323093093293293,0x92092092292d922,0x9299209209229092,0x1b22932309309329,0xa272d927927a2992,0x2792a791c0c2792f,0xa1a290c792a29229,0x2922912292292292,0xa1c7912a129212a1,0x21a21a2292292d92,0x4936932293209209,0x12c0cfbdb8b38083,0x3933931ceb9b1808,0x9e4d42d3ab393803,0xb52dbb5b80c92c37,0x7929c93c93c932c6,0x1a42d2981d291a29,0x3b4c3c23b2a1d52d,0x924c3b1a3c292292,0x292292797c6c5c26,0x92292292298c1a5c,0xa88a296c792928a7,0x79879828a8c897c8,0x93a79695c3c79028,0xa6c4c19c793a83a7,0x5df4d793a7c13a83,0x39c6b15dc98c9c30,0x93593c9d9c939339,0xa3ad9793793c9d9c,0x9e98a15d1af4d898,0x929921a8a99e9399,0x248a272721a21a29,0x24e9499299299299,0x99299262d992891a,0x772d4272721a21a2,0x9499499429929924,0x1a2d92291a2462d9,0x74742727272721a2,0x4743923909209394,0x7927272792727247,0x94bcac7927797797,0x4747909790979477,0x9d94794797272797,0x39a37ac343434347,0xd943434343731a34,0xd294bc34343c4d34,0x94aa499474c4d472,0x3235935932343933,0x9d94d94ac343433a,0x3999e9394bc3434c,0xaa29aa29aa2499e9,0x9247474299299929,0x2292499499429929,0x47474747474742d9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 70 [0xa426036ba4250ab6,0xd95037ba4203496b,0x997ba7425037ba42,0xa42503097ba42503,0xd036142650d037b,0x974250d034964265,0x60a95971425a9598,0x98174250a9598142,0x85989714250a9590,0x5974251985961425,0x42d9508598142608,0x5999817425085981,0x4250859098142508,0x5359742695085971,0x142a2535971d1d42,0x2535971426359897,0x81426193597190d4,0x93598142d9519359,0x2519359998174251,0x3614251935909814,0x17260359714225e0,0x6035981260359097,0x98142039ad614269,0x5036ad7174695035,0x4a71416e25037142,0x42562e0371425359,0xf3e0361456e50361,0x50361420a0e36142,0x371250e0e361466e,0x2d950bb3814260bb,0x3998174250bb3814,0x250bb309814250bb,0x798291426079714,0x7425079829142d95,0x8291425079998291,0x5079729142507909,0x1426079c97294269,0x9c9817425079c98,0x1726037971425079,0x6037981260379097,0x1746950379814269,0xe2503614250793c7,0x50361416d50364e6,0x364250364d6e1d42,0x14291d0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 794 [0x292499e93999e939,0x939474742992992,0x2324747439239092,0x82d3237373732727,0x430930934373492d,0x43d9434372723747,0x439a3782d3434343,0x9434343429373293,0x439439492d34343d,0x323392393a23a239,0x3a309309309323a2,0x3232309323093093,0x7395a9acc292293a,0xdccc623972397239,0xc8965a4893943aec,0x922989ec4896896d,0x95a89fcc1d2991d2,0x99299929d1d99298,0xb29262d992899989,0x2292290b20b20b21,0x27e1d22a0b20b289,0xd10d00d60bfc627,0xe94f1d2a89242b22,0x89600d2a8965a489,0xa5a42b289264230d,0xd2a402d8928928a2,0x4d72d8a12d898a10,0x30d20d89298948a9,0x991d29892327a28a,0x3292295ad99aa2d2,0x797795afccca2d79,0xb27272d927927a2,0x7922a450d40d2792,0xaea40d792a4ead94,0x2ea291d9ea2ea2a9,0x7912a429ea12a4ea,0xa79ea3979392a50d,0x93a79ea59795979e,0x47969793aac793a7,0x5a00ddc793a7982d,0x4bc13a160d340d79,0x350d10dec13a192d,0xd320d3a43a43943a,0x3739a60d37925db2,0x9a39a7a9a7a9a39a,0x3a2121b4d37a9a7a,0xd6b5a30d3a43ac94,0x3d9c9d9c97359360,0x9d9c994d2934343a,0x9729359295929d9c,0x2d294b292294d945,0x92d94b22925ab4db,0xd9792c9259259727,0x9779279279279279,0x2792792792979277,0x9479479259795979,0x2979479279477977,0x4979497929792979,0x7272792792979229,0x9239292792792792,0x23d2dc2d23242390,0x293793c92923c929,0x92c92299ac2d2923,0xd37932923c932922,0xd80d70d2092092d2,0xd9a2970d3292390,0x8928a3892293229a,0xd298990d298980d3,0x3bc0db0d23b28aa0,0xd3b89b0d29229e9,0x9c2d3a7933a3493c,0xd2d3a1d0db0d70d7,0xde2d793a0c0d80d1,0xd5bc90d0d335d90,0xe93e989e93d0d6ba,0x89389e9395be2d89,0x3903897373897897,0x9e939070707070e9,0x73732727237e9390,0x2128a7272128a323,0x121239171712e939,0x1259159]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 70 [0x25d1e361260354d6,0x6039a7142036c614,0x4d6126039a097172,0x61406d5036142539,0x726038a71260d4d3,0x25036126038a0971,0xe0361b6d2603641b,0xc61260344d614224,0x614293e03617603f,0x14db5036142581e3,0x6e2503614233e036,0x26036142a3e0364d,0xd6a0d4203496a0d4,0xd7e1b20361420373,0x2603641b20373d64,0x503641b20349641b,0xca641b503996741b,0x96142603d3617603,0x426392d614203d34,0x26036142392d4961,0xed61260c4d361a6d,0x4269500a87142030,0x30a0971726030a7,0xad61425036cd7126,0x614244e036142032,0x45aa37c614db5aa3,0x25aa861425aaa961,0xaa34961426aa3614,0xa37142d95aa37142,0x1425aa399717425a,0xb539b61425aa3097,0x39b614537c9b614d,0x3614239b4961426,0xc614db0349614db6,0x614037c496146037,0x42034ed614253add,0x3acd714a6e50361,0x97172603e971425,0x1426035c712603e9,0x17425035c8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 1096 [0x2151513959159139,0x9209390923909209,0x4271712127273913,0x702070707070242,0x510b900900904207,0x41414ca414141ca1,0x505014145454101,0x4741091091091091,0x2141515159159147,0x416d169151427171,0x14e9394141454141,0x390ba5ba50505050,0xb912515151214391,0x1515121439139451,0x3959159141259159,0x4391394691691691,0x6915694691691191,0x46946916916913a1,0x1914146911914169,0x4694591591691691,0x4141251512141469,0x1512141412515121,0x50505014e9394125,0x5014391390505050,0x1390505059059050,0x1050505050501439,0x5050505040141015,0x4542989009009042,0x8929895895892945,0x9454545454548929,0x94b2942989545458,0x54542989294294b2,0x5050505014391394,0x515105050f2d5050,0x1050501415050501,0x2d505050145454ba,0xba0505050505050f,0x105050505014ba15,0x5149149149151695,0x45151f2d50505151,0x1491491191410501,0x4141491449449449,0x6946946941191191,0x6916916914694694,0x9141516914119141,0x141454b945151511,0x11914151b9159159,0x2950505050469169,0x29404b04b0294294,0x14694141415148a4,0x5914141415141415,0x9139191451514591,0x5915911914391911,0x9174747410910914,0x1091290929092910,0x929092942942909,0x929109129747474,0x9429091091290929,0x9994994299929ca2,0x7429929922929922,0x4992992992992474,0x9299299499499499,0x4ca4747429929922,0x74747420920924ca,0x1091209209212092,0x9413d03d1209109,0x4109109141091091,0x1414120920921747,0xa14ca40903d41414,0x4141d9414141091c,0x2091091212113d41,0x2121409409412141,0x6a16a12091091091,0x2121416a16a16a14,0x1b91214109109141,0x14151451512091f9,0xa16a1f91b9141214,0x16a16a126a214146,0xa12121214141216a,0x246a46a424126a16,0x42426a26a2294294,0xc939246a46a42292,0x92e929259229d929,0x516a03d12984d293,0x13d146a4141416a1,0x241239724141516a,0x9e9414c91433d23d,0x8923d2922]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 70 [0x4e0361425035c098,0xea614b6e50361423,0x42603a98981425a9,0x3a97174503a98981,0x612603a909717260,0x942a2503714258ea,0x38981436e250372,0x9174503898291426,0x9372914503899982,0x2d95019382942601,0x9829742501938294,0x1930982942501939,0x6142671d36294250,0x4263ea614271d349,0x953ea71423ea4961,0x997174253ea7142d,0x4253ea09714253ea,0x6030972917260371,0x3729426960372912,0x425034a729746950,0xe0361426015d3729,0x8142503c0d714263,0x389c9814260389c9,0x97172603c9717450,0x4203fdd61260309c,0x1936c614203dcd61,0xe03642036c7a6420,0x9842a25038714204,0x4503889814260388,0x3871450388999817,0x2d95019388426019,0x3899874250193884,0x2501938098425019,0x26038714245e0364,0x6038712603809717,0xed714203ecd64269,0x746950387142503f,0x6e250364250384a7,0x324d61426d503614,0xbd61497e50361260,0x6142506fd6125032,0x635d03642191c33b,0x142503fd612]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 942 [0x43923933d4892989,0x1451512591591212,0x9929924125151214,0x9299299229992992,0x390a272728929922,0xa1194e0dcc392392,0x85869823d184e0d5,0xec4c833d1e0ddc3c,0x9229992992992992,0x2992299929929929,0xaca0aca0a70a70a,0x963d53dda9a43d29,0xa590a29d929a4d2,0x7b30a143d0a29359,0x315a3153d0af0d31,0xa239315a3163df0d,0xa2a11d01d209282f,0x201d32a282da2a3d,0x63da2a622922939a,0x61868611d3da2a29,0x8151851516717171,0x6096096096816181,0x7676360960963609,0x83d73d3637373736,0x930a30930930930a,0x630960a090a30930,0x773d0a30a30a3767,0xa373ca3d90aca0a,0xd8b83d0a30a30a3,0xa50a10a01df0d87,0xa50a6921d73d0a3,0xa50a10a11d880d9b,0xd83990dab83d0a30,0xaa0dbb21d45d0a93,0x29da3921d0aa3d8d,0x9daa3d9a93d2981d,0x3919636863933933,0x3593593636393396,0x3c9d9c9393391936,0x3193193e9d939359,0x98a65d9a55d29198,0x2965d31dcb1955d3,0x9858319319831d5a,0x31931931db0ddb86,0x8583535353c0deb8,0x8535360960963835,0x8360960963838353,0x9609309360960963,0x962962976360960,0xa629097676763096,0xa6296296090a090,0x3536359359363636,0xaa89398991d290a5,0x136d3dc3d89b3d29,0x4141dfc313b3d423,0x41341d5a31313c3d,0xb20920925a313d3d,0xba2a3861d51d2820,0xd2a89889ba8922a3,0x8929892989289251,0xdba2a3892ba2a382,0x1218287878727261,0x1318691691259159,0xd5c869858586983,0x4313171d451d41d0,0xc4561d10d6c45469,0x8271d75de3d820d7,0x8987878585828585,0x59528585827a27a2,0xd8c8ba5828c92592,0xbae9398971df3d30,0x3d29aa892989da89,0x9aa4aa89baf3d89e,0x4242525252528928,0x4252525252892892,0x7242454542592592,0x7237373272723272,0x7237373232424272,0x3234343737343272,0x272324e939427272,0xd947474323737327,0x4747474299724d94,0x9747425925924247,0x7897892727242428,0x9589589259259289,0x28924e9394747428,0x427272892727]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 70 [0x542e037142503cd6,0xe0361ae425036142,0x7142603f0d742552,0x6d26036174503f0d,0x314d614254e0361c,0x603717608c361260,0x714283e0361436d2,0x60310d71425039cd,0x99717450310d7142,0x1d2034961450310d,0x3496142b3e0361d,0x371420339d61f5d2,0x1742a5037142a260,0x603896142a503997,0x5d036196d2603617,0xfd614232e0361262,0x61426051d6142505,0x4260ec6142051d49,0x4260371420ec4961,0x3b0d69c42603619c,0x49614264e0364260,0x420349b0d69c4203,0x3d603614250379d7,0xd361463d03496146,0x140c2d34961460c2,0x60304d7142504fd6,0x1937142519ab6142,0x142502cd614295d0,0x95d036190d203496,0x9614501941e37142,0x253d5037120372d4,0x60371450193da714,0x142603c9d714253d,0x193da7143a601937,0x971726019371460,0x1426019371260193,0xd019371425e1e037,0xe6d4250193714233,0x5019371420b01937,0x961426020d61470d,0x14260ab6142020d4,0x1420ab496]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 951 [0x2892892992747272,0xd94d94e93e942727,0x47e93929e9394373,0x37373da729729329,0xca89ca89329e9394,0xba49ba49849889ba,0x8393394983978339,0x238304d83498304d,0x93b9323493493493,0x3593493493238384,0x3493593593832359,0x3493193838349349,0x96938304d8698349,0x6986984934934934,0x8196198683693193,0x9859869869819686,0x9319e93986986985,0x4e93e9196339c93d,0x914d439339439339,0x434f9c914d434b9c,0x3232327a27a23493,0x3593493493232319,0x3194934932349349,0x3434349349349349,0xd193434319319319,0x9b3d43d3393a2d22,0x5a32d24d01926d01,0x9b919c9c3d53d419,0x19a1d0524d019b91,0x919f919c9d3d63d4,0x934931914d35019f,0x24d1949194934934,0xd31df0de0d35afb3,0x9349363034931941,0x9363493493493634,0x365965963630493b,0x6349349363493b9,0x76aa6aa7e9aae939,0x9394aa3637373676,0x373737aa7aa3aa4e,0x93636393394aa3aa,0x493493634934934,0x9309303636303493,0x6309309309363630,0x6096349319493493,0x6096196193636309,0x930931936319609,0x9019619619363093,0x1900900900901961,0x196190196096096,0x9609600906059059,0x9619091961901960,0x1961901960901961,0x619c9d9c93961939,0x36192919c9195919,0x363093f93b931936,0x919363636309319,0x193193f93b936319,0x6309309309363093,0x7197196e93919363,0x9391906390707019,0x7619019686391961,0x707070199919676,0x9699699606070707,0x6996996299929992,0x196196191191629,0x901967a67a60197a,0x1901961961961961,0x9070705907070196,0x7a67a6767619c961,0x9009067a07a019,0x6996e96196190196,0x60d907a065976d97,0x7a85d0669649669,0x90785d6060639049,0xd01940d0c1818600,0xc181804906951d01,0x69049061d11d50d1,0x9d91c91061391390,0x202c9280c9601d9c,0x69069082820c920,0x8206908069069069,0x9721939190392390,0x7070197197192723,0xa90a9020a90a9070,0x7197272190192a90,0x19719]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 70 [0x26030d614273e036,0x31d6142030d49614,0x6142031d49614260,0x42031bd6142001e3,0x35e036142e3e0361,0x6036142033bd6142,0x3612603f3d61d6d2,0x43aa1d0361e5d260,0x3a033b6143a60361,0x6d503614603da614,0x34d614250b4d6144,0x361425d2d3614250,0x612603c3d61420b0,0x416d6036176d2603,0x42603614603ccd61,0x41d74260364d6e1d,0x260341d097172603,0x6394d61426f2d361,0xe361406d6036142,0x717260311d714606,0x6d60361260311d09,0x6ed6146030bd6142,0x3714260ebd614260,0x2d5d6036142d5d60,0x342d74260387d64,0x61426e603602d142,0x2603b2d714612e03,0xa6036143a03da614,0x603613a603096173,0x36143a603b2d7172,0x3a0322d602d143a0,0x3da6142603a2d714,0xda71603da0961760,0x5e603da614603a2d,0x3e9d61446d603611,0x4d614260b4d61460,0x14260d2d37142603,0x263ead61426d2d36,0xe603614b5e603614,0x61d71260309614a5,0x142603]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 1229 [0x590590192190192,0x190202192092092,0x902019009009009,0x1902021920920920,0x192193919039239,0x2092019009009009,0x2192190192009009,0x90090090219019,0x9200902019009009,0x9019219091921901,0x921905905901921,0x9092092190192092,0x190201905905901,0x2190192092092019,0x192b919219019219,0x259219b9209f9209,0x9019219019219259,0x90090828200900,0x282059059059059,0xf9028207070b90b9,0xb90b90a90a90b9a9,0x2b9a90a90a90a920,0x90f9a90800900908,0x90a908282f920f9a,0xa90e9390a90a90a,0x68249272872720a9,0x7878681649149161,0x6070707070707086,0x4904905905906868,0x60a90a9065965960,0x900900900906868,0x90686860090090,0x9059059009009009,0x396390a90a900900,0x7070090f90b9080,0x91f91b9168390505,0x6a9618391398a91a,0x7673913963909609,0xd167171716767616,0x39639876768a5d95,0xa91a917171716868,0x1a995d836d1a9151,0xd81a9151858a9818,0x878109109181a9a5,0x9160960961091717,0x8c5db5d160910910,0x9160910910916161,0x1f91b9161818a91a,0xf91b918185151609,0xb5d16a9618a91a91,0x8181846d1a9151a9,0x8a91515c5d1858a9,0x6a91f91b91616181,0xb910a91a916a96a9,0x96a9610a91a91f91,0x910910916163913,0x6109109104914916,0x9109109161609609,0x960606d49149160,0x9109160910916096,0x9049009109109160,0x9068649649686064,0x9064904904904904,0x91b9161616064964,0x616104914916491f,0x490491491f91b91,0x9ca1394913909139,0x9f9134d839139863,0x8a98b9491491b91b,0xa90a90f901818a9,0x1491491814934d1,0x90a90a90d5d49049,0xb91b9a910a90a90b,0x8101a91b91a91a91,0x516910a90a90a901,0x490b90149169181,0x91069069049049f9,0x7878634d81856d16,0x9069069070707878,0x6906906906906906,0x6906908690b90b90,0x9069009009086690,0x8390396039063906,0x8391395839783969,0x914916944d86944d,0x181698698b9f914,0x1f91f91069069f9,0x587844d101810691,0xf90181851b95181,0x505050f90b90181,0x5050f90b9080505,0x7070783978039656,0x6768676760505070,0x4914914916168649,0x8613913984914916,0x7086787860686181,0x5050505070707070,0x1491616064964960,0x1610491491649149,0x605151651f91b916,0x50f90505b906868,0x8105059059080505,0x8391395139050501,0x839139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 67 [0x760309614203e0d6,0x382d717260361d71,0xd612603e0d617260,0x61769603617203e0,0x42603a4d717603fb,0x6034a71426033c71,0x393d614f92036142,0x3eb61bc260361420,0x361426005d371260,0x166d26036186d260,0x2600c614260300d7,0x26cb36142608b614,0x33ad6142637b614,0x603614b1d6036142,0x36142f4e0361470d,0x1bc20349614f5e20,0x200c496120349eb6,0xb349614208b49614,0x49614237b496142c,0x470d0349614b1d03,0x37dd61742545d371,0x4a71745033c71425,0xd717503eb6174503,0x1720b03617450300,0x349d61450300d997,0x36120b030961420,0x6142b5d03614e5e2,0x2030ad61bc2b5d03,0x8d61203eb93d61bc,0x14253e0361203eb8,0x2c3e03614253cdd6,0xc7b642b25cb3614,0x8b61420b00c61425,0x614258b7b61425cb,0x420bcb361420b08b,0xb37b6425cb35a61,0xed614237bd3d6142,0x142539dd6142032]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := stepQ (nl := 115) (nx := stop_x_6) (decH stop_P_7 1000 [0x16918f951591f918,0x9049149149169815,0x690690490f94904,0x1b91b91491516915,0x1691050181505149,0x14ae5d1818151815,0xf951818151814a15,0x14a14a181514a181,0x94a0d5d4a014a14a,0x10b9f9151515050f,0xa14a14a14a81514a,0x60d9c2c050504a04,0x71d21d54d8698d0d,0x690f5d6964d0690,0x4d85069069069069,0x504904904904907,0x1390505050181505,0x9103901398391398,0x13954d8e2d395813,0x3d93db2d42d01839,0x35d25d05de4d64de,0xf5d50505075d45d8,0x505059050505050,0x505068605050508,0x50b9050505068686,0x505050505905080,0x233933905050383,0x50b905050508282,0x590505082820505,0x82393239050b9059,0x283923974d839339,0x8282050505050508,0x6851516515151616,0x505050505050868,0x5165151516160605,0x5068605905906051,0x5050f90b90686050,0x95b9068686505050,0x6860505050f9050b,0x5050505059059068,0x6050605050506860,0x8050508050505068,0x508038350505050,0x6816168685860686,0x9060506019086858,0x808605061961901,0x4a0686505050505,0xe5d418104a04a04a,0x412717121214ca47,0xd04b9c954d45b540,0x464d0f3da3d5a52,0x3050503430c90505,0xa343534a374d43c9,0xa04a04a04a034a34,0x5343c93050504a04,0x343035303434353,0x5905050343050343,0x5050646050505050,0x4504605060505050,0x3430505050405050,0x3535353535353050,0x4303430353535050,0x505059059050503,0x6141416717161616,0x4515165915917171,0x9019606505050646,0x6190196019019061,0x1964619019019019,0x1616196194194194,0x1916161619619119,0x1941964196196191,0x6545454194194194,0x1961961941941964,0x9019619619119161,0x6196190190601901,0x600900904605050,0x474746]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 487 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[157,13,343,153,118,3,36,495,120,313,0,1,4,68,2,170],[256,185,175,172,220,464,249,577,466,12,472,201,54,134,114,318],[632,486,530,191,286,7,74,475,563,305,6,344,596,462,665,5],[8,469,594,376,277,396,364,536,238,585,411,477,280,1077,327,292],[253,393,679,682,816,819,827,834,1017,1048,1095,302,370,503,653,1098],[240,681,1041,1043,1074,542,685,687,688,689,690,691,692,693,694,695],[696,697,698,701,702,703,706,707,708,709,710,711,712,713,714,715],[717,718,719,720,721,722,723,724,725,727,728,729,730,735,746,757],[758,759,760,761,762,763,764,765,766,767,768,771,773,774,775,776],[777,779,780,781,783,798,799,800,801,802,803,804,805,806,807,808],[809,810,817,820,821,824,825,826,831,847,855,856,857,883,884,891],[892,893,894,895,898,899,900,901,902,903,904,905,914,915,916,917],[922,923,924,925,926,932,933,934,935,936,937,938,939,941,942,943],[946,950,954,955,966,980,1002,1012,1015,1016,1032,1038,1039,1049,1050,1075],[1082,1103,1104,1109,1137,1159,222,259,358,421,524,548,554,608,671,684],[686,699,700,704,705,716,726,732,733,734,737,738,739,740,741,743],[744,745,747,748,749,750,751,752,753,754,755,756,769,770,772,786],[793,794,795,796,797,811,828,830,838,839,843,844,845,846,848,849],[850,851,852,853,858,859,860,861,862,863,864,865,866,867,868,869],[870,871,872,873,874,875,876,877,878,885,886,887,890,896,906,907],[908,909,910,911,912,913,918,919,928,929,931,947,961,962,963,965],[967,970,971,972,973,975,977,978,979,981,982,985,986,987,988,989],[990,991,992,993,994,996,997,998,999,1001,1005,1008,1010,1013,1014,1019],[1020,1021,1022,1023,1024,1025,1026,1028,1029,1030,1031,1037,1040,1042,1055,1056],[1061,1062,1070,1076,1079,1080,1083,1096,1097,1099,1100,1105,1106,1107,1110,1111],[1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1122,1123,1125,1126,1127,1128],[1129,1130,1131,1132,1135,1136,1138,1139,1140,1142,1152,1153,1154,1155,1156,1157],[1158,1160,1161,387,489,571,602,626,677,678,680,683,731,736,742,778],[782,784,785,787,788,789,790,791,792,812,813,814,815,818,822,823],[829,832,833,835,836,837,840,841,842,854,879,880,881,882,888,889],[897,920,921,927,930,940,944,945,948,949,951,952,953,956,957,958],[959,960,964,968,969,974,976,983,984,995,1000,1003,1004,1006,1007,1009],[1011,1018,1027,1033,1034,1035,1036,1044,1045,1046,1047,1051,1052,1053,1054,1057],[1058,1059,1060,1063,1064,1065,1066,1067,1068,1069,1071,1072,1073,1078,1081,1084],[1085,1086,1087,1088,1089,1090,1091,1092,1093,1094,1101,1102,1108,1124,1133,1134],[1141,1143,1144,1145,1146,1147,1148,1149,1150,1151,1162,1163]]
def stop_d_8_0 : List (List Nat) := decS stop_W 70 [0x5037971425339797,0xdd71425033dd7142,0x417e250371425031,0x35dd7142503d8d71,0x7139e42503714250,0x50384d71425032dd,0x7d79ae1425037142,0x4250374d71425032,0x9a3971425b933971,0x714250398a714250,0x5039e97142500a39,0xc972914250397142,0xc1d2533971425039,0x3397142533989714,0x1425339cc71ac425,0x3394c71425193397,0x4971426033971425,0x2d95033981420339,0x9998174250339814,0x2503390981425033,0x3981426950339814,0x25b90a971a142503,0x2e0371425b908714,0x71425a2e03714257,0x555d03714250318d,0x3714250377d7142,0x142b9034971426b9,0xb9038142d95b9038,0x1425b90399817425,0xb90381425b903098,0xa1425b9038142695,0x5fa0371425033971,0x25037142fa036142,0x7142513d0371b8e4,0xba425036ba142503,0x50d036142550d037,0x5971425379597425,0x14250859714250a9,0x359cc71425359897,0x9714251935971425,0x4203594971426035,0x3598142d95035981,0x4250359998174250,0x142503590981]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3412 [0xd98d98d979d98919,0xe9559e955919e979,0x798d98d9559e9559,0x979895198979d989,0x9889798892989298,0x9e979e9798988988,0x95e979579e951951,0x95e9795879579857,0x9898d98d9891979e,0x559755985858979d,0x9e95598559755939,0x9e989d989559e955,0x9e9898d98d989e98,0x291291191d989e98,0xe9d919d919d9e915,0x939d97d97d939d95,0x91818d97d97d9e9d,0xd95d95d95e91e91e,0x89e989d9e9d9e915,0x51d9898d98d989e9,0x9539d919d95d95d9,0x79d979d915d9539d,0xd929d98d929d98d9,0x7171717151797d97,0x9559795171717171,0x5597559757529592,0x9f6e7559d6e75597,0x97d97d979d979155,0x9592955985171717,0x5985395597559852,0x98d91559e9559995,0xd9893a893a89d98d,0x85d951d9893ad93a,0xd958d919858d95d9,0x9d98d98d98d98958,0x8d98d98919d98d91,0x9d98d929d907e8d9,0x9d97d939d9892982,0x9789789795797d93,0x8895889789578978,0x98899c8891989889,0x7939898892989298,0x7953987977917e78,0x7953a793a793a798,0x7989795795795795,0x93a898893a893a89,0x9893ad93ad9893a8,0x95929559e958979d,0x975593979559e952,0x9559e9559e953a55,0x89559e9559e9559e,0x8950ab980d0a8979,0x9795795795795795,0x89e9897989b9795b,0x2b192be989e989e9,0x3a13a12be9192be9,0x13a12913a12913a1,0xa13a13913a13913a,0x9e9ac53a13a13a13,0x3a559e9529592955,0x53a5593a55939559,0x3a2b3a2b8915593a,0x89e989513a13a12b,0x91989e98919e95e9,0x9e989e989e989198,0x398927ee98929892,0x9789b979b979b979,0x89e95e98953a8978,0x9579495795e989e9,0x98979e95e9795e97,0x6ad0a89e989e9897,0x95190ab90ab90ab9,0x791955919559d9d1,0x98d9891949194919,0x5929198979d9898d,0x9592955985195929,0x4951959195594952,0xd989559495598559,0x989d98d98d90bd98,0x9898d98d98949894,0xd90d94ad98949894,0x4904908d98d904a0,0x95d9502952905490,0xd98d904904904904,0x490490d98d98d90b,0x90d94ad908d98d90,0x59854a559195190d,0x9495195919559495,0x8d94a55949559855,0x498ad98d98d98ad9,0x4ad94a8a8d98d98a,0x801901980808ad9,0x90e9058d98d90808,0x95d9858d9505e90e,0xd98d0dd98d90e90e,0x8d98d90e90e90d98,0x79579505e9079d90,0x979e979579e95795,0xa0e0d79ea7907ade,0x490490f0d490490e,0x9a01949190190490,0x11d0490490da01d0,0xfa51d9a41d31d21d,0x591950e90490799a,0x59e9519591955919,0x90e9559e95e95e95,0x90490ea061d79ea7,0x5a0da71d09a04904,0x399a1909a091d81d,0x799a799aea19399a,0x5aea195aea5aea5a,0xa79ea798795a79ea,0x99a798d98d95a79e,0x7919ea1981979d97,0xadd919d979397989,0xd939d99ad79d9498,0xd90bd90bd979d979,0x961de0d8ad0dd98a,0xdb1dd99a8afba1dd,0x83ea3193639ad970,0x8198383838379819,0x38379ea79ea79c1d,0xa8196a1938979198,0x88919aadea198936,0x898898898898899c,0x1930b30b38898898,0x383838919ea89ea3,0x9498983838898898,0x939a389838389498,0x98949892b4989198,0xa89499a498949894,0x9894989498949893,0x9894989498949894,0xf0de989e989496a4,0x6a0b6a89e989e989,0x91989e9bad896a0b,0x89e989dad1d899a8,0x12d02df1de1d89e9,0xd81981989889e99a,0x919e9198190b1922,0x98988989ae989e98,0x86ae989e989e989e,0x99a89e989e989889,0x8898899a68988988,0x2a59889859889859,0x59762a592a675976,0xa593a8980d592a67,0x85988985986ad893,0x1d8959868659889,0x8a1d68689889871d,0x68686898d1d89686,0xd952d42d32d68968,0x808029080290d90,0xd98080d98d980808,0x2ad92ad97d97d92a,0xda0da02ad97d97d9,0x9da0da0da0da0da0,0x98d90da0da08d98d,0xa0da0d98d98d9fbd,0xd9598d95d909ad9d,0x95a0a2b5ad939d95,0x5a194a5a195a11dd,0x39763964a06e1dd9,0xa2b0a2a656597656,0xb1d681d21de96560,0xb32d6f1d190b619,0x34a63d962d630d6,0x5379353793979353,0x3790383793493193,0x1d30a2b0a3397339,0x5d95a602d370d5a3,0xbd919d95d98d98d9,0xd90a2b0ad9790d90,0x96342d612d91d41d,0xa795a795795a55a7,0x5795a79b9793a795,0xb4acad51d795a79,0x4a69a34939a52d4a,0x590a2b0a34a5a62d,0x503793535979353,0xda08019019490379,0x505e9d4904904903,0x9490490790549079,0x5a0b90b90b904907,0x92d82d5a0da72d0,0x9497949794979079,0x79490490792b497,0x9049049079049049,0x490b90490794904,0xd0daa2d09a049049,0xf2d9ae2dd2dc2db2,0x290fa02901909afa,0xa0fa05afa0fa0fa0,0x5ab95ab95a39019f,0xb90fa0b90fa5a39,0x805a0b90b90b90b9,0xa05a35a0b90b9080,0x90a50ab90a50a190,0x90a490ab90ab90ab,0xa290a290a490a194,0x90a70a70a390a490,0xa490a490a70a193,0x8080500a80a80a49,0xa802902980801950,0x9397a2a7a2a7a397,0x97a497a497a497a1,0x4934937a01949194,0x197a302a32a30190,0xa049050490501949,0x9049019490490797,0x9397939794902902,0xd09a1a192a1a0497,0xa491a0490490dada,0x904902b490501a81,0x490290290490194,0x1a01a0490397939,0x9490490490790198,0xa990a990a990a01,0x80800a990a990a99,0x308a2d72d0308080,0xbb3831a380808080,0x8dad08383838383,0x3d3083838308099,0x9080290d9023d13d,0x80808080d98d9802,0xd90d9da0da0da0d9,0x98d98d9bbd98d91a,0xa0da0da08d98d98d,0xd90d90d93cd9da0d,0xb5a195a1939b2d5a,0xb0abbd939bb3919b,0xd82dd95a7905ad9b,0xd939d919d91949c2,0xd919d91949d939bb,0xd9bb0abb19d91949,0x6333dd930dd9803d,0x9319391933930379,0xd2d5a37903837934,0xa60a6bb339bb5a39,0xad919d919d9bbd95,0x1ae2d92dd9790d91,0xaf2d796313d60a6,0x7e5a195a19395a79,0xa791a790a5a39193,0x35a3c23d5a85a0b5,0x34a5a33d4a65a349,0x3019019490790490,0x1901949019019490,0x95591951903da080,0x8559795598529592,0x1949559495598559,0x9559495598559495,0x8301949194919791,0x529051903793083,0x4904953580580529,0x30b30b3390194919,0xb0808383838339,0xb30b30b30b00b08,0x800b08083838383,0xb54a51904a04a30b,0xbd19fad49ead5850,0xb80b47e43d80b80,0x95bd4bd3bd2bd1bd,0x53535350519990b9,0x8383019059935993,0x2982938329357e83,0x1a35191a81a81a30,0x4194045353535835,0x29043d4019419419,0x30b30b3393402940,0x3430404040401939,0x45151917bd6bd304,0x41ac456c415418bd,0x411941953d419415,0x1291414141414141,0x9b19b19b19b12914,0x41419b13919b1391,0x4519414141414141,0x453d196c9bd459b5,0xddbdcbdbbdabd49b,0x4054051949bfbdeb,0x4979579579579505,0x9029049791949795,0xb790b7939794902,0x1a1941a049793979,0xa490a490ada0cd0a,0xab90ab90a490a490,0x81a0ab90ab90ab90,0x919b95b95b95191a,0x91a2cd1cd8b981ab,0x8079019519d9d81,0x8383049559497908,0x4955949ac5037930,0x598bd45594559ead,0xd79ea79049559495,0xa0490490490ea063,0x93d83d5a0da73d05,0x4954907ad490790,0x4049795fad490549,0x4904904956c4905,0x507949049049049,0x490ea0a3d79ea79,0xd09a0490490b3d49,0x4df3de3dd3d0dac3,0xa791909afa14d9a0,0x94cd793493cd3195,0xd3a3d63d79319391,0x20d320d34a79fb24,0x49349349363794a3,0x31930b30b3493493,0x1941949194963649,0x4a68686494a494a6,0x94919491904a04a6,0x953d4194190bd491,0xa794a04904904901,0x979497949794a794,0x495cd0794a79b3d4,0xda34d0ba0ba0190,0xd64d54d44d049049,0x859808080497974,0x685943d8085967e8,0x59868591a6bb59bb,0x459abd480859868,0x5980808591cd0cd8,0x808c3d073d596590,0x834d0686824d6860,0x94d84d6068686860,0x9077e80290d90a4d,0xd98d98080802982,0xad9bbd9bbd980808,0x8d98d98d98d98d91,0x2cdda8040bbd480,0xda0da0d9da0da0da,0xd98d98d9fbd98d9,0x90d90d93cd9da0da,0x19bbd9191bdd91ad,0xbbd9cbd1d939d9bb,0xa19ba5a19d3d5ad9,0xbd6ca6ba0644dd95,0x6196bd6bb6396bb2,0xb6dbd160b6bb19bb,0xb619620de3d83d6b,0x30d60b84d654d190,0x3193037963d9b4d6,0x493193591933987e,0x3bd37b3790383793,0x5a3bb3ebd13393bb,0x9d95a664d320df3d,0x95919d90bd90bd91,0xbbd9790d90bd919d,0xfbd17bdd9bb4bdd9,0x674d04d93dd9bbd9,0x6394d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 70 [0x359814269503598,0x1425035bd71a1425,0xe250371425090e37,0xd714250398d71476,0x8e4250371425036b,0x7bd714250d0e371f,0x5ae1425037142503,0x509a79714250bb37,0x797142508a797142,0x4250e9797142500a,0x79c9729142507971,0x9714260379714250,0xd950379814203794,0x9981742503798142,0x5037909814250379,0x9814269503798142,0x5039bd71a1425037,0x37142039a8a7142,0x42503e8d71427e25,0x2503714250341d71,0x714250354d7149e4,0x14250371425031ed,0xcd714250337d7aae,0x4250a99a7142503f,0x6039a7142509a871,0x9a8142039a3b7142,0x425039a8142d9503,0x981425039a99817,0x2503edd71425039a,0xa8d71486e2503714,0x14250311d7142503,0x3e7d7109e425037,0xd714250d4d371425,0xe1425037142503ab,0xe3714250307d76a,0x14250a98a7142507,0x1c38a71425088a7,0x38a81426038a7142,0x7425038a8142d950,0xa0981425038a9981,0x142503ca71425038,0x425037142503dbd7,0x3714250344d71b6d,0x2503bcd7bae14250,0x14]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3488 [0xe5a195bd5ab95a79,0xabb1bb5a395a1997,0xd795ab9bb5a19b15,0x3ca4d4a0b4a6cd14,0xb4d4a6793493794a,0x1a31413431a34a5a,0xa7e31a191a319319,0x8019019490379050,0x7933908080803da0,0x4979497983838383,0x3079838379379379,0x190290190290379,0x8080190190503808,0x83833930b30b3390,0xb00b0800b0808383,0x800b083830300b00,0x30b30b30b30b3130,0x3793793193531935,0xa32930b32930b379,0xaa3aa3799a79aa3a,0xa3aa379fa790b793,0x9a979a979aa3aa3a,0x937936379a979a97,0xaa3a93a93a932932,0x979a979aa3aa3aa3,0x9aa3aa379379379a,0x2939c793639a39a7,0x3b7ea93393a93293,0x979838a9339a93a9,0x38379379379a979a,0x838383639a39a798,0x8193531938538383,0x9353193838383019,0x83293c7e83838301,0x393aa33930298293,0x31a41a491a81aaa3,0x504343193531935,0x2902904049019019,0x43393aa3aa339340,0x349343040404040,0x9349314141304343,0xe493293294934934,0xaa3e7eaa493393d7,0x32baa49349339493,0x490490f7e4493aa,0x9349349049049049,0x93093030e90e90e,0x51e91e912b039a30,0x2be92b0119151191,0x92b52b192be92be9,0x91412914141412b1,0x41a41a1391413912,0xe95019e91905041a,0xe90e90e90e90190,0xe90e90e9049079e9,0x90e9019019050e90,0x793979e90290290e,0xa0a9793979a979a9,0xe90790790401a01,0xd8cd0da7cd09a0e9,0x905e909abcdacd9c,0x905e90e909a02902,0x50934935e901951,0x9009309303049549,0x902919039a304904,0x4902904904901902,0x4901904904904930,0x4904900930930490,0x93093030490490,0x30930930509039a3,0x490195190549009,0x495490509493549,0x4a04a3009309303,0x90190090190919,0xe90093093093093,0x30e90e90e90190e9,0xe90e9009e93e93e9,0x9037930093093030,0xe90e90e90e90790e,0xe9079019e9190190,0x19e9190190e90e90,0xe90e90dac4d09a0,0x5d9a05df4de4dd4d,0xe90e90490799afa1,0xe901951905e9de90,0xe979579495795e90,0xe90e90790795e979,0xd5a0da25d09a0790,0x900900909a045d35,0xaa30900900900900,0x3093093093bb3aa3,0x97cd0404009309,0x9309309009009009,0x930930325dc4d00,0x9075d65d55d30093,0x90090290090290d,0x90090d909d90090,0x9bbd9aad9aad9090,0x909d909d909d909d,0xda0da0da0404009d,0xa0da009d909d9da0,0xd939d909ad90d90d,0xcdbbd939d9aad9aa,0xa9a05ad95ad4dd98,0xad909d939d9aad95,0x9cdbbd9ead9aad9a,0xd935de4d09d9ead9,0x90955dd919d91949,0x3039a6385dd930dd,0x93509339339ea339,0xa37903093793ea30,0x5af4d3acdbb3393a,0x96ad96ad9aad95a3,0xbbd9790d9579579d,0x6365d45d05dd9bcd,0x6aa96a396a796a79,0x6a796a796a396aa9,0xb5a15d796accd79,0xa66a39a75d5a095a,0xb3ea3ea34a5a85d4,0xea0ea0090bb0090b,0xa009019019490090,0x9051901902903d,0xa309339309019019,0xa093093093093396,0x5496a496a496a496,0xa53549354936a56a,0x930936a34934936,0x29036a304904906a,0x2904904900930930,0x9095590955949559,0x53535036a3034955,0x36a5353935393293,0x930930930936a36a,0x1716a73732930932,0x1717171717171517,0x5195919517171717,0x597559755975756a,0xa155908e75590c75,0x5171716a73736a36,0x7559095095195919,0x495590953955918e,0x4955938e4955928e,0x930936a36a149559,0x35353514914916a0,0x9309315093509329,0x30930930c1930931,0x293093293bc09309,0x5171391713912909,0x1509171571717171,0x9309309319319309,0x7373393093290932,0x3095414141715393,0x3535350935093509,0x434395d430314145,0x9519591951304040,0x5593955975590950,0x3730315597575597,0x549049513070707,0x1294954915149515,0x4904906a01491549,0x919049019048e490,0x9141414141410194,0x1391b91b91291412,0x41414141b91391b9,0x9549519591954141,0xb955939559b95594,0x55949559b95b9559,0x41291414106a0149,0x490190190490541,0x391cc49029049049,0x14141b91391b9141,0x4906a0151515054,0xb914141414141049,0x5929529594141b91,0x4559455949559495,0x9529592955949559,0x414141414106a014,0x9029029490490490,0x4915490495490514,0x904906a014541541,0xb91b914141414104,0x900959090459291,0x900959bc0900959,0x9592a1759710959,0x95995d0910959091,0x9090095941459410,0x1415909009590905,0x404029434303014,0x14141cc41b5da5d3,0x412941410141414,0x4141414917171049,0x6a49149149049041,0x97353104904906a1,0x9373131313393535,0x1313b93535973533,0x39b9151ca294a5d3,0x3731343293151391,0x91b91517b3131339,0xd131313151b9151b,0x93193293293193b5,0x933934319319353b,0x2a32a32a33932a30,0x4904904904902a3,0x2a34904903049049,0x49049032a32a32a3,0x304a04a302a32a30,0x3293532935309309,0x7931932a31932a31,0x9353293093093093,0x1717171717973732,0x9717171717171717,0x9179197919790910,0x1717171717170910,0x3737937917971717,0x9190979091091797,0x39109158e0979197,0x91390917168e7091,0x9790979414141710,0x3794141410910910,0x9317909309379309,0x3129353293530930,0x3093019309319309,0x357a297a09309309,0x3393733930290929,0x77a77a77a77a77a7,0x931931930930973,0x33937373393bc093,0x30377a77a77a737,0x353293537a307373,0x9309309309309329,0x1901904040400930,0x9029090290090090,0x7009339373733930,0x9303009040404040,0x414130093093c5d0,0x390cc40090190190,0x1717171713917171,0x1710490490790107,0x1049049049049017,0x1291495149149149,0x9049049129492915,0x4101904901904907,0x2915129141414141,0x4141417139141391,0x190194041414141,0x171713904900c494,0x490414141414139,0x1491491049049049,0x1049049079049049,0x4102915129151414,0x5049019019049041,0x9141391490290290,0x9141414141479397,0x1414141414107907,0x1414141050490490,0x295290549049514,0x4107904904914915,0x9012914129429141,0x4141414104904904,0x9029049049049041,0x4907904904914914,0x91b91b9141410490,0x194015119119412,0x1514141414104019,0x9149149049014514,0x4079179141491294,0x900900904129140,0x9500907a090090,0x10910912a1717109,0x41414171c5d09109,0x95009050090090,0x3093030090414141,0x3931e5dd5d302909,0x3731313133937373,0xa1315c3737309339,0x13913ca2909d5d3c,0x329315091391399b,0x37b1313393731309,0xa109152a1712a171,0x951e5d3131314a34,0x9592955979519591,0x9755975593954a52,0x39559dc75590c755,0x9794a794a394a559,0x9129151397171713,0x91091091394a7152,0x59b19b19b1710910,0x94a34a394a15394a,0xa9b4a9b4a0930933,0x935353535134a394,0x2a32a32a31509350,0x2a3390c1932a3193,0x378e2a32a32a3dcd,0x1391292a2932a329,0x9171571717171717,0xa32a31931932a150,0x392a392a32932932,0x353535b914141b91,0x2a3397a32a32a315,0x392a3912a32a3ecd,0x1515394a513a13a1,0xa394a1b915b91515,0x97a497a497a497a4,0xa13a139197a497a1,0x1392913a12913a13,0x149153a13a13a13a,0x979197919797a549,0x13a1394912912914,0x957957953a109109,0x7917957957957957,0x39ab794a794a394a,0x139691691691]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 70 [0x3fc497142603fc7,0x3ca7174503fc7142,0x425071e371480d50,0x26037142523e0371,0x1480d2034971480d,0x338d71437e25037,0x37142503b8d71425,0x250397d71467e250,0x1e37142503c8d714,0x142513e037142506,0x3f8d71480d25037,0xd7168e4250371425,0x96e25037142503d7,0x3ca714250309d714,0xd1425037a0d4250,0x503ca7a0d425036a,0x36141b2503741b2,0x1450321dca741b25,0x3ca714250193ca8,0xa71420349ca71426,0x4503ca997174503c,0x5392d6142503d361,0x371425035ed7142,0x4250c4d371a6d425,0x40e377ae14250371,0x714260321d714250,0xa4b71420321d49,0xbd71425034b71425,0x42503cbd71425038,0xae971457e250371,0xd7142503e9712503,0xe1425037142503ae,0x7cd714250347d7ca,0x16b25030a7142503,0xa90a716b42500a7,0xa7142500a871425,0x142030a497142603,0x30a8142d95030a8,0x1425030a99817425,0x30a81425030a098,0x425030afb8142695,0x50e9716b25034b71,0x9716b42603716b42,0x16b42034]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3214 [0x95909ab695976959,0x2a592a12a592aab0,0xdcd2a12a592a12a1,0x916959ecd2a12a59,0x9690935969169596,0x3ab3159359693695,0x91f5d69169369369,0x6912916912916916,0x6936936931691691,0x2a30930936937691,0x12a32a32a32a32a3,0x6909369169169169,0x9ab69ab313693693,0x39ca392a39739ab6,0x9369369392a392a,0x693693f5d693ab31,0x1691691391693693,0x3793155939559395,0x7910910917909309,0x3093293293093793,0x930931935309319,0x7949794979093093,0x3093093793497949,0x7909309349794979,0x903902903794a34a,0x9009030900903902,0x3290090301900901,0x7373737373293537,0x737373730707070,0x9373737093130707,0x3093093093093130,0x2092092092092092,0x2727272727209209,0x3293272727272727,0x3737093273732937,0x3093093093130937,0x2727272727272309,0x3935339353272727,0x3093193093109373,0x2292092292092319,0x2523927239209209,0x5327272727272727,0x1931937353393393,0x9329329093093093,0x73393537339388e0,0x9309309372727273,0x7272092092310930,0x1931909309309732,0x329329309398e093,0x72727273ec709309,0x9151792727231372,0x2791491491391513,0x9249219249219249,0x7239272722924922,0x2727272727252392,0x7949795795792727,0x2392722922927249,0x7272727272392527,0x27272791b91b9179,0x9791979b97792727,0xb9229229b92b9791,0x2727272b92b92a8e,0x1b21b27272791797,0x7957957957957952,0x2192492292292492,0xa96a24926a22a279,0x2a92a96aa96aa96a,0xa26a2a92a92a92a9,0x935352aa2aa2aa2a,0x193aa15353529352,0x2523493493193aa3,0x2727272292727229,0x2727272727272727,0x9315353953953527,0x2927231934931934,0x2723952727229272,0x5927272727272727,0x929559aa51959195,0x90c7559757575295,0x2727272559b8e755,0x5b93573535353527,0xaa2193aa3193aa31,0x2aa2292c8eaa2aa2,0x2392aa2aa229aa29,0x272b9252aa2392aa,0xbaa5195919559727,0xaa50caa529592952,0x5592b750c7559aa5,0x35b9357353527272,0x193aa3193aa31535,0x2727229272292723,0x7272727392ec7239,0x5592727272725272,0x5929559aa5195919,0x559aa559aa5aa529,0x2727272559dc75aa,0x59756a5594955927,0xdc75755975597575,0x6b7272725596b559,0x154915491516a527,0x24924926a1491549,0x9249219249249249,0x27272727272726b1,0x726b26b292722927,0x7272726b726b726b,0x5495727272727272,0xa496a6b49b9756b7,0xdfcd7b96b496a496,0x5757559756a5590d,0x1b559755975590c7,0x71b721b727272725,0x515b915b91516a52,0x192a926a1b915b91,0x2a92a92a92192a92,0x9229a9292a921ba9,0x272727272292d8ea,0xb721b721b721b727,0x27272721b721b271,0x56a5727272725727,0x6aa96aa9b95b95b9,0xdd1dd7f8ee8ea91b,0x559c6e3954dd3dd2,0xa36a155939739539,0x59496a16a0930936,0x6a59a924926aa96a,0x7592a75927939792,0xa20959aa20959092,0x72759092092aa59a,0x759fcd7275972759,0x970937373591dd72,0x6d72727272315935,0x3292727229272720,0x93aa3093093732a7,0xdd7273737373730,0x3273737322dd7272,0x9272723137093737,0x7272ca2ca2aa2723,0x727272ec72727272,0xd7231709373733dd,0x2723927272727206,0x7239739093973927,0x27272727b27b2aa2,0x19272723134dd727,0xdd093919b9093909,0x390969b939b96dd5,0x939490949394909,0x93694939498dd7dd,0x1930932930936932,0x9309309339093193,0x6916916916910930,0x9039031339093693,0x9303906906900900,0x935309309339093,0x3093193093109353,0x30939dd093390c19,0x293097a297a09309,0x6916916913912909,0x5169151691691691,0x3193091093093091,0x9329329309309319,0x1691691691691390,0x93693add693397a3,0x9039016916913916,0x90b9050b9050b90b,0x391904901904903,0x9069069069069069,0x690690392906902,0x1513969069069069,0x9491491794915149,0x9497919791979497,0x9139491291291497,0xa791396916916914,0x69139794a794a394,0x1691391691691691,0x5dd0930910969169,0x30930937dd093093,0x6936936909309309,0x1693add6936939dd,0x9369369369169169,0x936936937a313690,0x2916912916916916,0x6916931691691691,0x930936dd09309109,0x3693693690938dd0,0x9169169169369369,0xa313690936936936,0x955909559195597,0x7a35596955969559,0x9519591951693693,0x57a0952959295590,0x9695596953955969,0x7a31559695596955,0x3519319351693693,0xa339309329329309,0x193193093393aa3a,0x4a494a494a493093,0xa0934934a534a549,0x4a04a34a0930934,0x733904a052902905,0x9329329309339373,0x495490490490700,0x9049049535050549,0xa300930930304904,0x5393535353504a04,0x3736a36a31535393,0xa737329373293737,0x3917171717171516,0x917171717171391,0x930930936a109519,0x6a36a14956a516a0,0x93190930910916a3,0x32932930939c0931,0x9373ec709339309,0x5b91b91b91491539,0x9509509353509309,0x130093093031b91b,0x9295594951959195,0x39559b9559495295,0xa106a01559b952a5,0x5150549049512a12,0x54917a4954915149,0x4904904906a01491,0x19491904901902b,0x1412914141414141,0x919b13919b19b129,0x4141414141419b13,0x9295594951959195,0x5590c9b559495295,0x4955949559454539,0x5414151414106a01,0x490490190190490,0x39109e4902902949,0x4141b91391b91b91,0x4906a01515150541,0x1b91414141410490,0x559f9d45141b91b9,0x501414106a015594,0x9db49db015db4141,0x1415141414141db4,0x49559495597a5594,0x5594955945594559,0x41414106a0145594,0x4141490490490490,0x1549049049549051,0x4906a0145415449,0x5941416d14141049,0x95909009590904,0x9712a59090295929,0x59412a590912a175,0x9090590900959414,0x910959091590095,0x434343030141459,0x12914129136d26d3,0x3093414143141414,0x32a373732a309309,0x930934141412a109,0x341410930930930,0x3733935359435313,0x9313135359731339,0x26d3131bdd339733,0x36a31597c1330d34,0x1313133973393134,0x1415593971391395,0x36d1313393731315,0x713915159491516a,0xa16d16ab919b1391,0x1514a1491491ba16,0x1714a14a15149149,0x597559197514a139,0x716a4a6a4a6a4a15,0x3b93b93b93b93171,0x3093093119b937b9,0x1300930930930930,0x93093093b91b9109,0x9309309309310930,0xdd09309309309300,0x717373737373730c,0xddd7373171717171,0x9310930930930931,0x3737300930930930,0x7171717171737]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 70 [0x91d037142591d037,0xd714291d03616b42,0xe42503716b4203f9,0xa7142503b7d7159,0x42e4e034b7142503,0xd03714243d034b71,0x714243d036142543,0xb42503714c5e2503,0x5037b9e142503716,0x12503e94b7119e42,0x6034b714250e94b7,0xe9714203494b7142,0x71425aa361425aa3,0x25039b7142539be9,0x33ed7142539b614,0x3714db503e971425,0x714db503614db250,0x45037c6145037ce9,0x250371425030cd71,0x714250317d78ae14,0x50a9e9714250ffd3,0x3e98142508e97142,0x2503e9898142508c,0xe9497142603e9714,0x142d9503e9814203,0x3e99981742503e98,0x142503e909814250,0x503c9714250a9c97,0xbbd71425035c7142,0x1487e25037142503,0x31cd7179e425037,0x38742503a9871425,0x72942503a9714250,0x3a98982914250a9,0x497142603a971425,0x2d9503a9814203a9,0x99981742503a9814,0x2503a9098142503a,0x50872942503c9714,0x2914250389829142,0x5037a72942501937,0x629142571d372942,0x14253ea7142571d3,0x29]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3368 [0x3093093293093293,0x3193091309309309,0x9309309309319309,0x3393737339009030,0x707070293537329,0x3737373737373707,0x9309313707070707,0x9309309310930930,0x2909309309300930,0x1717171737373730,0xb2a09b909b909717,0x7b92ab9292a292aa,0x737b931bc7373731,0x30930930931b9373,0xabb9abb9abb9ab09,0xabb9abb9ab09abb9,0x1517171ab0b9abb9,0xb01b91b91b9151b9,0xb49ab49ab49abb9a,0x129171291717171a,0x1717171713917139,0xb915171717151717,0x91291b91ab151b91,0x391b91b91391b912,0x91b9107171517171,0x17171717171ab01b,0x5594951959195597,0x5597559495295929,0x94955949559b9539,0x3014955975594955,0x5590951300930930,0x9757559757a09509,0xa355975597559755,0x9509559095173737,0x5597575597559290,0x7a31559755975597,0x5293529353517373,0x1930915350935093,0x3093093093193093,0x3393737339050309,0x707070293737329,0x3737373737373707,0x9509513707070707,0xa292a492a4950950,0x3535353572a49292,0x6a36a31535393539,0x6a73732937329373,0x3917171391717151,0x7357535171717171,0x9309319309315093,0x293bc09309309301,0x9339302909293093,0x7171717151733930,0x4915491515151505,0x1904904904906a01,0x2917171710190490,0x9171391717129171,0x5717171717171713,0x1549154915717150,0x904901904906a015,0x9171717104904901,0x7139171391291712,0x7171717171717171,0x90109559f9d095,0xa015591091091009,0x91509db09db09106,0x9017175091509150,0xdb01509109100900,0x9db0959091091091,0x9ddd09109db09590,0x7175971717597175,0x9171715905971759,0x91091091db01590,0x9db0971cdd717171,0x7db09db09db09db0,0xb7db7db7db7db7db,0x710171017db7db7d,0x9c090091db109171,0x1090090090090090,0xfddb91b91eddb909,0x91b91b91b9109b91,0x910910910090090b,0x30090091b91b910,0x9130093093009009,0x91ed0edb909b9091,0x4edb93ed2ed09b91,0x19094347ed6ed5ed,0x3093093093093093,0xb93b938edb909309,0x91b91b9109b939ed,0x309303093093b91b,0x30930b90b9009309,0x9309309319313009,0x932932930930931,0x93533932a3093393,0x4904904902a31931,0x490490490490490,0x2a34904904904903,0x32a32a32a32a32a3,0x904904904902a32a,0x4a04a302a32a304,0xb909b9092a492a49,0x4b92ab9bedaed09,0x9019040290404029,0x3b93b93390402a01,0xb93b932932935339,0x90090b90b90b90,0x3030b90b90309009,0xb9130b90b9009309,0x93093edd09b93b91,0x930930930938ed0,0x1b9109b9339b9093,0x93093093b91b91b9,0x31b91b910930930,0x3b93b93130093093,0x3b9353b9353b93b9,0xb30b30b30b30b31,0x30b37931930b3193,0xb32930b30b30b30b,0x7171717973732930,0x9171717171717171,0xb171717171513913,0xb09e9090b09b9090,0x9e917e9dedced090,0xde9b979b91b91ecb,0x9799ede979e979fd,0x109e91e91e91e91e,0x91791e91e91e91e9,0xe91e91e91e979e97,0x93793791e91e9109,0x9e90979391790930,0x794e9fedeed09e90,0xe794791979194794,0x129e412912941419,0x9b91b9139eb94139,0x79079179414b913,0x90e90141410e90e9,0x1e951e91e91e910e,0xe9079013be9151e9,0x4141410190e90190,0x1391291412914141,0x5141414147913914,0x9791947941414141,0x912914793b794791,0xb91a6eb941391412,0x9e979414b9139b91,0x790791e91e91e97,0x51415141410e90e9,0x190190e904141041,0x1e90290290e90e90,0x414151391b914139,0x1414141079014141,0xede94014141414,0x1e910e90e90e90e9,0xe90e951e91e915e9,0x4107901414541505,0xde940141413b4141,0x10e90e90e90e901e,0x4141414e91e91e9,0x14e91e90e90e90e9,0xe90e90790141414,0x98c791b91b914141,0x33938c37919798c7,0x49e793793793798c,0x38c37919793795b9,0x343793d0d798c339,0xed0930932ed09434,0x93093293293093a,0xed2a09373ced7093,0x309341414141093e,0x9309309309309309,0x3043434303141410,0x412914129156d46d,0xd094341414314141,0x93093bed0930933e,0x3fed2a09373ded70,0x930934141414109,0x3034141093093093,0x9573733932a4ed31,0x3137357313393733,0x17c3393732a5ed31,0x3bdd13b93446d313,0x93732a6ed31343b9,0x9513913971313133,0xed31316914153913,0x56d31313393732a7,0x59e9559e95591951,0xe9559e9559e95e95,0x9591951414107c01,0xe95295929559e951,0x9559e9559397c559,0x1e9559e9559e95e,0x5190e9051414107c,0x90290290e905ace9,0x4906a040397c390e,0x549019019049040,0x496a549049049549,0x6a0e90e95e905e90,0xfd0ba0ba0e90e90,0x506a02fd1fd5a0da,0x190190e905290290,0x5a45aba5a3905e90,0x290404040404039,0x405a50505054029,0x705a75a75a05a0e9,0x55a55a515a707070,0x5a15395a5395a55a,0x373293736a36a16a,0x717171516a737329,0x7139139171717171,0x3577a75735375351,0x93493193493157e9,0x329359e7373737a1,0x7139171712972937,0x1717171715171391,0x1904915e91715717,0x7029029070490190,0x539417169e741390,0x1515150541414141,0x542422a22a242420,0x5594951404045194,0x455949559495591b,0x9049041414106a01,0x294904904901901,0x11b71711bcc49029,0x495490541717149,0x4541541491549049,0x14104904906a1b01,0x6b55949511b11b14,0x559495594ad49559,0x14104904906a0149,0x9149150549049514,0x904904906a014ad4,0x1414103fd4904904,0x56a496a514141414,0xa1015a16a56a496a,0x795a63d6a5a235a6,0xd594595a76dba66d,0x2a0fd02a592a080,0x1759716959404594,0x5941414594145969,0x41415940473d72d0,0x66d890a014145941,0x6d86d0a40a40a40a,0x40a40a290a40a299,0x40a40a40a890a40a,0x9da89da89da0a40a,0x90a70a70a690ada8,0x40a690a690ada0a6,0x40a89da89da8940a,0x890a40a40a40a40a,0x5a5945a55a0a89ba,0xa5a0a5a0a5a395a5,0x970a390a2ca1fd20,0x70a50a592a0a70a3,0x3d82d0a990a50a59,0xa89ba76d0a990a58,0xab90a9986d0a89b,0xa50a390a39990a5,0x90a89ba890a50a99,0x20ab90a990a990ab,0xa5a0a5a3975a395a,0xa990a990a50a5a0,0xa89ba89ba89ba0a5,0x2d0a2a0a70a2fd20,0x96b55949596d93d9,0x4955949559194955,0x49894989ba890a89,0x99899989ba89ba89,0x4989498949890a89,0x19490a490a894989,0x49894989ba890a89,0x9a6d498949894989,0x999899989ba89ba8,0x90ab90a899989998,0xba5990a990a990ab,0x94fdba99ba10ba89,0xb6d19e0d79e79997,0x796a796bd6dc6dba,0x496a496a56a4956a,0xa796a496a496af0d,0x97949796a796a796,0x490796b796bba794,0x4904049079490490,0xba0ba01949190190,0xf6d0490490dae6d0,0x904907927d17d07d,0x96b0e90e90e9050e,0x19e9190190506b7,0x90790e90790e90e9,0xba0ba0e9190190e,0xe901414104040404,0xe91e91e91e910e90,0xe979ba79ba79ba01,0xba0ba019e979e979,0x1b91404040404040,0x41b91b91b91b91b9,0x9e94b9e941414141,0xd5fd09b909e90947,0x79e979e9797b96f,0xe90e90e9079e90e9,0x90e90e90e907903b,0x404040ba0ba0a6de,0xcbb9cbb9cb404040,0xcbb9cbb9cbb9cbb9,0x4cb4cb4cb4cb4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 70 [0x9142603714253ea6,0x4e03729142034972,0x29142d950381425b,0x5039982917425038,0x2914250309829142,0x5032c72942695037,0xd71408e250372942,0x42503a9714250358,0x4e0371425015d371,0x7138e4250371425a,0x142503714f7e2503,0xc9714250389c9829,0x1420349c97142603,0x3c98142d9503c98,0x14250399c9817425,0x36dd714250309c98,0x714255e038714250,0x425036c7142036c8,0x6e25037142036c61,0xed7129e42503714c,0x425038898142503c,0x387a74250193871,0x3849714260387425,0x88142d9503881420,0x4250389981742503,0x5038714250380981,0x374250382c74269,0x425037ad7142582e,0x329d714a7e250371,0x714250e4d3714250,0x50324d7189e42503,0x371425011e37142,0x4250357d7dae1425,0x91c371425034bd71,0x714251c34c714251,0x201c33b7142601c3,0xddd714250b0e3714,0x1c8e425037142503,0x425037142535d037,0xd7142522e0372ae1,0x60352d7142519352,0xd7142592e037142,0x42503dad7142503f,0x1]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3765 [0xd4b9a6d3fd4b9419,0xfdbfdafd9fd8fd7f,0x14141c4d01d04b9c,0x4e6db6d890a01414,0x894894895fd40989,0x40a40a40a897fd48,0xa40a40a40a40a40a,0xa457d47d37d0a40,0xa40a70a40a40a2a,0xa890a40a40a40a4,0x940a290a40a290a4,0xada0ada0ada89da8,0xa89ba890ada0ada0,0xda896fdda89da89d,0xab90a8fdda89da89,0xab90ab90ab90ab90,0xa40a40a40a40ab90,0x9889298988988940,0xa40a889889889298,0x1989889198948940,0x89889889ba890a89,0x90ab90ab90a39898,0x90a80a80a80a80a3,0xa80a290a50ab90a2,0xd11d0ab90ab90a80,0x713b1f6d6bba89d4,0x397cb6b399fdcb61,0x1e4d21dcb6b7cb6b,0x7d89ba89bac6d0a,0x437dafdcb61713b1,0x6b7cb3967dcbb9cb,0xcb4cb49cb4cbb9cb,0xbba896b15cb49cb4,0xb3916b4896bb9ba6,0xf4d31d4916b39416,0x713b117dd6d6b16b,0xb6b39cb6bbfdcb61,0x189ba89ba891cb7c,0xd691b91b9171b914,0x616913b27d105d41,0x15d51d7947dcfdcb,0xb91b16b56b5179cb,0x94a791dfd6b5a791,0x1b957d16bb979b97,0x6b56b5167d6bb96b,0xfa79fa790c496b49,0xfa07915a791fa1b1,0x49046b040406bfa0,0x9149151491510490,0xa64a014914914914,0x4a494a64a194a194,0x2964962964964a49,0xa676396764a64646,0x4040504040404a04,0x1904905040405040,0x9029490490490190,0x7a77a77a397a4902,0x7a57a77a77a77a39,0x1717a01491717a07,0x4951959195171717,0x7559495295929559,0x9454559755939559,0x9454559495594955,0x794a794a794a0155,0x519051905141410,0x7954979579579505,0x4902902904979549,0x6a0497939793979,0x4019040401904049,0x5a0404040406a40,0x95a4957a5a0daefd,0xa55a5295a5295a54,0x4901904904904905,0x90505a0490490190,0x4040395a75a75a3,0x5a02904040290404,0x150515a040404040,0x47a0154154151515,0x417a197a497a197a,0x42914129189e4141,0x7151713917139129,0x580857171717171,0x1414151581581515,0x197987919794790,0x9181812918129181,0x4141715171391713,0x5054904951414141,0x96b0149149154951,0x1900c4904904907,0x141416b194919049,0xb16b16b291412914,0x414141716b413916,0x5a79599e7950c541,0x61d791015a795a79,0x4594595a87dba77d,0x459408efd085980,0x1459691759714594,0x5d071d5941414594,0xd890a01414141592,0x97d0a40a40a40a77,0xa290a40a40a29a7d,0x9da8988988948940,0xa40a690a70a70a48,0xa890a40a40a40a40,0xda89da8940a40a40,0x890ada0ada0ada0a,0xa5975a55a10a89ba,0x615a15a15a395a55,0x15139171396ca60c,0xa35d81d1b9151597,0x7d0a89ba89ba87d0,0xa59b90a50ab90a49,0x67b60c610a390a50,0x89ba890a13917139,0x5ab90a40a40ab90a,0x50a59b90a50a5a0a,0xba89160c610ab90a,0xa7d45d91d189ba89,0x9489790c79891989,0x9489794892989298,0x9198958948978978,0x949897989b989198,0x9890989498979498,0x9890989798949894,0xa89ba89498949890,0x937938909890989b,0x9498949894989498,0x9794989cc4989498,0x9890989b979b979b,0x9498949894894890,0x4894989794989498,0x9897989489489489,0x489ba89ba8949894,0x29b91b91b9189489,0x9498949894989b91,0xb91b91b914989498,0x1414141414141b91,0x9498949891414189,0x89ba414141414918,0x1b918949894989ba,0x91291b91b91291b9,0x9894989198919894,0x41391b91b9139894,0x4129129151414141,0x8941489489489489,0xba89ba4989498949,0x9b9ba48949894989,0x489489489b9bab98,0x1489489489489489,0x949a9eb7d4b94494,0x98a989bb949b949b,0xb9b17179700effda,0x2a927919b1519b11,0x92192a92192a92a9,0x727272292a92292a,0x721b271b271b721b,0xb392dc7272727272,0x517b917171892521,0x3b8913b7b9151717,0x3b193b093b093b09,0x910910913b193b09,0x909291091291b9e0,0x1713917139171712,0x1515171717171717,0x89198909151b91b9,0x2989b7d889098919,0x1717139188929889,0x189b917171518139,0x82828282891b91b9,0x3a23a23a23a28282,0x9ab712ab13b09892,0x1c1b1c7949795ab8,0xeba1cba1c0ba79ba,0xa9ba79ba79ba1910,0x79baa3d792ab7939,0x9ba1be7dd7dbac7d,0xba5ba19ba1949ba4,0xba49ba49ba19ba49,0x804979ffd49ba49,0x9049049049504905,0x49079490490b3d4,0x791b791b790e90e9,0xba04049079e90e90,0xd18d08ddaf7d0ba0,0x6c4040504038d28,0x1904901b791b0494,0x900e490490490190,0x9049049049040497,0xa0ba079040490794,0x8080090416c4040b,0x7d4040c9e4080090,0x169181691717181b,0x404c3da2d0418169,0x890a014141414141,0xa40a40a894f7dc7d,0x58d48d0a40a40a40,0xad9e40a290a468d,0xa40a40a40a29429,0x9889098940a40a89,0x70a70a0989098988,0xa690a690a80a690a,0xa89da89da8940a80,0xa40a40a40a40a40,0xa89da89da89ba89,0x690a23230ab90ab9,0xd0a1b70a70a1b70a,0x3108d1bba89d3db2,0x1391713971ca1232,0xde9e17171b913a17,0xd7d0a1b9149e3dc2,0x448d118d89ba89ba,0x39141b978d11bb91,0x11b54b11b394b11b,0xa1bba891b4951bb9,0x1232311b4891bb9b,0x3dd2d11b7139717b,0x91711b128de7d1bf,0xba89ba8915691716,0x169123231b914189,0xd04de2d14b171397,0xbb91b9179b958d38,0x2d7911bb91bdcb91,0x11b51bb91b9114df,0x120e1b5a791b916d,0x1bb968d11b794a79,0x911b491b51bb978d,0xfa7911bb91b9179b,0x411bfa1fa179fa79,0x401b07915a79141,0x40407940407901b4,0x790190290190290,0x407919029029019,0x4104040404040404,0x9592951959195141,0x9755919529592951,0x4559455975593955,0x59fa559fa5594559,0x5a0fa0fa05a01fa5,0xa55a15a040404040,0xa95a15a795a55a75,0x295a195a295aa95a,0x92192a92a921195a,0x2727272722921922,0x2727272727272727,0x9179152727272727,0xa92a92a92a972517,0x272f9e72723b7a92,0x2727215a15a72727,0x45a7915179152727,0xaa95aa945a15a45a,0x5aa95a0aea95a395,0x414141414a9139a9,0x2a9215aa95aa95a1,0x41510242424242a9,0x92292a9242014151,0x1924242421922921,0x2294292192292194,0x2727239272392727,0x705072727272727,0x290190190290504,0x7239219029402904,0x424242424239272,0x4242828280801404,0x3a24242424288d42,0x5040523a23a23a2,0xe3a8139080840104,0x3a13a1393a13a11a,0x13a12ae3a13a17a,0x51023a23a23a23a2,0x92a92a9201415141,0x9229219229a9292a,0x9219242424242a91,0x2392423922921922,0x5242424242a92a9,0xa90a9403ae4043b4,0xb393ba93ba93b390,0x43b43b43b43ba93,0x423b43b43b03b23b,0x9029050404050242,0x290401902901901,0x92392a9242392194,0x2a9201042424242a,0x40424242424242a9,0x29a9290141414040,0x4141a91019290a90,0x92a90290a9014141,0x4298d42424242421,0x424192919419242,0x64a194a624a40404,0x46464a44a44a6464,0x46424a64a44a44a6,0x9040290646464646,0x63a6404190401941,0xa63a63a63a63a63a,0x3a03a03a03a688d3,0x3a061903a03a190,0x3a06293a63a603a,0x46464623a63a603a,0x4619619464619619,0x6029064646294646,0xa03a63a63a63a63a,0x90a9098da9063a03,0x40464646461926a,0x9640290290401904,0x464646396a96a963,0x6460194040404046,0x95591904a04a6064,0x39559a954a529592,0x4559455945594559,0x5945594559455919,0x4a60646460194195,0x1904656465604a0,0x647a297a46464646,0x396a963960629429,0xaa97aa97a197aa96,0x656465619a97aa97,0x9402904019419064,0x9396a96a96396402,0x960a90a90a90a961,0x1926064646a8d4a,0x1414ae451414124a,0x41194194195ae415,0x2914129141414141,0x41a91a9139141391,0x5141511941414141,0x2912914119414141,0xa91391a914139141,0x4141414119414141,0xa919a91941914141,0x41414a19a919a919,0x421924a294a294a1,0x1414124242424242,0x141417a414129414,0x3a13a13a13a13a14,0x13a13a1a8d3a13a1,0xa4a03a03a103a13a,0x293a23a23a23a203,0x4039079023a23a2,0x290290403907904,0x404040404040394,0x5590390404039404,0x5929559795195919,0x9755939519594529,0xaea95597ae46ae55,0x9b55939559795598,0xe639794a794a394a,0x634a40e394a6fb30,0xa43434343394a353,0xa394a44a44a44a44,0x343394a34a394a34,0x3634a394a44a44a4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 70 [0x314d71c6d425037,0x497142608c371425,0x174508c3714208c3,0x3fbd71425039ed7,0x37142543e0371425,0x1d20349714c1d260,0x8d714b7e2503714c,0x436d250371425034,0x10e37142503a7d71,0x714250310d714250,0xd425037142503e03,0x3714f5d250371d1,0x142a25037e9e1425,0x349897142603897,0x9997174503897142,0x14250c0e37145038,0x31e37142503bdd7,0x37196d4250371425,0xe1425037142525d0,0x62d7142502e0373a,0x420362d497142603,0x35ad71425b2e0371,0x7142503cad714250,0x14250371425091e3,0xad714250367d7eae,0x251940d37142503f,0xd37142540d34c714,0x2040d34971426040,0x51d614250351d714,0xc6142503ec714250,0x71ac42603714250e,0x5a5d0371ac420349,0x5038142a5d036142,0xc425032c81ac4269,0x2503619c4250371a,0xd6142503b0d79c4,0x14250cfd3742503b,0x85d037142503eed7,0x3714285d0361425,0xd8e425037c9e1425,0x349cc7142603cc71,0xd714250f0e371420,0x25021e371425038d,0x14]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3405 [0x90a9039043534353,0x390190a90190a90a,0x909ae70707050e70,0x7070390297290702,0x5343435370707070,0x29343a9319319373,0xa23a6393a3943293,0x6a963a6163a23a23,0xa3923a23a260e3a2,0x64669623a23a2393,0x62a62a6960a6430e,0xa62a62a62a62a62a,0x90a60e2a62a650e2,0x2a6690a690a690a6,0x2a22a22a262a62a6,0x29622a22a2b8d2a2,0x62a62a62a62962a6,0x6462a6262a62a62a,0xa6fb6fb60a6fb6fb,0xa690a2a62a62a62,0x2a62a6690a690a69,0x40e3922a22a262a6,0x92a39ca392a390a6,0x69219619669392a3,0x2692692692692b8d,0x2955919269269239,0x9559a95592a52959,0x945592a559695593,0x97559fa55919fa55,0x68619559fa559855,0x8629629686819168,0x6868656a96a96396,0x79194979fa793868,0x9e97983837938383,0x3897983831979e97,0x9895897989589379,0x2989198938898897,0x3838383293a93a93,0x9a989a989a989838,0x9a9898383a93a938,0x3838383831389a98,0x2a32a32a83893838,0x32a32a32a38932a3,0x2a3892a32a32a32a,0x22a22a22a22a32a3,0x329328272870e22a,0x3838383283832938,0x32a32a8389383838,0x22a232a38932a32a,0x92a92a922a22a22a,0x383538353192a92a,0x2938329383891989,0x3393a93393898383,0x722a21922a32a3a9,0x3195383835327272,0x393aae8329329838,0x82a93193932a32a3,0x8919893198198272,0x91922a32a3898383,0x989795795798919e,0x2292e928919e989e,0x92a92a970e2292e9,0xa92a92392a92392a,0x91a192a1a2a92a92,0x9e989e98951a81aa,0x29892989e9891958,0xa91aa91a391ae989,0x1a891981a81a391a,0x28919fa89fa891a2,0x2727272727272727,0x79fa79fa79379379,0xfa3293293fa37939,0x1a38339319319353,0xa79fa79fa79831a3,0x79093093793fa79f,0x5195919559037930,0x5909529592955939,0x91a5593951959195,0x9559b9559fabae55,0x793791c559795597,0xe90e31c79fb80e3,0x391c31c3531c379a,0x3fa3fa3193393193,0x3293193193290fa0,0xa0fa009309309309,0x737373730fa0fa0f,0x5309353cd8ad3230,0xe1aa931a31a30093,0x91a293cae1a093b0,0x373531a71aa91a02,0x3931933931c30935,0x30932930931a3193,0x93391cc0e731a329,0x3737319373931971,0x1a71a71a71a71a7,0x91aa91a01c01a21a,0x272721a391a391aa,0x3927272292722927,0x2727272192392192,0x5794a4cd9ad79727,0xa794afa79579fa79,0x939794a10e4fd794,0xa794a19793979197,0x92a9279a979a9794,0xe2292daea9229a92,0x192392192392a9d0,0x2a92a92a9f0ee0e2,0x93093721aa91a71a,0x2a32a30931a80e30,0x32a32a32a32a32a3,0xd0e1a71a71aaa32a,0x77db6d66d24da1d3,0xa2aa3aa3aa31ac7d,0xaa2292aa2aa2c8da,0x3093093aa2292aa2,0xaafb3fb3fb3fb3fb,0x2aa3c0eaa3aa3b0e,0xa93a93a932a92727,0xb3fbba3fb3fb32aa,0xa23aa3aa3ba3fb3f,0xaa3ca3ca33990e3a,0xa193193aa3aa3aa3,0xdb1d3e0e2aa319a,0xaad7d87dc6d76d32,0xa2c8daa2aa193193,0x1a2392aa2aa2aa2a,0x3aa21a3919391ac9,0xa3aa37b37b339a0e,0x70d370d3f0e2aa3a,0xaa2aa23e7dd6d5a3,0x9309339093093192,0x95a79b979b9795a0,0xa39b95a295a295ab,0x90979095a0979095,0x9b979b979b979b97,0x9398979093093391,0x9095295929559198,0x5909559095593955,0x9fa55919fa559fa5,0x59fa559095593955,0x9890989391939195,0x9589098958939890,0x9390989098919098,0x9890989098939198,0xa89fa89fa8909890,0x98909893919fa89f,0x9893989fa89fa890,0x989589098909893,0x9893919890989589,0x9890989098901e0,0x29092989097a297a,0x1ac91ac91a893989,0x9891a89589191ac9,0x9890989098939890,0x9892989298909891,0x91ac91a89c989390,0xc989c98911ec9893,0x89191ac91a893989,0xa89589fa89fa8939,0x94893919fa89589f,0x9298948948948948,0x8948948939298948,0x9589194894894894,0x893989b989589b98,0x2989b98919b989b9,0x89b98939b9892989,0x969896989391941a,0x9698939896989698,0x9098909896989698,0x9098909890989098,0x911e01e1a0989098,0x31a38931a89691a6,0x6936938969369369,0x936936932936931a,0x989098969896936,0x6936909309890989,0x6989693693693693,0x6938938969896989,0x931a389369093693,0x4890930930930930,0x9098919890989489,0x8929890989389198,0x3b93093393098929,0x98919353b9319339,0x389b989b989b989b,0x1958937938909309,0x2959295590951959,0x9395597559eae095,0x5945591955975195,0x4559095590955945,0x3894894893434389,0x4a0504a05a389434,0x190395a75a75a390,0x404070190290290,0x404a5a4a0405a04,0xa05a35a040405a04,0x5a75a4a05a4a0504,0x5a4a44a44a0395a7,0xa01a5a040405a04a,0x41a0405040501a21,0x1a21a21a2b192b1a,0x2423922924229242,0x4042b4051a41a239,0x290290fa0fa40fae,0x2b72b7fa2b390fa0,0x22b042b4fa2b39fa,0x242422b42b42b02b,0x91a01a050404052b,0xa0ad390ad41a01a2,0xa21a21a01a21a041,0x401a21a040421a21,0x4042bfa2bfa4040,0xb042b42b42b192b4,0x422b1942b42b4a92,0x1941924242424242,0x402b22b040424194,0x422b42b42b192b40,0x2b22b04040404242,0x1a40290290401a40,0x1a41a040401a41a4,0x4029021a2424242,0x4040424240404029,0xa41a41a01a21a040,0x5295929559191a41,0x5975593955975594,0x55919fa559455945,0x95597559fa559fa,0x9fa5590955909559,0x900905a019fa55,0x954a51904a05a35a,0xe21e7fa19fa50950,0x290290090091931,0x930930936a339009,0xae96ae96ae96a530,0xe96a19c1de919e96,0x3e936a3e93e93e93,0x96ae96ae96ae936a,0x6a09309319e96ae,0x96a09c1d19036a3,0xe951e41ec90919e9,0x901ac91ac9abc9,0x9309321e0931a009,0x93093093041e0930,0x9309309309300930,0xe771e61e1a7a07a0,0x91e0930931a01a81,0x9331e0930090090,0x93093051e093093,0xa91ac91a30093093,0x353191ab1e71aa1e,0x9309309309353c9,0xc93c933901903093,0x293c93c93293393,0x3737373707070707,0x3707070707373737,0x70919e9096a09192,0xb6aab6a76a729729,0xab6aab272092c92a,0xbeab193919ab39c9,0x39192392ab6aab70,0xb6aab6a8b6a8b219,0xa19e919ab7ab272a,0x90e9050e90506a06,0x19a919e90e90e90e,0xa92292a92a961e20,0x2a92a92a92a92292,0x92a92a92392a9239,0x1a71a2a92a92a92a,0xae9aad191ac91aa9,0xc919e6e19e96ae96,0xc91aa9c9e9a1e71e,0x56ae96ae96a56a1a,0x92e92292292e9219,0x7272727239272723,0x9404040406a06a19,0x7242424242424201,0x9472727272727272,0x81e741946a419741,0xe90e90e90e90b1e,0xe90e90e9031a3e93,0x90e90e90e901909c,0x793e93393e902902,0x9e979e9319319353,0x93793e979e979e97,0x9195037930790930,0x5295929559095195,0x1955939559755909,0xe955945590951959,0x495590955909559,0x5036a3009309303,0x900900900905009,0x1900901900903090,0x903090090090090,0x1932933937373390,0x7070707070293193,0x7073737373737373,0x9709690923707070,0x96909491a0969490,0x501a21a06929692,0x491a491a04905049,0x6926921a491a491a,0x2392292692292692,0x9269269269239269,0x4906921926921926,0x50490501a21a0490,0x1a41a41a491a0490,0x2c921a491a491a49,0x92292c92292c92c9,0x192c92c92392c923,0xac92c92c92192c92,0x900900900900901,0x90c91ac91a091e,0x920921a01a21a009,0x97a091a21a20920,0x91a0090090090090,0x902c921a0c91ac,0x90191a01a21a009,0x1904040093093090,0x933934029029040,0x935309309339373,0x434301940404040,0x29592955919036a3,0x5594559456a55945,0x9455945591945594,0x3019419419559455,0x4050405036a30434,0x3733901903404019,0x4343293293433937,0x4343019419404040,0x2304040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 70 [0x50c2d361463d5036,0xe0374ae142503714,0x42519301d71425f1,0x1d49714260301d71,0x1425c2e037142030,0x1937a714250304d7,0xad71425037a71425,0xd42501938142503b,0x2d8190d425037190,0x50372d7142501937,0x38f1d14251937142,0x4260193714256019,0x349714250193dc81,0x2560d01937142019,0x193842501933b74,0x1742501938142d95,0x9309814250193998,0x42b2501937142501,0x935a81a142501938,0x42501935a7142501,0x34cd71425037fd7,0x97f1d14260371425,0x5c4e037f1d142034,0x8d71418e25037142,0x25020d7a71425036,0x20d61425020d3714,0x714250ab7a714250,0x14250ab6142503ab,0x594e037142501937,0x37148e425037142,0x1426037a714e7e25,0xd037a714203497a7,0x7425033b7a742560,0x35a7a742b25037a,0xd61425030d37425,0x14250331d7142503,0x50f4d371425031d6,0x50371420f4d36142,0x14250a1e371e8e42,0x34c4971426034c7,0x9d714265e5037142,0x42503d9d7142503a,0x3f3d71d6d4250371,0xfae142503714250]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3211 [0xd1ec1e741946a419,0xee1e419391941939,0x45040406a06a19f1,0x194193b4050401be,0x242424242423b194,0x2392423922924229,0x194242424242427,0x403b23b04050405,0x93b4029029040194,0x3b43b393b73b43b3,0x242423b1943b43b4,0x9ea1941924242424,0xb23b019419419ea1,0x193b43b43b040403,0x24242424242423b,0x9009009404040404,0x1e70920900902902,0x41a4e1e1a09272c,0x21a41a040401a21a,0x292422921a242424,0x4040402424040242,0x41a4f1ed1e1a4040,0x1a41a41a01a21a0,0xa06a009009009009,0xea01903bea0ea0e,0x290290ea06a0ea19,0xa796a096a396aea0,0x90979096a0979096,0x301979579ea79197,0x5919503793009309,0xa5295929559ea519,0x5591a5593979559e,0xa559195594519594,0x2e05a0790ea559e,0xea0ea0ea00a5a0b9,0x40790ea0ea019d8d,0x9079040407901940,0x5242424242424201,0x4019419ac4043b40,0x9793b39040290290,0x1943b43b43b43b3,0x420194194040793b,0x405024242424242,0xa0ea019019040504,0x242392b92b92390e,0x9229229219242424,0xa0ea0400a040401,0x242424242b92b92,0x9242e92e920e90ea,0x2be2a92192194924,0xad019c92192a92a9,0x4904903b23b5cdb,0x3be1ae901a7a1a5,0xa921a21a2b192b1a,0xa2924be1a4212e1a,0xa41a191aa91a2291,0x1a01a191a1941a01,0x8bc98b019c95be8b,0xba98b0a90a908ba9,0x9019040504040508,0x9040290290408b01,0x48b3948b5b8b48b3,0x408b28b08b48b48b,0x42428ba98b48b040,0x42c92c92c9222e42,0x22c8b019408b28b0,0x2424219424242424,0x4040a96be0404194,0x2192194240290290,0x2c92e932e2e92424,0x2e00980d028282a9,0x2c22c34dd1d0090,0xe8d7be0404f7de6d,0x92caa2caa2c692c4,0xa40401a41a2c42c6,0x2e21a41a41a41a41,0x9df8d28282a952e4,0xc9080c908028280,0x20c92c92fc0a9019,0xa90a90290a90290,0xb90a92a92fca92a9,0xda0da0090b90090,0x1ada0da0da01a21a,0x1aa91aa91aa91ab9,0xec9a912e1aa91aa9,0xa41a41a41aa91a22,0x8080801ac91aa91,0x29029190a907908,0x19079a90290a9019,0x79a90a90190a90a9,0x8208087908080a90,0x90a90a9808080282,0x808082820a90a901,0x2a92a92624a08080,0x92a9298da92a9229,0x8282a92a9282a92a,0x4a44de1d30a30a2,0x9f9239208df6d04a,0x1d30a30a2f939f93,0x8d07d79202f954df,0xbf9a9f9c9f923921,0x28bf8d219219a928,0x390798b2a92c92a9,0x8b198b398be8b390,0xa30a8b72e62e28b2,0x8d17d28b64d02d30,0xa98bf92f92f92392,0xd74d12d30a30a28b,0xf9c9f939f9238d27,0xf92f908080c909d2,0x19a91920a9080802,0x8282828a92192a92,0x2828219282819282,0xe908b0828282828,0x8b82e08b198b088b,0x92e8b08b198b1a08,0x808b88b040808b0,0x80801a81a81a808,0x1a0808081a81a81a,0xa41a40401a0401a2,0x19c92c9282821a41,0xa955985295929559,0x5598559855939559,0x45594559194559a9,0x3430194195594559,0x9029040190379304,0xa979a979a979402,0x195040404040404,0x1904040404079404,0x1a21a00a40a40a0,0x2421a41a04040404,0x241a242424242424,0x1a04229242292420,0x1a41a404040401a2,0xa404040504050194,0x6a964a194194a624,0x96464646a96396a9,0x44a64646294a44a2,0x5624a1924a64a44a,0x46194194a6465646,0x64a6464629646296,0x921924a6a96396a9,0xa92a92a92a92a92a,0x4a44a194a44a44a2,0x7a397a44a294a294,0xa97a19397aa97aa9,0x4a19a97aa97aa97a,0x4646194a67a4a7a2,0x4a7a47a47a4a64a6,0xa94aa94aa944aac4,0xa97aa94aa94aa94a,0xa47aa97aa97aa97a,0xa4a7a24a47a47a47,0xa97a47a47a040407,0x24242424242427a,0x4079404040407904,0x9040404040404040,0x407940290290407,0x401901905040404,0x794790a40a40a079,0xf9b2ea2e4a9f9a94,0xd8da942b4794f9a9,0xa979a92ba979a92b,0xa979a979a979a979,0x42b42b42b42ba92b,0x4040790404079079,0x4242424242420a90,0x559e951959195592,0x3979559e95295929,0x9591955945594559,0x559e9559e9559451,0x9559e9559e9559e9,0xe9559e9559e9559e,0xe90e907906ce9559,0xb5e9515a040405a0,0xaa99be946c9bd459,0xc2e4a92cd8deaa9e,0x9ea050ea0503ad2e,0xea0ea0792c019ea1,0xea0290290ea0ea19,0xaf90ea7939793979,0x9193a193a193a193,0x2a92a92a92a9fc2f,0x807908050805028,0x9079080801908019,0x79a979390a90a90a,0x8080808793979a9,0x8282029019019029,0xf90507902a92a92,0xbeea2f92f92f90ea,0x9229ea292ea22929,0xeaf9eaf92392ea23,0x9050f92f90f919f9,0xf9eaf9eaf90ea05f,0xf9eaf9eaf9eaf9ea,0x8282292ea2292ea2,0xf98f98f939f92392,0xf9eaf9eaf919f919,0xc2e4040a2e43a03a,0xf94040404040fc40,0x903af93af93af93a,0x94f94f904040f92f,0x24242424242f948f,0xa22923a23a23a23a,0x2e43a03a22923a23,0x2a90a940d2e4040b,0x24242a92a92a92a9,0x92f9042424202424,0x9a9f94f94f94040f,0xa9404040f94f9a9f,0x404020290290a90,0x7904079019019079,0x2922919242420404,0xa90a94040402192,0x1940404020a9029,0x404042420404019,0x4242a92a920a9041,0x242a920a94040402,0x2192192014141024,0x2194192424242424,0x2420840404021924,0x4019019404040424,0x4201042424204040,0x1922d8193a23a242,0xe979ab7980808080,0x79e9798ae9798a79,0x19e979e979e979e9,0x298a2979e98a19e9,0x8a798a79e979e979,0x9579e979e979e979,0x1907960686860197,0xe8a9819e988a822d,0x1a81aa91aa9f2ee2,0x5598529592955919,0x9559e955939559e9,0x55919e9559e9559e,0x9559e9559e9559e9,0xe9559e9559e9559e,0xa6068686019e9559,0x819e9588a5851908,0xaa91aa913e03e8a9,0x8019805080501a81,0xa963901906808080,0x8686868686396a96,0x96a9019a90290290,0x686868686a96a96a,0x88a826a90a90a908,0x19a9abe19d8a98e9,0x56198191a81aa91a,0x198198190865686,0x9686296bbe868686,0x81a81a81a6062982,0x190619861a6561a,0x39680298029019d8,0x1a61a191a81a81a6,0xe81a61a81a6061a6,0x1a61a03e81a61ae2,0xc1a19d81a61acbe8,0x808686808068686f,0x60686868603a8080,0x686298296dbe861a,0x80f2e8080686868,0x686a91a6868013e8,0x6a98080808686068,0x801908063986861a,0x9290802908039190,0x8080808039080803,0x5039e90e90e90e90,0x9592955985195919,0x5985593952959852,0x5945594559455985,0x4040390390559395,0x803950808050390,0x808080398019019,0x908080804080e908,0x9080803903980803,0x390805080503903,0xe8ca390190801908,0x47a39ca297a8ca23,0x47a47a47a47a47a,0x190190405040405,0x8039802980290808,0x390390390404040,0x4040390404029d4,0xa903904050405039,0x404039190a90190,0x392904029040404,0x394040404]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 70 [0x65d0371425034ad7,0xd71425020e371426,0x25051e371425038e,0x503714250383d714,0x14e5d25037178e42,0x42503714250359d7,0xd71406e25037f9e1,0x332d3b714260332,0x3d7142c5d5037142,0x4250342d7142503b,0xa56037142603dc71,0x5036143a25037143,0xda6145603da7143a,0x7142575d03714503,0x50322d702d142503,0x37142503e3d7142,0x1426033b714260d6,0x2560309717256037,0xd603714260341d71,0x7142603b3d7142c5,0x60e4d3714260311d,0x2d714285e6037142,0x42603aad71426034,0x260371426d2e0371,0x83d7143a6036143a,0x6142603da7142603,0x42675d03714603da,0x322d702d14260371,0x7142603e3d714260,0x17426037142d9603,0x1426039971726036,0x2603096142603097,0x4260371426960371,0xfb71426032c712d1,0x7142b26037142603,0x426035a71a142603,0xdfd371426035b71,0x36142503ded71425,0x7d9e142503714260,0xe425037142503f6d,0x9dc7172503dc71a8,0x125030]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3974 [0x90190a9050404050,0xa90290290a90a901,0x39039404040a9039,0x9040404040390390,0x4067a0404040403,0x8087a80806080808,0x29d808023e808029,0x3a63a46040404080,0x67a3a63a606293a6,0xe9069b6e9646464,0x90290390e9019019,0x6396296296563902,0x404040404646464,0x9195079606464606,0x9529592955985195,0x5593952959295593,0x5594559455985598,0x46460605599b5594,0x5080508a6040406,0x190190390808a08,0x8088a298a298a39,0x8080804080e90808,0x6868608aa98a88a,0x8080508a60a90a9,0xa868080190190805,0x60604040408686c,0xa03a063a63a63a64,0x6860465646562603,0xb87b019686196868,0x963a67b3a67b3987,0xa23a23a23aca27b3,0x8606865686563a23,0xa680868619686196,0xa2963962963a3963,0x63a63a639d3a6293,0x39629639603a03a0,0x23a23a23a63a6296,0x568686523a23a23a,0x3a86868619619686,0x63a23a63a63a63a6,0x3a03a063a63a6060,0x4151415141410260,0x42192a92192a9201,0x2392292392424242,0x392292392a924229,0x5104242424242292,0x2a92014141415141,0xa9292392192a9219,0x42424229239a9392,0x2923922923924242,0x42424242a92a9242,0x8080804040404042,0x2983908039839080,0x408039d80808080,0x9394242392010404,0x393a23a23a242422,0x23a23a23903a2392,0x980404042293a23a,0x8210480808080802,0x1818180808080282,0x8061908019080808,0x86860829080290bc,0x96396a96a9639606,0x4040404029656862,0x2955985195919516,0x9398a5597a852959,0x5945592955985295,0x68a5594559455945,0x865614141646468a,0xa861968686865686,0x6296396a96863967,0xa98aa98a29619619,0x8a88a88aa98aa98a,0x8686868688a68686,0xa60a90a90686868a,0x808080808080808,0x293a63a63a680298,0x60603a03a03a03a6,0xa63a606293a63a60,0xca8ca868686867a3,0x8ca8ca8080808068,0x3a6ca393a7b6806,0x3aca3aca3a03a03a,0xa6ca3aca3aca3aca,0x656e9676e966961c,0x86696ca16e9656e9,0x6c96196c96c96c96,0xca7ac9cac9ca2619,0xca692692ca69cac9,0x2692692692692692,0x2692692ca392ca69,0x980be980b8269269,0x966943e90d33ecae,0x6967b697b697bca6,0x7b87b8686868627b,0x87b87b8686868168,0x692692692827b826,0x927b697b697b697b,0xba0d8432e847b483,0x9641646564656487,0x3928282826196861,0x239692692ebe6982,0x9269269269269269,0xbe45141410404026,0x4b0410ce415141f,0x924b21921ce4ba92,0xb24b24b24b2194b1,0xd4b24b24b24b24,0xb24b24b2924b2292,0x4b24b23924b23924,0x24b22924b22924b2,0x19040504040504b,0x6e4b4239040a9019,0x4b24b2394b24b2b,0xb2828204b0410404,0x4b24b24b24b24b24,0x5040405024b24b2,0x90a90a90190190a9,0x2a923927aa90290a,0x22924242292392a9,0x4242424201414104,0x1404040402424242,0x8282828280808040,0x482298282828200d,0x24b24b24b2424242,0x2949d4b24b24b24b,0x4040404024b24b2,0x807a80808080804,0x24b24b24b24b2808,0x802959d4b24b24b,0xe4b8282820808108,0x4b24b2294b24b243,0xcaa5d624b24b24b2,0x9cac961676696d5d,0xca392c926c96c96c,0x727272c97b239c92,0xa7ca7ca7ca7ca7ca,0x296293962727272c,0x6767629767676396,0x61e5d6c96c9b5d62,0x2c926c96c96c96c9,0x72727272c92c9239,0x9592727272727272,0x59868685986c9596,0xcec9867592ce7868,0x94ce48185995d863,0x5986868595ce4145,0x4606141459659868,0x3e53e60404064646,0x4146464646464616,0x8608068686868686,0x6696696696068686,0x9029669669629669,0x6966966906906906,0x8686859868598691,0x5969669596966959,0x6959296695969629,0x6696596916959691,0x6061598686598669,0x6960690690686868,0x6866ce8681691696,0x768ce78686867ce8,0x4186c5d869ce6986,0x1686868686864141,0x6868686068641414,0x8181818183e73e60,0xe786868686168686,0x88d86bce698676ac,0x686868641414186,0x404064646460404,0xcce8686861c96c96,0x8080806dce868686,0x6868686080868680,0x296c96c96c96c960,0xeecec90296c96c96,0x6c900de4c90c90fc,0x86868686862c96c9,0x96c96c96c96c9686,0xc9e8d2296c96c962,0x80686868686c9242,0x6868686086868080,0x6862c96c960893e0,0xec98686868686868,0x8dc962dec96c961d,0x40406424242c96a,0x6464646040406c9,0x464646c962c96c96,0x9060c90c90c90406,0xc9629dc96a0dc96c,0xc96c96c946404040,0x66962c96c9606c96,0x6696693de6696767,0xc96c960966961609,0xc926c96c96c96c96,0x92cac92b0dc92c92,0x69d6926926926926,0x2692692a3e692692,0x6924c69229269269,0x92692692692692ca,0x42ec909409694de0,0x3e4c9cab0da0dc94,0x64269ca69dc9c3eb,0xc96c96c964646464,0x639dc9690dc96c96,0x24242616424242c9,0xc92c924242c92c94,0x695de60960966962,0xbc96c96c96096096,0x9229c96c964cc967,0x966966926926926,0xc960966961609676,0xc92b0dc92c926c96,0x92c9279dc92c927b,0x692692692692d3ec,0xdc909696de09692,0x9409697de79d90db,0x46464c97bc9452e0,0xc96c96c964164646,0xc92c92c92c92c926,0xdc929dec92c928de,0x42424242424c9249,0x41040402c92c9242,0xbde414141ade4141,0x42dde4cde293e041,0xb3e6942ede4c9242,0x2692692692692692,0x9269269269269269,0x2926926926926926,0x4040692692292692,0xc90c90c90404040,0x92c92fdec92c90c9,0x404c9259dc920eec,0x2c92c920c9041040,0x92c92c92c92c3ec9,0x2c92c924c92c92c,0xc904e8d04040404,0x2692692692692404,0x1069229269269229,0x2424242424201414,0x9626926926926924,0x6c96696164676466,0x2c92292c926c96c9,0x92c92c92c92c9229,0x692692692c9210dc,0x6766962692692692,0x767e3e46d676726d,0xc96c96c966961096,0x6c96c96c96c96c96,0xf3ec92cac92c92c9,0x2c9260dc92c92c92,0x9269269269269269,0x6926926926926926,0xe53e55d84d03d32d,0x4e04e6906d7f5d73,0xdc948d97d37d86d1,0xd69dc93af8dc8db8,0x60d10d3a2ee1ee79,0x609609669699d89d,0x96c960960966924e,0xa697a4cc97ac97ac,0x76696697a697a697,0x96c967a6c9669616,0x691c91c91c9167bc,0x6716917169171691,0x96296c96c96c96c9,0x171c96c96c96c962,0x6156d676736d6717,0xc967ac96c96c96c9,0x60dc91c916c96c96,0x9769717171c91c91,0xc60dc929c929c976,0x3e65d94d13d42d74,0xd47d96d69783e696,0x3ec93a09dc958da7,0xda4d23d52d3ad3ea,0xd10934e109169175,0x944e209269268d57,0xa9d6923ee6920920,0x2692692692692692,0x4e69269254e69269,0x69269289d6926926,0x1414102692692692,0x2f9c9f94f9201414,0x6924242424242424,0x2692692692692692,0xf969269269269269,0x74ef904040404069,0x69f9694f94040404,0xf994e69f984e69f9,0x2f904040f92f9069,0x9269269269242424,0xa4e1991991726926,0x72c92f9c9f9c9f92,0x7272727272727272,0x99d72727272d91d9,0x1c91027272727272,0xc92c920199199199,0x2c92c92c92c92c92,0x92292c92292c92c9,0xc92c92c92c92c92c,0x9c92c92c92c92c92,0x4e99109929929929,0x201c4e991991991b,0x92992992e4ed4ef9,0x99f999f92f4e9929,0x990990990990990,0x90290c90c90c90c9,0xf905ec9f9c90c902,0xf9c9f915ec9f9c9,0xf9c9f9c9f90f92f9,0x2c92c92c92c92c92,0x99c92c92c92c92c9,0x90f90990990990f9,0xf92f9099f925e99f,0x9f92992992992f90,0x900900900909909,0x90991991091091,0x9029009009019019,0x1391710913910902,0x9919910912912915,0x999d90d901991991,0x9519591951d9099d,0x5590952959295590,0x2959295593955909,0x5599955999559095,0x9559095590955909,0xd9099d999d90d919,0x6909990970969091,0xa0d90dc999fcf909,0x6910d4cc999c929,0xf9019915199151f9,0xf919f9c9f9c9f9c9,0x91c91c91f919f9c9,0x291c91291c91c91c,0x1391c91391c91c91,0x91291c91c91c91c9,0x993b99f91f91291c,0x97a19997a997a991,0xd99f917af9997a1,0x1f91f901f9099f90,0x15199151f90f91f9,0xc9f919f9c9f90199,0x91f9c9f9c9f919f9,0x291c91291c91c91c,0x1391c91391c91c91,0x91291c91291c91c9,0xf9caf91f9c91c91c,0xd9f9c9f929f94cca,0xd969d9ca1d97d969,0x69f969f9caf9caf9,0x969f910d69f9d9f9,0x1d9f9d929d929d9f,0x1d9f9d9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 70 [0x203497142d903497,0x971420349997174,0x4269034971420349,0x92c712d142034971,0x1420349fb7142034,0x203497142b203497,0xb714203495a71a14,0x275e503714203495,0xb9d714250399d714,0x4260d033b7142503,0x2503714c7e250371,0x7142503c3d7199e4,0x5032fd7142509fd3,0x3714250c1e37142,0x476d25037158e425,0x319d71447e250371,0x714250369d714250,0xe142503714250309,0x61d814250389d70b,0x4250361d71742503,0x82d7174250382d81,0x1425a1d037142503,0xa1d0361742a1d037,0x971742031ad7142,0x7174695037174503,0xa1725037174503fb,0x4250371725035a71,0x37142503c7d71a9e,0x2503a4d714250efd,0xd036142533d03714,0x371742503714233,0x88e425037e6d1425,0xfb99714503099971,0x71425030e3714503,0x5f2e0371425037ed,0x370ae1425037142,0xa1250309714d5e25,0x2503712503095a71,0xa71425033c71477e,0x42503a3d71425034,0x42503714203a3d61,0x3eb71bc250361bc,0x12503eb61425]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 3579 [0x9d929d969d929d91,0x1d969d969d969d96,0xd969d97d97d969d9,0x9f969f969f9d9691,0x9ca4cf9caf969f96,0x5cd97d969d9ca7af,0x969d9199d97d97d9,0x9f969f969f969f9d,0xf3e7bf97bf969f96,0x940dd999d999d9f9,0x7b69f999f9d940dd,0xd91d97d969d97b69,0xd9f969f969f9d969,0xd929d969d969d929,0x97d969d97d969d97,0x7d97f97f97f97f9d,0x91d91d910d7d97d9,0x24ee722921f97f9d,0x2727272727229729,0xcb93c993c693c9a7,0x93cb93cb91b91b93,0x9a9f9a9f9a9f9a9f,0x969f945e69a935ef,0x969f969f969f969f,0x912916919a1f969f,0xb919ad99a6912916,0x99ad99ab91b91b91,0x9a9f9a9f9a9f9a9f,0x969f969f9a9f9a9f,0xa699a699a29f969f,0xb91b91b9169f9299,0x969f9a9f9a9f9691,0x6916919a169f969f,0x109ab91b9109a691,0x91b91291b91b91b9,0xb91b91b91b91291b,0xf9a9f9a9f9a9f99a,0x99a19a69f969f9a9,0x19ad99a1691699a6,0xd969d969d99ad99a,0xa19a699a699a699a,0x1699a299a699a299,0x91a9109a69169169,0xa99ab99a1b91b91b,0xa90a909aa99aa99a,0x99aa99aa99aa99a0,0x169169169169a91a,0x91025e6916910169,0x65e99199199155e9,0x9199f99985e75ef9,0x9919912919919912,0x9f9c9f9991991991,0x95ec9f9c9f9c9f9c,0x9c9f9a5ec9f9c9f9,0xf910c91c91c9101f,0xf9c9f9c9f9c9f9c9,0x9199f9c9f9c9f9c9,0x991991991991f4e9,0x99f91019910199f9,0x9919918080808080,0x8080619080190801,0x6868602908029080,0x996396b969963960,0x990290996996996,0x9851959195162905,0x9995598529592955,0x5999559995593955,0x5985592955999529,0x9969960619955985,0x8686561609909906,0x9686196196868656,0x8686a96396a96863,0x6029019019029086,0x86860a90a9068080,0xa02909a60a90a906,0x806080802980809,0x96a96a9608080608,0x996569a09a62986a,0xa89a89a19a699656,0xa199aa99a199aa99,0x9aa99aa99aa99a69,0x696696299aa99a29,0x696699a699a699a6,0x6696699a699a6696,0x399a299a69669669,0x6965619a299a399a,0x8619686868618656,0x600d868686860196,0x6696062982968629,0x9169639669639669,0x6916912916916916,0x1968151818151291,0x8629862968686196,0x6696396696696396,0x6861629169169129,0x6868649d86080808,0x6916966960690690,0x6868686868681691,0x6196861991991868,0x68686296cc868619,0x96996396a9699639,0x1291291519969969,0x6860808068699199,0x5985195919516068,0x5999559852959295,0x5599955999559395,0x5598559995295929,0x615599955985598,0x5686561606996996,0x9019080806868686,0x96396a9686396801,0x290290190868686a,0xa908086868080190,0x6865609a60686860,0x6019686196860865,0x9687a297a8686868,0x6396a96396062982,0x97aa97aa97a87aa9,0x686a97a297a297aa,0x6080806865686568,0x6080806196861968,0x96a96296a96a96a9,0x868659d8a9629a92,0x96396a96396a9086,0x9a299a868a969a6a,0x90a90a909aa99a29,0x801908039080803,0x290802908039019,0x9080508080390808,0x1955909909909909,0x9529592958a51959,0x9755999559395599,0x7559395597559755,0x167676398a68a559,0x9915199199151397,0x6296863986196196,0x6991991991868629,0x9099099099039061,0x6569969965603909,0x629676a961961967,0x1717176397397629,0x67610d76397a6167,0x3901717139739167,0xa90390990507050,0x99099039190a9019,0x9039290990290990,0x9909909909909909,0xa97a519919915139,0x1a91a97a197a197a,0x991a9139a9129129,0x397a9a18a3971991,0x3961717139717171,0x5659767619963976,0x195165c68a04e616,0xc529592958a51959,0x59995593958a5595,0x8a58a5595c559995,0xe3e68a68a5c55975,0x6762a5ee65c8a65c,0x4e61767676165639,0xb96b91b916b96991,0xb966ee2ab9619619,0xcb96396b96296296,0x396396b96b96b96e,0x96b91b91b91b9656,0x6b90960960960960,0x7961b91b916096b9,0x6560965616096096,0x96091609ca09ca09,0x609ca09ca1960961,0xca390ca090ca090,0xa99ca990990990b9,0xa99ca99ca99ca99c,0x68a6762a616ca99c,0x2a62a62a61996767,0xa62a67a2a62a62a6,0x12a16ca2a64c2a6c,0x717171712a12a12a,0x8a998a7171717171,0x92aca33e2a8b2a99,0xaca998b2a99292a2,0x762a6ca7a2aca4c2,0xa62a61b9676765c6,0xa7a2a62a62a62a62,0x77a2a7a2a7a2a7a2,0x7a77a77a77b7a77a,0x66967677a77a77a7,0xa76396ca6ca62a67,0x767660d767a61677,0x62d1717139167676,0xd1b5e3985db4d33d,0x39ca2c5e39278d67,0x272727289d7239ca,0x39739739b9d73927,0x92d5e17272727272,0x272727272ca2ca2f,0xd95bd91d9395b727,0x7d97d97d97d999d7,0x9317171717171391,0x3f93693171713736,0x5e69169369369369,0x691691691691691e,0x9169169139169391,0x9139139693916916,0x391691691f916916,0x9669169139691691,0xc9f96c9669616766,0x6c96c96c96f9c9f9,0x1691691691c916c9,0x91b9151b91518a69,0x92a92192b921b91b,0x692692692a92a921,0x2692392292692292,0x9269269269269239,0x9269239269239693,0x1b91b91516926926,0x692a92192192a915,0xb692392692292292,0xb395b695b695b695,0xb25b0695b695b395,0x29928b5b09909905,0x98b998b299299299,0x3909396096096399,0x969919916096096,0x6296096096196196,0x9656395093909629,0x9919919910960960,0x6996996397961991,0x29559a9519591951,0x9559395599952959,0xa955999559995596,0x559695593958a559,0x40d24e6398a68a9b,0xb996566965640d39,0x69940d639997b997,0x997b997b196a9619,0x9927bca27b392639,0xb397b39992992992,0xb997b997b997b997,0x3909990939092397,0x9c9397bc99962e09,0x9739699399929c92,0x939ca19965676563,0x196c96196c96139c,0xa295bc9ca4cc9ca2,0x5b39739c939c939c,0x75b75b75b75b75b7,0x5099050990990390,0xa909972e0390990,0x99099039190a9019,0x9939290990290990,0x9909909909909939,0x1991518a39990990,0x92a9219b19b19915,0x272a92a92192a921,0x7239229272292727,0x50d7397272727272,0x6950d250d7239739,0x27b27b2c950d750d,0x92727261672c9239,0xf5e1723973973973,0x93972727b27b2f92,0x69d97d927272d91d,0x69d969d969d969d9,0x9d919d909d9169d9,0x9d929d909d909d91,0x69d909d95d909d92,0x95d969d939d939d9,0x169169169169139d,0x195169d969d9f9d9,0x9529592958a51959,0x6955939559695596,0x9695596955939559,0x5969559695596955,0xa69d969d98ad98a5,0x909d95d916916918,0x919d9091d909d95d,0x909d9f9d919d909d,0x9f939f929f9d929d,0x9f969f969f969f93,0x169d969d969d969d,0xb1519b1519b19b10,0x691f9a9f9a9f9019,0x1291691691691691,0x9139169169129169,0x3916916916913916,0x518a691691391691,0x21b91b9109151091,0x92a92192a92192a9,0x922927eea9229a92,0x6923926926926926,0x2692692692692392,0x3969269269239269,0x9212692692692692,0x9169136926926926,0x206e692692692316,0x9269239239269269,0x6926921692392396,0x9212692692692392,0xc926166926926926,0x9163960960962c92,0x960961960961b91b,0x96296098a398a61,0x913916096096296,0x1b91b91091091091,0x9a9519591951b915,0x39559b9529592955,0x9b9559b9559b9559,0x5939ccd559dcb955,0x8a798a798a791b95,0x39b5e1b934e13979,0x979a98a395795791,0x9a98a39a979298a2,0x9f919f919f9c9f97,0x98a798a6cdcad79a,0xa20edfd798a798a7,0x98a798a39798a798,0x2a944e239a979a97,0x51b91b9151239c5e,0x9239a92192192a91,0x292a92a92f92a92c,0x6b96b96b96a92292,0x96a96a96a91639b9,0x92092092392639a,0x9a92a92a92a92092,0xa98eea9d09390923,0x39a90939b9093909,0x36936938a369f9a9,0xf931b9353b9353b9,0x9369369354e69339,0x6932939ee69335e6,0x6916913912969293,0x1691691691691691,0xa9b98ab98ab98a69,0x9151beeaee69a9f9,0x691a9f9a9151b916,0x3969129691291a9d,0x6916916916913969,0xa961b966966964a6,0xc9639f9c96c96c96,0x645ec96c96c9664e,0x691c9139b9dc9391,0xc969b9694a691691,0xa69c939b9ddeecee,0xa9394ab9394]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 61 [0x38fd712d14695037,0x71425035cd714250,0x8e250371425d4e03,0xd3714250378d7142,0x425031fd714250af,0x4e0371425005d371,0x7186d42503714258,0x5050e371466d2503,0x3714250300d7142,0x98e4250371425e2e,0x2503714295e50371,0x7142503f7d7169e4,0x50328d714250308d,0x5a712b25035a7142,0x42b25035b7142503,0x2b250371425035b7,0xc71a12b250371a4,0x1a142500c7142503,0x425038b7142500c6,0x508b61a142508b71,0xb361a1425cb37142,0x61a142537b71425c,0x14250b037142537b,0x20b0361a1420b037,0x5a71a14203d3d714,0xa125035b71a42503,0x30fd714250bfd371,0x714250b1e3714250,0xd5035a7142574e03,0x5a714b1d503614b1,0x470d50361470d503,0x425037142b250371,0x5a7425035b5a71a1,0x425000e37125035b,0x35b7142503bed71,0x4223d035b714205e,0x3d036142523d0371,0x1422]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := stepQ (nl := 487) (nx := stop_x_7) (decH stop_P_8 2753 [0x169169139f94a14a,0x5ad695ad69396939,0x8a51959195593969,0x6958a54a52959295,0x9b955939559c9559,0x9559b9559b958a55,0x68a4a8a559b9559b,0x8a4a64a69969968a,0x91991098a098a991,0xbb91b911b9912912,0x991991991991b911,0xae98ae98a511b391,0x1bb91e911be91e98,0xa791991991991991,0x9911b798a798a798,0x69965611b11b1991,0x9609619699169965,0x92b92b9229299261,0x2929929929929922,0x2b92b92292392392,0x9656299299299299,0x9619609616996569,0x9299229299261960,0x392b923929929922,0x2c92c92c92c92b92,0x12992992b9239239,0x9f92f92519919915,0x939f9eee99f92f92,0x91f93f93f931399f,0x339f999f999f999f,0x933909309309309,0x1930931991991093,0x3293293093093193,0x930930930933909,0x9793199199199151,0x9591951799939933,0xea5295929559ea51,0x9995599955939559,0xea559995590c9955,0x99955939559ea559,0x8a798a7915599955,0x9199199139798a79,0xa794979497957957,0x9798a798a798a798,0x92292498a3949794,0xf9c9f92492394922,0x49249219f949f919,0x974e242424249239,0x193413435343532a,0x4242423923193a93,0x4239292424229242,0x1435343532424242,0x84e42193a9319343,0x29247a297a424242,0x2424242394392294,0x6164656465642424,0x292426196a961964,0x92424294e4229242,0x9124242424242423,0x919918a498a498aa,0xe49b98ab91b916bb,0x498a498a19498afe,0x91b916b491291291,0x1b91491b914916bb,0x798a7916b51b9139,0x9919916b798a798a,0x95195919516b16b1,0x5599952959295597,0x9559b9559b955979,0x795597955939559b,0x798a798a791b9559,0x5ed5e1b9a4e1798a,0x96b96b9656b9656f,0x961964961969916b,0x92b9229249264964,0x992992992992292b,0x2b92392292292392,0x32992992992992b9,0x1934931993539935,0x9992f92f92193493,0x49f9229f92920fef,0x699656f999f939f9,0x919f919f96169965,0xc96296996296996f,0x5bc95bc913916c96,0x5b995b395bc95bc9,0x5bc95bc95b395b99,0x496496b95bc95bc9,0x1b91b91b96b96496,0x4979196496196496,0x6996996996794979,0x1991391629699629,0x51991991991b9139,0x1955999151991991,0x2959295594951959,0x55939559b9559495,0x9559b9559b9559b9,0xb9559b955949559b,0x9656169969967961,0x6296296996b97957,0x1969963979639699,0x7919794979996196,0x7949794979497919,0x9794979c96496796,0x96c965626c96c964,0x6496196196496564,0x96396c96c9639649,0x292496c96296296c,0x4916496496492292,0xc92c924924926496,0xc962492492c92c92,0x61649c9219c96c96,0x9c92c92c92492492,0x9699656996996564,0x2962969964961961,0xbc95bc9996396996,0x699c95bc95b39c95,0x6c965bc95bc95b61,0x1c91c91c91c916c9,0x15bc95bc95b199c9,0x99699119991991c9,0x5199199151996996,0x495b195b195b495b,0xa49129129491495b,0xa397ab97ab97a397,0x9279179997a99b97,0x9169929929929929,0x9216e99492619919,0x9929929929929929,0x91799921ad992992,0x9929929927919919,0x9b92b92b92b92992,0x51959195599929a9,0x5949529592955949,0x5599955939559995,0x9559995599955999,0x4955949559495594,0x9995599955999559,0x3199559995599955,0xb991318a9939938a,0x9eb99eb99493b313,0x91f93f9326ef9eb9,0xc0d99199199136e9,0x9599549599f999f9,0x5eb4e699949f9499,0x4931931934936915,0x3393993293293993,0x93993b93393b93b9,0x9351991991991539,0x7939939939939937,0x9979993993993993,0x3793997999799979,0x31eb991317999399,0xf93f9356e46ef9eb,0xd99199199166e991,0x79997999f999f92a,0x9b909e909790999,0x99f9b9f9b965ec4e,0xe99199eb99eb9913,0x3f93f919f9eb3146,0x9199199176e991f9,0x9c9d99f999f93ad9,0x9f99b49999b99694,0x99bf975ed4e999b4,0x9903ebf93c9d16e9,0x56e99099099026e,0x99086e990993993,0x9f999f9396e99099,0xe699979996999199,0x3993536935385ee4,0x990399399399399,0x9009099019049019,0x9369339009030900,0x2936936932933936,0x3690290690690290,0x9369369369369369,0x6906906906906936,0x9136e99131693693,0xef903166e9919919,0x29990f93f9386e76,0x9709690999f999f9,0x9982ef9096909990,0x6ee5e69296929698,0xd690f93f930f900,0xc0d99c0d9903f900,0xef93adf92ad99099,0x9f999f9099f99996,0x91f901999f999f99,0x91f91c9df901f91f,0xf91f91f91f91f91f,0x1f91f91f9019f999,0x8099199f91f91f90,0x9919918181808080,0x1fe8080190190801,0x1991391802980290,0x1991519919913917,0x8079019919919915,0x5195919518181080,0x9559852959295598,0x9955999559395599,0x5985599955999559,0x155999559855985,0x508050199199108a,0x29080808a0808080,0xf98a88a398a80290,0x98f919f98f98f939,0x808088a8088a19f,0x8050805028282099,0x8282019080190810,0x9272392727239282,0x2927272292722922,0x802727272727272,0x808080808080808,0x1072723978280808,0x2727272828282820,0xbc989b89b89b8727,0xbc98c9895e05ec98,0x8080808080807c98,0x788b808080808080,0x5b85b015b075b75b,0x17171717171715b8,0xe839899839871717,0x99a5e15e83989992,0x1991519915109939,0xb195b85b195b85b0,0x9181291815b85b85,0x1713917139181812,0x7eb7510717171717,0x998b3b013b9915eb,0x199919eb99eb19eb,0x9100d991991991eb,0x1717129992919912,0x1717171713917139,0x17171eb11ad71717,0x717171eb8eb8eb17,0xeb19a717171eb010,0x1717171eb1717171,0x90709a0109a717,0x991991091091009,0x190901902fe0999,0x9109029029009009,0x1717151391710913,0xa019915199199109,0x1959195199199108,0x55999529592958a5,0x999559995599958a,0x95599958a5599955,0x99199199108a08a9,0x9f90f90991991991,0x91f901f9099f97a9,0x91991f999f91f91f,0x9f92999f91f99919,0x91f91f91f901f909,0x990990509905099f,0x190991990990990,0x9009009009019009,0xa79a79a3900909a0,0x702907070290399,0xa79a79a707029029,0x7070707070707079,0x98a0999098a09170,0x7297297098b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 691 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[4,0,1,120,175,305,3,313,68,54,172,475,594,170,577,344],[201,495,464,466,620,632,220,472,585,591,318,376,486,647,563,7],[602,579,659,665,677,774,820,860,865,883,884,931,938,949,950,1106],[1183,1252,1275,1328,1330,1348,1349,8,596,638,679,682,683,686,688,749],[752,753,756,776,777,780,782,794,795,797,799,801,827,830,834,836],[838,867,869,917,919,1004,1005,1008,1010,1064,1066,1172,1175,1189,1191,1233],[286,477,571,608,626,641,653,671,678,690,691,692,693,694,695,696],[697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712],[718,719,720,721,722,723,724,725,726,735,736,737,738,739,740,741],[742,743,744,745,746,747,748,759,760,761,762,763,764,765,766,767],[768,769,770,771,772,784,785,786,787,788,789,790,791,803,804,805],[806,807,808,809,810,811,817,818,819,823,824,833,845,846,847,848],[849,850,858,859,861,866,871,872,873,874,875,876,877,878,879,880],[881,882,885,886,893,899,902,903,904,905,921,922,923,924,925,926],[927,928,929,930,932,939,940,941,942,943,944,945,946,947,948,951],[952,953,958,959,961,962,963,964,965,966,969,974,975,976,977,978],[979,980,981,990,991,992,993,994,995,996,997,998,999,1000,1012,1013],[1014,1015,1022,1023,1029,1030,1031,1035,1036,1048,1049,1050,1051,1059,1060,1068],[1069,1070,1071,1076,1077,1080,1081,1092,1093,1101,1102,1103,1107,1113,1114,1115],[1116,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1130,1131,1141,1145],[1146,1147,1148,1149,1150,1159,1160,1168,1178,1179,1193,1194,1195,1196,1215,1216],[1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1231,1235,1236,1237],[1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1264,1276,1277,1278,1279],[1286,1289,1290,1296,1297,1307,1329,1331,1332,1333,1358,1359,1360,1361,462,680],[681,684,685,687,689,713,714,715,716,717,727,728,729,730,731,732],[733,734,750,751,754,755,757,758,773,775,778,779,781,783,792,793],[796,798,800,802,812,813,814,815,816,821,822,825,826,828,829,831],[832,835,837,839,840,841,842,843,844,851,852,853,854,855,856,857],[862,863,864,868,870,887,888,889,890,891,892,894,895,896,897,898],[900,901,906,907,908,909,910,911,912,913,914,915,916,918,920,933],[934,935,936,937,954,955,956,957,960,967,968,970,971,972,973,982],[983,984,985,986,987,988,989,1001,1002,1003,1006,1007,1009,1011,1016,1017],[1018,1019,1020,1021,1024,1025,1026,1027,1028,1032,1033,1034,1037,1038,1039,1040],[1041,1042,1043,1044,1045,1046,1047,1052,1053,1054,1055,1056,1057,1058,1061,1062],[1063,1065,1067,1072,1073,1074,1075,1078,1079,1082,1083,1084,1085,1086,1087,1088],[1089,1090,1091,1094,1095,1096,1097,1098,1099,1100,1104,1105,1108,1109,1110,1111],[1112,1128,1129,1132,1133,1134,1135,1136,1137]]
def stop_d_9 : List (List Nat) := decS stop_W 52 [0x25b9037142503397,0x379714250359714,0x8a71425039a71425,0x7142503fc7142503,0x2503ca71480d2503,0x30a714250321d714,0xb716b42503714250,0x142503e971425034,0x1425037142503a97,0x50387142503c9729,0x52d7142501c37142,0x7142508c37142503,0x250389714c1d2503,0xd3714250362d714,0x71ac425037142504,0x250301d7142503cc,0x2503714250193714,0xc71425037a7f1d14,0x42565d0371425034,0x5603714250332d71,0x503dc71426036142,0xd03714203496142,0x371425033b714256,0x717425037142d950,0x4250309714250399,0x4250371426950371,0xfb71425032c712d1,0x7142b25037142503,0x425035a71a142503,0x1425035b71]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := stepQ (nl := 691) (nx := stop_x_8) (decH stop_P_9 2627 [0x63e72621cf1dba71,0xe73c6072c673e706,0xca3e84c693e76983,0x2d12dba8102db3e5,0x52d8642d32d76762,0x92d1882d72d3a62d,0xd757c2db2d81a2d8,0xd13d03df2d8e2dd2,0xd8343d855a533d23,0x3d53d83858f1d102,0xed3e1f91012c3e16,0x3d73d35304ef3ee3,0xc3db3da3d93d5358,0x2f3d18e3d355ad3d,0xe34e101f924e14e1,0x4d84e74e64e54e44,0x124d814d63656860,0xd64d35354d44d34d,0x4da4d94d84d53574,0xba818d4d355ac4db,0x4e5094e82826cf3d,0x4e369b4e38c507ca,0xbae4e869d4e89c5c,0x5d85f4de4d804d1,0x1818535d25d815d3,0xd65d53555d45d358,0xd355aa5d95d85d75,0xaf4e816181c628b5,0xe3bc60ac05e5062c,0xdc35e8cc25e3c915,0x3656ca2e4d12d45e,0xe5d28385d5d8c5d6,0x936d26d16d06df5d,0xa55e818186c42483,0xefc40ec65e39042c,0xd95e10d85e00d75,0x392caf4d22d8a5e2,0x5339266d56d46d48,0xda6d96d86d76d283,0x90161c6d064839b6,0xd5ec5eb5e026206c,0x4960691d56f5ee5e,0xe6dd6d7902a795d9,0xa591d549d9f6d0d9,0x59717c5106e540d,0x17d07d72ec5216e5,0x8a26e890dac6d559,0xe89f946e30d36e89,0xe516152c60640d56,0x27dda76e5262ac66,0xd96e60d86e8950d6,0xe89f9c6eb6ea6e70,0x7dda5056f6ee6ed6,0x1a0a1a0a5d989603,0xd57d893903a3947d,0x7e127d087d77d67,0xe37e27e02017ec90,0x37d0393a67e57e47,0xa0a1a0a5d93ad93a,0x59059a7d97d70591,0x7e716173c6b7dea4,0x7e1a0687e7262bc7,0x480d6c7dfa7050d9,0x5d732d6b7e90da7e,0x6faeae7dd7d76760,0x71d7871a708d4f7d,0xd38d828d18d771d7,0x788d478d68d58d48,0xc7d1b0be7dd7d7d9,0x91a969a97497d91b,0x8d98d497591a969a,0xd492e7ed7ec7ea,0x490498a49049f7e2,0x49fb08e0bb7d498a,0x61769b8dea67a18e,0xe726228e7c966971,0xd68e490658e48e38,0x8e4969c8d0b49060,0xea76767688e49c97,0xa9749746e8dd8d0b,0xc8d1b709df8d4978,0xeb8e717a8e198e8c,0x90e8e7272fcd8ec8,0x29e30d19e09ef8ed,0xea0dd9b8dfa739e0,0x915d42d759eb0d49,0x9dd9e8dd8d1bfa7d,0xd975949d39d729d1,0xd89d79dd969d59d7,0x594c6b9d2b4a9d99,0xe59262cc69e59161,0xd60470d689e40679,0x9d3ba9e46999e480,0x46dc5d14d53d596c,0xd59659f7d6596596,0x29393b2be9dd9d19,0xd0ad439298298f9d,0x395ad4ad3ad2ad1a,0x9d4293925d52d294,0x9295bc9d5b4be9dd,0xd7ad2982986ad293,0x929129c9eb9e698a,0x9ad439e9ed9e1296,0xdbad220d42f9eaad,0xbdfad39eaddadca,0xae4f939039f9390,0x2b4bb9d1aeb0d4fb,0xc2ae29161295c1bd,0x96f93903ae29262d,0xe4c94ae490d6039f,0x35d2962d62bd4b5a,0x39294a1d4b2b4646,0xbd4392982983bd29,0x9bd8bd7bd6bd5bd4,0x12919c292bd5b439,0x922927ae10d6ae29,0xbae390aae9ae8ae2,0x47acae4a0d29040d,0x24d63d291bd3bdae,0x9d408d293956dd5d,0xd2939294a1d5b3b2,0x39cbdbbd298298ab,0x1cd0cdfbdebddbd4,0xae1c44cd3cd392cd,0x429566d2296cfaee,0xd0d40c0d0be50412,0xd3bee0d2be4c91be,0xcd8181851214bef0,0x419798cd7cd26cd5,0xbe1014a126be5be1,0x454792abe9be8be7,0x41979acd29cd121,0x3939d491a5cbebbe,0x9fbeebedbe0204a0,0x919119119015b90b,0x2d1490dcdccdbcd4,0x12971a1ce10ce57,0x9fcdecd7212ce501,0xe3ce15050790b912,0x5a93a9296ce5ce4c,0x2c0d508ce7c7ce2c,0x9acea9b9519ce525,0x9b9cce19b9bcea9b,0xda91a34d82d5dce1,0x5abd3bd6adf9d49,0x191dd0dd7919a901,0x99a91903dd2dd790,0xe00de12fceece1a9,0x91a514de3de2de1d,0x95dd4dd30101293a,0xe5de3c3a93a92902,0xd869870a7798c6d,0xa690a00a7de8282d,0x1d8de01d8100a690,0x81690ab1d10a9de1,0x89dd8dd7977dd6dd,0x79392d1a93a91979,0xdecdebde1ade71a7,0xddadd7971b1d129d,0x7929212fde1edeb,0x92969ddd0ccddc91,0xee2ee1ee0ee1a93a,0x95ee3694ee369a93,0x6ee6932326936936,0xa969a969a90a97ee,0xe369a98ee369a910,0xa870a77944da2d9e,0xddedd7978c1d1690,0xeaee1a93a919798f,0xee01deec9cee12be,0xa77930fefee1691e,0xd7970ed1c1d12971,0xe4c290979292ed1e,0x92a54db2d9c2fe1f,0xd7ad5929592947d5,0x592592e0d3ed6bbb,0x2a692a692a02a3fe,0xfe695fe4fe01d590,0x92a9cd5cd5917fe6,0x194ed0ed11916dd1,0xed7ed6ed5ed1916b,0xdedcedbedaed9ed8,0x12fd1fd0fdfedeed,0x5929592939592a59,0xfd09394ed9fe18fe,0x9b9100921afe4fd3,0x95c093edcfe1bfe0,0x4f3969ffeefedfe3,0xfd6b59474f374f27,0x39674f592592f0d5,0x1d39039693969390,0x1874f0969774f091,0xd8ad592959293959,0xb191191092a139cb,0xd7fd6fd091981d16,0xf74f1bfdafd9fd8f,0x4f12284f184f084f,0xf584f101b9484f38,0xa592a59c2d5fd684,0x1d7dd16cd593a593,0x199919dfdcfd3198,0xa84f984f03e999e9,0x9302b84f01039302,0xe84fd84fc84f0201,0x309190efd202f84f,0x1c0d294fec194fac,0x94f21d320394f313,0x94f0931d694f3c95,0x3933903994f094a8,0xeffd2019319302,0xfcd94fc94fbc3090,0xd478977976d2e5d,0xacd7cd21e94f717d,0x4f790327b345ed79,0xa4f21d2a4f1a4f0a,0x6a4f441d324a4f03,0x7bffd2efd8a4f51d,0x8940e30e7920e10e,0xda4f45d64d73dd2d,0xdd6d0b4ffa4fea4f,0x8d98d18d97d57d07,0xdbd4bd9ad0ad59df,0x4b4f3b4f2b4f1b4f,0xd8dd4dd0ddecdbcd,0xfd3fd6ed1ededdad,0x7b4f6b4f5b4fcfd6,0xb4f2ab4f9b4f8b4f,0x50eeb4fdb4fcb4fb,0xea0e90e80e70e60e,0x1ef0ee0ed0ec0eb0,0xdc4f4c98921e11e0,0x9179179c9ec4f00d,0xc97907931e7b2c97,0xd4f4c9792079c979,0x248947932d4f61d0,0xe41e797b2347ed79,0x4d83de2d31e28951,0xa7d67d17de6d55d7,0xd1ad69d09da8d28d,0xddfcdccdebd5bdaa,0x2edfddbdd9dd5dd1,0xe61edfd7fd4fd8ed,0x1eb1ea1e91e81e71,0x12e02ef1ee1ed1ec,0x3910d2e4f1e4fcc3,0x9213e4f31e0d3393,0x28b8fd9ed1931933,0xd19031d5e4f19019,0xe27e4f3c96e4f341,0x20d8e4fdc3898b10,0xbae4f3131f0d9e4f,0x90894a894a890328,0x2ce4f61dbe4f51d8,0x398cd2393392f5d3,0xe29fdaed193193,0x84d93df2d898b20e,0xde4f086d9906d65d,0xd2ad79d8938dee4f,0x4a01099fbd6bdba,0xfe4f0209909bed99,0x4f22e00961e50e99,0xd03d090d1d2f4f1f,0x96d6a16d75d94da3,0xd8948d077d89f6d0,0xd898a4f4f3f4f89,0xdcad3ad6f4f5f4f6,0x9dcd0096a090cd7b,0x199b999199b92dd9,0x96a996a990999ced,0x71e41e70e60e30e9,0x99929f4f8f4f7f4f,0x90d1d0092af4f6ac,0x9042e32e9b22e9b0,0xf099a005f62e52e0,0x1305f205f0b9105,0x72e505f405f020c9,0x4db3d13d805f705f,0x87d0a6deb26d85da,0xbddad4ad99d8958d,0x93dd009eb091cd8,0xe990eb9909ded99,0x90992e82e00981e8,0x930d89b05f4950d8,0x9199199b989c05f4,0x5f99299221d99b99,0x5f89b999072e9bd0,0xc3d23df05f89aae0,0x90b6d9936d95db4d,0xead5ada9d8968d08,0xe9909eed992cd9bd,0x991e51ea0e90e40,0x2ea2e0982e09b090,0x39a5dc4dd3d33db,0xdd98978d315f215f,0x415f01019093cdfa,0x5f020201909cdd19,0xf0a1eb0e09615f51,0x9a15f915f815f715,0xc15f4509c2e32e0b,0x90c095d15f4f94f9,0x190119f919119f91,0xa092e15fb1ec0e09,0x9f909c2e00902094,0x9aa099af15f09f90,0x1225f125f0025f0,0x5f525f425f02325f,0x5a4cd0bd405af962,0xe09190919ddd090,0x570d1909e1d0c1ed,0x515f9825f40d725f,0x925f525231d5f951,0xf09b9a25f09b95f9,0x95d989d988d50b25,0x42ed1ee0e09190c0,0x9309e1d0b909092e,0x3a0dd25fc25f80dd,0x1e25f19101d193d9,0x9241dafdfed19319,0x19e1ef0e32f25f1,0xeab09b919019b919,0xbab03ef2ee2ebbd2,0x494b5dd4de3d43db,0x835f735f635f4894,0x5fa35f935f4c94fb,0xe940fde949453eb3,0x9e91e9d35fc35f69,0xe494f35fe35f1e96,0x45f145f045ff1e01,0x2e49345f261d4922,0x9a490499a490a2e5,0xbe2edbcb03ef2e49,0xd645f90d4cbd2ed,0x45f3131311d745fb,0xf490945f323251d8,0xf49aa49b45faaa45,0xb13eab49d45f0c45,0x93493489449323ec,0x11e99bfd42fd1fd9,0xab49b2e62e99402e,0xa255f46943e33ecb,0x1e91e969e9355f47,0x242455f4c9e969e9,0xe9755f655f555f4,0xedbe90e97ae97ae9,0x8959495913ebb423,0x21e4959e94959459,0x43e33edbbb12e]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 52 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[1,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691],[692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707],[708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723],[724,725,726,727,728]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [0x1425036]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := stepQ (nl := 52) (nx := stop_x_9) (decH stop_P_10 53 [0x9291909876054321,0x9a99989796959493,0xa2a1a0af9e9d9c9b,0xaaa9a8a7a6a5a4a3,0xb2b1b0bfaeadacab,0xbab9b8b7b6b5b4b3,0xb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 8610732147288833792
def wit : Circuit := ⟨[⟨.or, [3,4]⟩,⟨.and, [0,1]⟩,⟨.or, [1,6]⟩,⟨.or, [0,5]⟩,⟨.and, [2,4]⟩,⟨.and, [3,5]⟩,⟨.or, [10,11]⟩,⟨.not, [7]⟩,⟨.and, [8,13]⟩,⟨.not, [12]⟩,⟨.and, [6,15]⟩,⟨.and, [9,14]⟩,⟨.or, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 20) (p2 := 21) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128680__k13

theorem PEqualNP.Outside.V_meta_128680__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8610732147288833792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8610732147288833792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128680__k13.upper, PEqualNP.Outside.V_meta_128680__k13.lower⟩
