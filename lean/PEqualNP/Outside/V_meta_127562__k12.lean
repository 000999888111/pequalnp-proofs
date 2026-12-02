import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127562__k12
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

def w0 : Nat := 0xf0f00000f0f0

def w1 : Nat := 0x5f004c005f004c

def w2 : Nat := 0xa800a800a800a8

def w3 : Nat := 0xaa00aa00aa00aa

def w4 : Nat := 0xaa22aa00aa22aa

def w5 : Nat := 0xcc00cc00cc00cc

def w6 : Nat := 0xf000f000f000f0

def w7 : Nat := 0xf030f000f030f0

def w8 : Nat := 0xf800f800f800f8

def w9 : Nat := 0xfa00fa00fa00fa

def w10 : Nat := 0xfa32fa00fa32fa

def w11 : Nat := 0xfc00fc00fc00fc

def w12 : Nat := 0xff00cc00ff00cc

def w13 : Nat := 0x5ff04cc05ff04cc

def w14 : Nat := 0xa020a020a020a02

def w15 : Nat := 0xa0a0a0a0a0a0a0a

def w16 : Nat := 0xa0a2a2a0a0a2a2a

def w17 : Nat := 0xa0f0a0e0a0f0a0e

def w18 : Nat := 0xa2a0a2a0a2a0a2a

def w19 : Nat := 0xa8a0a8a0a8a0a8a

def w20 : Nat := 0xaaa0aaa0aaa0aaa

def w21 : Nat := 0xace0ace0ace0ace

def w22 : Nat := 0xc0c0c0c0c0c0c0c

def w23 : Nat := 0xcae0cae0cae0cae

def w24 : Nat := 0xccc0ccc0ccc0ccc

def w25 : Nat := 0xeee0eee0eee0eee

def w26 : Nat := 0xf000f000f000f00

def w27 : Nat := 0xf0f0c0c0f0f0c0c

def w28 : Nat := 0xfff0ccc0fff0ccc

def w29 : Nat := 0x2020202020202020

def w30 : Nat := 0x20f020f020f020f0

def w31 : Nat := 0x2220222022202220

def w32 : Nat := 0x2222222222222222

def w33 : Nat := 0x222a222a222a222a

def w34 : Nat := 0x22a222a222a222a2

def w35 : Nat := 0x22aa22aa22aa22aa

def w36 : Nat := 0x22ee22ee22ee22ee

def w37 : Nat := 0x22f222f222f222f2

def w38 : Nat := 0x2a0a2a0a2a0a2a0a

def w39 : Nat := 0x2a222a222a222a22

def w40 : Nat := 0x2a2a2a2a2a2a2a2a

def w41 : Nat := 0x2e2e2e2e2e2e2e2e

def w42 : Nat := 0x2f222f222f222f22

def w43 : Nat := 0x3030303030303030

def w44 : Nat := 0x30ba30ba30ba30ba

def w45 : Nat := 0x30f030f030f030f0

def w46 : Nat := 0x30fc30fc30fc30fc

def w47 : Nat := 0x3232323232323232

def w48 : Nat := 0x32fa32fa32fa32fa

def w49 : Nat := 0x3300330033003300

def w50 : Nat := 0x3322332233223322

def w51 : Nat := 0x3330303033303030

def w52 : Nat := 0x3330333033303330

def w53 : Nat := 0x3333000033330000

def w54 : Nat := 0x3333003033330030

def w55 : Nat := 0x3333202033332020

def w56 : Nat := 0x3333203033332030

def w57 : Nat := 0x33cc33cc33cc33cc

def w58 : Nat := 0x33ff20a033ff20a0

def w59 : Nat := 0x3b0a3b0a3b0a3b0a

def w60 : Nat := 0x3c3c3c3c3c3c3c3c

def w61 : Nat := 0x3f003f003f003f00

def w62 : Nat := 0x3f0c3f0c3f0c3f0c

def w63 : Nat := 0x3f2a3f2a3f2a3f2a

def w64 : Nat := 0x4444444444444444

def w65 : Nat := 0x444c444c444c444c

def w66 : Nat := 0x44cc44cc44cc44cc

def w67 : Nat := 0x44f444f444f444f4

def w68 : Nat := 0x4c0c4c0c4c0c4c0c

def w69 : Nat := 0x4c4c4c4c4c4c4c4c

def w70 : Nat := 0x4f444f444f444f44

def w71 : Nat := 0x5050505050505050

def w72 : Nat := 0x5050707050507070

def w73 : Nat := 0x50d050d050d050d0

def w74 : Nat := 0x50dc50dc50dc50dc

def w75 : Nat := 0x50f050f050f050f0

def w76 : Nat := 0x5454545454545454

def w77 : Nat := 0x54dc54dc54dc54dc

def w78 : Nat := 0x54fc54fc54fc54fc

def w79 : Nat := 0x5500550055005500

def w80 : Nat := 0x5510551055105510

def w81 : Nat := 0x5550545055505450

def w82 : Nat := 0x5550555055505550

def w83 : Nat := 0x5555444455554444

def w84 : Nat := 0x55ff44cc55ff44cc

def w85 : Nat := 0x5700570057005700

def w86 : Nat := 0x5757000057570000

def w87 : Nat := 0x5757444457574444

def w88 : Nat := 0x5d005d005d005d00

def w89 : Nat := 0x5d0c5d0c5d0c5d0c

def w90 : Nat := 0x5f004c005f004c00

def w91 : Nat := 0x5f005f005f005f00

def w92 : Nat := 0x5f0f00005f0f0000

def w93 : Nat := 0x5f0f4c0c5f0f4c0c

def w94 : Nat := 0x5f4c5f4c5f4c5f4c

def w95 : Nat := 0x5f505f505f505f50

def w96 : Nat := 0x5f5f00005f5f0000

def w97 : Nat := 0x5f5f004c5f5f004c

def w98 : Nat := 0x5f5f4c005f5f4c00

def w99 : Nat := 0x5f5f4c4c5f5f4c4c

def w100 : Nat := 0x6666666666666666

def w101 : Nat := 0x7070707070707070

def w102 : Nat := 0x7350735073507350

def w103 : Nat := 0x7474747474747474

def w104 : Nat := 0x7530753075307530

def w105 : Nat := 0x7700770077007700

def w106 : Nat := 0x7722772277227722

def w107 : Nat := 0x7744774477447744

def w108 : Nat := 0x7770777077707770

def w109 : Nat := 0x7777000077770000

def w110 : Nat := 0x7777007077770070

def w111 : Nat := 0x7777444477774444

def w112 : Nat := 0x7f227f227f227f22

def w113 : Nat := 0x8080808080808080

def w114 : Nat := 0x8880888088808880

def w115 : Nat := 0x8888888888888888

def w116 : Nat := 0x888a888a888a888a

def w117 : Nat := 0x88a888a888a888a8

def w118 : Nat := 0x88aa88aa88aa88aa

def w119 : Nat := 0x88cc88cc88cc88cc

def w120 : Nat := 0x88f888f888f888f8

def w121 : Nat := 0x8a0a8a0a8a0a8a0a

def w122 : Nat := 0x8a888a888a888a88

def w123 : Nat := 0x8a8a8a8a8a8a8a8a

def w124 : Nat := 0x8c8c8c8c8c8c8c8c

def w125 : Nat := 0x8f888f888f888f88

def w126 : Nat := 0xa020a020a020a020

def w127 : Nat := 0xa0a08080a0a08080

def w128 : Nat := 0xa0a0a0a0a0a0a0a0

def w129 : Nat := 0xa0a0a2a2a0a0a2a2

def w130 : Nat := 0xa0a0b0b0a0a0b0b0

def w131 : Nat := 0xa0aaa0aaa0aaa0aa

def w132 : Nat := 0xa0eca0eca0eca0ec

def w133 : Nat := 0xa0f0a0e0a0f0a0e0

def w134 : Nat := 0xa0f0a0f0a0f0a0f0

def w135 : Nat := 0xa0fca0fca0fca0fc

def w136 : Nat := 0xa0ff80cca0ff80cc

def w137 : Nat := 0xa0ffa0eca0ffa0ec

def w138 : Nat := 0xa222a222a222a222

def w139 : Nat := 0xa2a2a2a2a2a2a2a2

def w140 : Nat := 0xa800a800a800a800

def w141 : Nat := 0xa820a820a820a820

def w142 : Nat := 0xa888a888a888a888

def w143 : Nat := 0xa8a8a8a8a8a8a8a8

def w144 : Nat := 0xa8eca8eca8eca8ec

def w145 : Nat := 0xa8fca8fca8fca8fc

def w146 : Nat := 0xaa00aa00aa00aa00

def w147 : Nat := 0xaa00aa22aa00aa22

def w148 : Nat := 0xaa0aaa0aaa0aaa0a

def w149 : Nat := 0xaa20aa20aa20aa20

def w150 : Nat := 0xaa22aa22aa22aa22

def w151 : Nat := 0xaa88aa88aa88aa88

def w152 : Nat := 0xaaa0a8a0aaa0a8a0

def w153 : Nat := 0xaaa0aaa0aaa0aaa0

def w154 : Nat := 0xaaaa8888aaaa8888

def w155 : Nat := 0xaaaaaaaaaaaaaaaa

def w156 : Nat := 0xaaeeaaeeaaeeaaee

def w157 : Nat := 0xaaf0aaf0aaf0aaf0

def w158 : Nat := 0xaaff88ccaaff88cc

def w159 : Nat := 0xaaffaaeeaaffaaee

def w160 : Nat := 0xae0cae0cae0cae0c

def w161 : Nat := 0xaeaeaeaeaeaeaeae

def w162 : Nat := 0xaf8caf8caf8caf8c

def w163 : Nat := 0xafaf8c8cafaf8c8c

def w164 : Nat := 0xb0b0b0b0b0b0b0b0

def w165 : Nat := 0xb3a0b3a0b3a0b3a0

def w166 : Nat := 0xb8b8b8b8b8b8b8b8

def w167 : Nat := 0xba30ba30ba30ba30

def w168 : Nat := 0xbabababababababa

def w169 : Nat := 0xbafabafabafabafa

def w170 : Nat := 0xbb88bb88bb88bb88

def w171 : Nat := 0xbbb0bbb0bbb0bbb0

def w172 : Nat := 0xbbbb00b0bbbb00b0

def w173 : Nat := 0xc0c0c0c0c0c0c0c0

def w174 : Nat := 0xc0ccc0ccc0ccc0cc

def w175 : Nat := 0xc0eac0eac0eac0ea

def w176 : Nat := 0xc0f0c0f0c0f0c0f0

def w177 : Nat := 0xc4c4c4c4c4c4c4c4

def w178 : Nat := 0xc8c8c8c8c8c8c8c8

def w179 : Nat := 0xc8fac8fac8fac8fa

def w180 : Nat := 0xcc00cc00cc00cc00

def w181 : Nat := 0xcc0ccc0ccc0ccc0c

def w182 : Nat := 0xcc44cc44cc44cc44

def w183 : Nat := 0xcc88cc88cc88cc88

def w184 : Nat := 0xccc0ccc0ccc0ccc0

def w185 : Nat := 0xcccccccccccccccc

def w186 : Nat := 0xcceecceecceeccee

def w187 : Nat := 0xccfcccfcccfcccfc

def w188 : Nat := 0xce0ace0ace0ace0a

def w189 : Nat := 0xcececececececece

def w190 : Nat := 0xcf00cf00cf00cf00

def w191 : Nat := 0xcf8acf8acf8acf8a

def w192 : Nat := 0xcfc0cfc0cfc0cfc0

def w193 : Nat := 0xcfcccfcccfcccfcc

def w194 : Nat := 0xd0d0d0d0d0d0d0d0

def w195 : Nat := 0xd5c0d5c0d5c0d5c0

def w196 : Nat := 0xd8d8d8d8d8d8d8d8

def w197 : Nat := 0xdc50dc50dc50dc50

def w198 : Nat := 0xdcdcdcdcdcdcdcdc

def w199 : Nat := 0xdd00dd00dd00dd00

def w200 : Nat := 0xdd80dd80dd80dd80

def w201 : Nat := 0xddccddccddccddcc

def w202 : Nat := 0xddd0ddd0ddd0ddd0

def w203 : Nat := 0xdfdfccccdfdfcccc

def w204 : Nat := 0xe0e0e0e0e0e0e0e0

def w205 : Nat := 0xe0eee0eee0eee0ee

def w206 : Nat := 0xe2e2e2e2e2e2e2e2

def w207 : Nat := 0xe4e4e4e4e4e4e4e4

def w208 : Nat := 0xeac0eac0eac0eac0

def w209 : Nat := 0xeaeaeaeaeaeaeaea

def w210 : Nat := 0xeca0eca0eca0eca0

def w211 : Nat := 0xecececececececec

def w212 : Nat := 0xecfcecfcecfcecfc

def w213 : Nat := 0xee0eee0eee0eee0e

def w214 : Nat := 0xee22ee22ee22ee22

def w215 : Nat := 0xeecceecceecceecc

def w216 : Nat := 0xeee0eee0eee0eee0

def w217 : Nat := 0xeeeceeeceeeceeec

def w218 : Nat := 0xeeeeeeeeeeeeeeee

def w219 : Nat := 0xf000f000f000f000

def w220 : Nat := 0xf000f030f000f030

def w221 : Nat := 0xf030f030f030f030

def w222 : Nat := 0xf050f050f050f050

def w223 : Nat := 0xf0a0f0a0f0a0f0a0

def w224 : Nat := 0xf0aaf0aaf0aaf0aa

def w225 : Nat := 0xf0c0f0c0f0c0f0c0

def w226 : Nat := 0xf0f0c0c0f0f0c0c0

def w227 : Nat := 0xf0f0f0f0f0f0f0f0

def w228 : Nat := 0xf0ffc0ccf0ffc0cc

def w229 : Nat := 0xf0fff0fcf0fff0fc

def w230 : Nat := 0xf222f222f222f222

def w231 : Nat := 0xf2f2f2f2f2f2f2f2

def w232 : Nat := 0xf3a2f3a2f3a2f3a2

def w233 : Nat := 0xf3c0f3c0f3c0f3c0

def w234 : Nat := 0xf444f444f444f444

def w235 : Nat := 0xf5a0f5a0f5a0f5a0

def w236 : Nat := 0xf5c4f5c4f5c4f5c4

def w237 : Nat := 0xf5f0f5f0f5f0f5f0

def w238 : Nat := 0xf5f5c4c4f5f5c4c4

def w239 : Nat := 0xf800f800f800f800

def w240 : Nat := 0xf888f888f888f888

def w241 : Nat := 0xf8f8f8f8f8f8f8f8

def w242 : Nat := 0xfa00fa00fa00fa00

def w243 : Nat := 0xfa00fa32fa00fa32

def w244 : Nat := 0xfa22fa22fa22fa22

def w245 : Nat := 0xfa32fa32fa32fa32

def w246 : Nat := 0xfac8fac8fac8fac8

def w247 : Nat := 0xfaf2faf2faf2faf2

def w248 : Nat := 0xfafac8c8fafac8c8

def w249 : Nat := 0xfafafafafafafafa

def w250 : Nat := 0xfc00fc00fc00fc00

def w251 : Nat := 0xfc30fc30fc30fc30

def w252 : Nat := 0xfc54fc54fc54fc54

def w253 : Nat := 0xfca8fca8fca8fca8

def w254 : Nat := 0xfcccfcccfcccfccc

def w255 : Nat := 0xfcf0fcf0fcf0fcf0

def w256 : Nat := 0xfcfcfcfcfcfcfcfc

def w257 : Nat := 0xfdf0fdf0fdf0fdf0

def w258 : Nat := 0xff00cc00ff00cc00

def w259 : Nat := 0xff00ff00ff00ff00

def w260 : Nat := 0xff05cc04ff05cc04

def w261 : Nat := 0xff07cc04ff07cc04

def w262 : Nat := 0xff0f4404ff0f4404

def w263 : Nat := 0xff0f8808ff0f8808

def w264 : Nat := 0xff0fcc0cff0fcc0c

def w265 : Nat := 0xff22ff22ff22ff22

def w266 : Nat := 0xff30ff30ff30ff30

def w267 : Nat := 0xff33a020ff33a020

def w268 : Nat := 0xff55cc44ff55cc44

def w269 : Nat := 0xff88ff88ff88ff88

def w270 : Nat := 0xffa0cc80ffa0cc80

def w271 : Nat := 0xffa0eca0ffa0eca0

def w272 : Nat := 0xffa0ffa0ffa0ffa0

def w273 : Nat := 0xffa2ffa2ffa2ffa2

def w274 : Nat := 0xffa7eca4ffa7eca4

def w275 : Nat := 0xffa8ffa8ffa8ffa8

def w276 : Nat := 0xffaacc88ffaacc88

def w277 : Nat := 0xffaaeeaaffaaeeaa

def w278 : Nat := 0xffaaffaaffaaffaa

def w279 : Nat := 0xffc0ffc0ffc0ffc0

def w280 : Nat := 0xffccffccffccffcc

def w281 : Nat := 0xfff0ccc0fff0ccc0

def w282 : Nat := 0xfff0fcf0fff0fcf0

def w283 : Nat := 0xfff0fff0fff0fff0

def w284 : Nat := 0xffff0000ffff0000

def w285 : Nat := 0xffff00a8ffff00a8

def w286 : Nat := 0xffff00ccffff00cc

def w287 : Nat := 0xffff00f0ffff00f0

def w288 : Nat := 0xffff0c0cffff0c0c

def w289 : Nat := 0xffff4444ffff4444

def w290 : Nat := 0xffff444cffff444c

def w291 : Nat := 0xffff4c0cffff4c0c

def w292 : Nat := 0xffff4c4cffff4c4c

def w293 : Nat := 0xffff8880ffff8880

def w294 : Nat := 0xffff8888ffff8888

def w295 : Nat := 0xffffa020ffffa020

def w296 : Nat := 0xffffa0a0ffffa0a0

def w297 : Nat := 0xffffa0f0ffffa0f0

def w298 : Nat := 0xffffa800ffffa800

def w299 : Nat := 0xffffa8a8ffffa8a8

def w300 : Nat := 0xffffc0c0ffffc0c0

def w301 : Nat := 0xffffcc00ffffcc00

def w302 : Nat := 0xffffccccffffcccc

def w303 : Nat := 0xffffececffffecec

def w304 : Nat := 0xffffecfcffffecfc

def w305 : Nat := 0xffffffff00000000

def n21_T : Nat := 0x7272727272727272
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,16,32,64]
def n21_QM : List Nat := [1,4,8,0x80]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 15 4 4 16 0x1111 0xffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d2_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 1) rfl rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 1 = n21_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 3 :=
  lowSearch n21_B n21_l2 (by decide +kernel)

def n23_T : Nat := 0x7676767676767676
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,16,32,64]
def n23_QM : List Nat := [1,8,0x80]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 7 5 3 8 0x1249 0x7fff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w155,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l1_0 : LevelN true n23_T 1 n23_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 0) rfl rfl (by decide +kernel)
def n23_d1 : List (List Nat) := n23_d1_0
theorem n23_l1 : LevelN true n23_T 1 n23_d1 := n23_l1_0
def n23_x1 := toC16 n23_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len1 : 1 = n23_d1.length := by decide +kernel
def n23_d2_0 : List (List Nat) := [[w155,w185,w249],[w43,w155,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 1) (nx := n23_x1) (hintWords 2 64 [1]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 2 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 2) (nx := n23_x2) (hintWords 4 32 [0x6c]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n25_T : Nat := 0x4646464646464646
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,64]
def n25_QM : List Nat := [1,8,16,32,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 31 3 5 32 0x421 0x7fff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w155,w211],[w123,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 2 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w128,w155,w185],[w15,w155,w185],[w155,w185,w256],[w43,w155,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 2) (nx := n25_x1) (hintWords 2 64 [2]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 4 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 4) (nx := n25_x2) (hintWords 4 32 [0xe4]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n27_T : Nat := 0x5746574657465746
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n27_B n23_B n23_L (by decide +kernel)
def n27_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,6,8,9,10,12,14],[0,3,4,5,7,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,64,0x100,0x200,0x400,0x1000,0x4000]
def n27_QM : List Nat := [1,8,16,32,0x80,0x800,0x2000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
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

def n38_T : Nat := 0xfb88fb88fb88fb88
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,7,8,9,11,12,13,14,15],[0,1,2,4,5,6,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_QM : List Nat := [1,2,4,16,32,64,0x400]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n42_T : Nat := 0xacacacacacacacac
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,0x80]
def n42_QM : List Nat := [1,2,16,64]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 15 4 4 16 0x1111 0xffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d2_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2_0 : LevelN true n42_T 2 n42_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 1) rfl rfl (by decide +kernel)
def n42_d2 : List (List Nat) := n42_d2_0
theorem n42_l2 : LevelN true n42_T 2 n42_d2 := n42_l2_0
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 1 = n42_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 3 :=
  lowSearch n42_B n42_l2 (by decide +kernel)

def n51_T : Nat := 0x7f4c7f4c7f4c7f4c
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n21_B n21_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,6,8,9,10,11,12,13,14],[0,1,4,5,7,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n51_QM : List Nat := [1,2,16,32,0x80,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n53_T : Nat := 0x6262626262626262
def n53_R : List Nat := [0,1,2]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
def n53_Z : List SliceD := []
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by simp [n53_Z]
def n53_C : List (Nat × List (Nat × Nat × Nat)) := []
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,32,64]
def n53_QM : List Nat := [1,4,8,16,0x80]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 0 0 31 3 5 32 0x421 0x7fff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d1_0 : List (List Nat) := [[w155,w178],[w161,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l1_0 : LevelN true n53_T 1 n53_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 0) rfl rfl (by decide +kernel)
def n53_d1 : List (List Nat) := n53_d1_0
theorem n53_l1 : LevelN true n53_T 1 n53_d1 := n53_l1_0
def n53_x1 := toC16 n53_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len1 : 2 = n53_d1.length := by decide +kernel
def n53_d2_0 : List (List Nat) := [[w155,w185,w249],[w71,w155,w185],[w155,w173,w185],[w22,w155,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l2_0 : LevelN true n53_T 2 n53_d2_0 :=
  levelStep_fast (nl := 2) (nx := n53_x1) (hintWords 2 64 [2]) n53_cfg n53_l1 n53_len1 rfl (by decide +kernel)
def n53_d2 : List (List Nat) := n53_d2_0
theorem n53_l2 : LevelN true n53_T 2 n53_d2 := n53_l2_0
def n53_x2 := toC16 n53_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len2 : 4 = n53_d2.length := by decide +kernel
def n53_d3_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 4) (nx := n53_x2) (hintWords 4 32 [0xe4]) n53_cfg n53_l2 n53_len2 rfl (by decide +kernel)
def n53_d3 : List (List Nat) := n53_d3_0
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := n53_l3_0
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 1 = n53_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 4 :=
  lowSearch n53_B n53_l3 (by decide +kernel)

def n57_T : Nat := 0x7262726272627262
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n57_B n23_B n23_L (by decide +kernel)
def n57_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,5,6,9,12,13,14],[0,2,3,4,7,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,32,64,0x200,0x1000,0x2000,0x4000]
def n57_QM : List Nat := [1,4,8,16,0x80,0x100,0x400,0x800,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n59_T : Nat := 0x2c2c2c2c2c2c2c2c
def n59_R : List Nat := [0,1,2]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,8,32]
def n59_QM : List Nat := [1,2,16,64,0x80]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 31 3 5 32 0x421 0x7fff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d1_0 : List (List Nat) := [[w185,w204],[w198,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l1_0 : LevelN true n59_T 1 n59_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 0) rfl rfl (by decide +kernel)
def n59_d1 : List (List Nat) := n59_d1_0
theorem n59_l1 : LevelN true n59_T 1 n59_d1 := n59_l1_0
def n59_x1 := toC16 n59_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len1 : 2 = n59_d1.length := by decide +kernel
def n59_d2_0 : List (List Nat) := [[w185,w218,w227],[w32,w185,w227],[w128,w185,w227],[w71,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l2_0 : LevelN true n59_T 2 n59_d2_0 :=
  levelStep_fast (nl := 2) (nx := n59_x1) (hintWords 2 64 [2]) n59_cfg n59_l1 n59_len1 rfl (by decide +kernel)
def n59_d2 : List (List Nat) := n59_d2_0
theorem n59_l2 : LevelN true n59_T 2 n59_d2 := n59_l2_0
def n59_x2 := toC16 n59_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len2 : 4 = n59_d2.length := by decide +kernel
def n59_d3_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 4) (nx := n59_x2) (hintWords 4 32 [0xe4]) n59_cfg n59_l2 n59_len2 rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)

def n60_T : Nat := 0x2f2c2f2c2f2c2f2c
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n60_B n23_B n23_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[2,3,5,8,9,10,11,13],[0,1,4,6,7,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [4,8,32,0x100,0x200,0x400,0x800,0x2000]
def n60_QM : List Nat := [1,2,16,64,0x80,0x1000,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n61_T : Nat := 0x6464646464646464
def n61_R : List Nat := [0,1,2]
def n61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
def n61_Z : List SliceD := []
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by simp [n61_Z]
def n61_C : List (Nat × List (Nat × Nat × Nat)) := []
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [4,32,64]
def n61_QM : List Nat := [1,2,8,16,0x80]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 0 0 31 3 5 32 0x421 0x7fff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d1_0 : List (List Nat) := [[w155,w189],[w143,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l1_0 : LevelN true n61_T 1 n61_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n61_cfg (LevelN_nil true n61_T 0) rfl rfl (by decide +kernel)
def n61_d1 : List (List Nat) := n61_d1_0
theorem n61_l1 : LevelN true n61_T 1 n61_d1 := n61_l1_0
def n61_x1 := toC16 n61_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len1 : 2 = n61_d1.length := by decide +kernel
def n61_d2_0 : List (List Nat) := [[w128,w155,w185],[w15,w155,w185],[w155,w185,w256],[w43,w155,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l2_0 : LevelN true n61_T 2 n61_d2_0 :=
  levelStep_fast (nl := 2) (nx := n61_x1) (hintWords 2 64 [2]) n61_cfg n61_l1 n61_len1 rfl (by decide +kernel)
def n61_d2 : List (List Nat) := n61_d2_0
theorem n61_l2 : LevelN true n61_T 2 n61_d2 := n61_l2_0
def n61_x2 := toC16 n61_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len2 : 4 = n61_d2.length := by decide +kernel
def n61_d3_0 : List (List Nat) := [[w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 4) (nx := n61_x2) (hintWords 4 32 [0xe4]) n61_cfg n61_l2 n61_len2 rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 1 = n61_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 4 :=
  lowSearch n61_B n61_l3 (by decide +kernel)

def n64_T : Nat := 0x7764776477647764
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n64_B n23_B n23_L (by decide +kernel)
def n64_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n64_s0
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[2,5,6,8,9,10,12,13,14],[0,1,3,4,7,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n64_QM : List Nat := [1,2,8,16,0x80,0x800,0x8000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 3 3 127 9 7 128 0x102040810204081 0x7fffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d4_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x900]) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 1 = n64_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 5 :=
  lowSearch n64_B n64_l4 (by decide +kernel)

def n67_T : Nat := 0x642c642c642c642c
def n67_R : List Nat := [0,1,2,3]
def n67_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n67_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s1 : SliceProp true n67_R n67_T (0xcccc,3,[0,2,3],true) :=
  mkSlice (w := 2) n67_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s2 : SliceProp true n67_R n67_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n67_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s3 : SliceProp true n67_R n67_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n67_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s4 : SliceProp true n67_R n67_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n67_B n61_B n61_L (by decide +kernel)
def n67_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n67_s0
  · exact n67_s1
  · exact n67_s2
  · exact n67_s3
  · exact n67_s4
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(2,[]),(3,[]),(4,[]),(1,[]),(3,[(2,0,1)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(3,[(0,0,2)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(2,[(0,1,2)]),(2,[(2,1,2)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[[]],[2,3,5,10,13,14],[0,1,4,6,7,8,9,11,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [4,8,32,0x400,0x2000,0x4000]
def n67_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d3_0 : List (List Nat) := [[w155,w185,w210,w227],[w132,w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l3_0 : LevelN true n67_T 3 n67_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n67_cfg (LevelN_nil true n67_T 2) rfl rfl (by decide +kernel)
def n67_d3 : List (List Nat) := n67_d3_0
theorem n67_l3 : LevelN true n67_T 3 n67_d3 := n67_l3_0
def n67_x3 := toC16 n67_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len3 : 2 = n67_d3.length := by decide +kernel
def n67_d4_0 : List (List Nat) := [[w113,w155,w185,w227,w259],[w101,w155,w185,w227,w259],[w115,w128,w185,w227,w259],[w115,w155,w180,w185,w227],[w5,w115,w155,w185,w227],[w155,w185,w194,w227,w259],[w69,w155,w185,w227,w259],[w128,w155,w185,w227,w272],[w91,w128,w155,w185,w227],[w128,w155,w173,w185,w259],[w128,w155,w180,w185,w227],[w5,w128,w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_0 : LevelN true n67_T 4 n67_d4_0 :=
  levelStep_fast (nl := 2) (nx := n67_x3) (hintWords 32 12 [0x2c08f1250520c85]) n67_cfg n67_l3 n67_len3 rfl (by decide +kernel)
def n67_d4_1 : List (List Nat) := [[w40,w155,w185,w227,w259],[w155,w173,w180,w185,w227],[w5,w155,w173,w185,w227],[w123,w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_1 : LevelN true n67_T 4 n67_d4_1 :=
  levelStep_fast (nl := 2) (nx := n67_x3) (hintWords 2 64 []) n67_cfg n67_l3 n67_len3 rfl (by decide +kernel)
def n67_d4 : List (List Nat) := (n67_d4_0 ++ n67_d4_1)
theorem n67_l4 : LevelN true n67_T 4 n67_d4 := (LevelN_append n67_l4_0 n67_l4_1)
def n67_x4 := toC16 n67_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len4 : 16 = n67_d4.length := by decide +kernel
def n67_d5_0 : List (List Nat) := [[w115,w155,w185,w227,w259],[w32,w155,w185,w227,w259],[w128,w155,w185,w227,w259],[w155,w173,w185,w227,w259],[w43,w155,w185,w227,w259],[w155,w180,w185,w227],[w5,w155,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l5_0 : LevelN true n67_T 5 n67_d5_0 :=
  levelStep_fast (nl := 16) (nx := n67_x4) (hintWords 32 12 [0x214a480c6f10846,0x108469c85111842,0x210c5294c4a0c66,0x33c433184710846,0x212e5296c410aa6,0xd64781284310851,0x198631e05b13d63,0x11bbc30c63214a4,0x314a53106618fc2,0x11833186319884,0x2100d0640604804,0x299ade108d23485,0x2b9c521085284a1,0x339dd0b83a09833]) n67_cfg n67_l4 n67_len4 rfl (by decide +kernel)
def n67_d5 : List (List Nat) := n67_d5_0
theorem n67_l5 : LevelN true n67_T 5 n67_d5 := n67_l5_0
def n67_x5 := toC16 n67_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len5 : 7 = n67_d5.length := by decide +kernel
def n67_d6_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l6_0 : LevelN true n67_T 6 n67_d6_0 :=
  levelStep_fast (nl := 7) (nx := n67_x5) (hintWords 32 12 [0x1144410c511404f,0x190952968498c72,0x65]) n67_cfg n67_l5 n67_len5 rfl (by decide +kernel)
def n67_d6 : List (List Nat) := n67_d6_0
theorem n67_l6 : LevelN true n67_T 6 n67_d6 := n67_l6_0
def n67_x6 := toC16 n67_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len6 : 1 = n67_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 7 :=
  lowSearch n67_B n67_l6 (by decide +kernel)

def n70_T : Nat := 0x88d088d088d088d0
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n70_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s1 : SliceProp true n70_R n70_T (0xf0f0,3,[0,1,3],true) :=
  mkSlice (w := 4) n70_B n21_B n21_L (by decide +kernel)
def n70_Z : List SliceD := [(0xcccc,3,[0,2,3],false),(0xf0f0,3,[0,1,3],true)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n70_s0
  · exact n70_s1
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[[]],[4,6,7,11,15],[0,1,2,3,5,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [16,64,0x80,0x800,0x8000]
def n70_QM : List Nat := [1,2,4,8,32,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w115,w155,w227,w259],[w6,w155,w185,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 2) rfl rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 2 = n70_d3.length := by decide +kernel
def n70_d4_0 : List (List Nat) := [[w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l4_0 : LevelN true n70_T 4 n70_d4_0 :=
  levelStep_fast (nl := 2) (nx := n70_x3) (hintWords 4 32 [0xd2]) n70_cfg n70_l3 n70_len3 rfl (by decide +kernel)
def n70_d4 : List (List Nat) := n70_d4_0
theorem n70_l4 : LevelN true n70_T 4 n70_d4 := n70_l4_0
def n70_x4 := toC16 n70_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len4 : 1 = n70_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 5 :=
  lowSearch n70_B n70_l4 (by decide +kernel)

def n73_T : Nat := 0x772f642c772f642c
def n73_R : List Nat := [0,1,2,3,4]
def n73_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n73_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n73_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xcccc,3,[0,2,3],true) :=
  mkSlice (w := 2) n73_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n73_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s4 : SliceProp true n73_R n73_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n73_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s5 : SliceProp true n73_R n73_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n73_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s6 : SliceProp true n73_R n73_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n73_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s7 : SliceProp true n73_R n73_T (0xffff,7,[0,1,2,3],false) :=
  mkSlice (w := 0) n73_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s8 : SliceProp true n73_R n73_T (0xffff0000,5,[0,1,2,3],true) :=
  mkSlice (w := 16) n73_B n70_B n70_L (by decide +kernel)
def n73_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccc,3,[0,2,3],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,7,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],true)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
  · exact n73_s4
  · exact n73_s5
  · exact n73_s6
  · exact n73_s7
  · exact n73_s8
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(7,[(0,0,1)]),(7,[(1,0,1)]),(7,[(2,0,1)]),(7,[(3,0,1)]),(7,[(0,0,2)]),(7,[(1,0,2)]),(7,[(2,0,2)]),(7,[(3,0,2)]),(7,[(0,0,3)]),(7,[(1,0,3)]),(7,[(2,0,3)]),(7,[(3,0,3)]),(7,[(0,1,2)]),(7,[(1,1,2)]),(7,[(2,1,2)]),(7,[(3,1,2)]),(7,[(0,1,3)]),(7,[(1,1,3)]),(7,[(2,1,3)]),(7,[(3,1,3)]),(7,[(0,2,3)]),(7,[(1,2,3)]),(7,[(2,2,3)]),(7,[(3,2,3)]),(7,[(0,0,1),(1,0,1)]),(7,[(2,0,1),(1,3,4)]),(7,[(2,0,1),(2,3,4)]),(7,[(2,0,1),(3,0,1)]),(0,[]),(2,[]),(5,[(2,0,1)]),(1,[]),(7,[(2,0,1),(0,0,1)]),(5,[(2,0,1),(1,1,3)]),(7,[(0,1,2),(2,0,4)]),(7,[(0,0,2),(2,1,4)]),(7,[(0,0,1),(2,2,4)]),(5,[]),(6,[]),(7,[(0,0,2),(0,1,4)]),(8,[]),(4,[]),(7,[(0,0,1),(1,2,4)]),(7,[(1,1,2),(0,0,4)]),(7,[(0,0,1),(3,0,2)]),(7,[(0,0,2),(3,1,4)]),(7,[(3,1,2),(2,0,4)]),(7,[(0,1,2),(3,0,4)]),(7,[(3,0,2),(2,1,4)]),(3,[]),(7,[(0,0,1),(2,3,4)]),(7,[(0,0,1),(1,3,4)]),(5,[(1,1,3),(2,0,1)]),(0,[(1,0,3)]),(7,[(0,0,1),(0,0,2)]),(7,[(3,0,2),(0,0,1)]),(7,[(0,0,1),(3,2,4)]),(7,[(1,0,1),(3,0,1)]),(5,[(1,0,1)]),(7,[(1,0,1),(0,0,1)]),(7,[(0,0,1),(2,0,1)]),(8,[(0,0,1)]),(4,[(1,0,2)]),(7,[(0,0,2),(1,3,4)]),(7,[(0,0,2),(2,3,4)]),(7,[(0,0,2),(3,0,1)]),(5,[(0,0,2)]),(7,[(0,0,2),(0,0,1)]),(4,[(3,0,2)]),(4,[(1,0,3)]),(7,[(2,0,1),(3,2,4)]),(0,[(3,0,3)]),(7,[(3,0,2),(3,0,1)]),(5,[(3,0,2)]),(7,[(0,0,3),(0,1,4)]),(7,[(1,1,3),(0,0,4)]),(7,[(0,0,1),(3,3,4)]),(7,[(0,0,3),(3,1,4)]),(7,[(0,0,3),(2,0,1)]),(7,[(3,1,3),(2,0,4)]),(7,[(2,0,1),(3,3,4)]),(7,[(1,1,2),(3,0,4)]),(7,[(1,1,2),(0,3,4)]),(7,[(1,1,2),(3,3,4)]),(4,[(1,1,3)]),(5,[(1,1,3)]),(6,[(1,1,3)]),(7,[(0,1,3),(3,0,1)]),(7,[(2,1,3),(3,0,1)]),(7,[(3,0,1),(2,0,1)]),(7,[(0,1,3),(2,0,1)]),(7,[(0,0,1),(2,1,3)]),(7,[(0,0,1),(0,1,3)]),(7,[(2,1,3),(2,0,1)]),(7,[(1,2,3),(3,0,4)]),(7,[(1,2,3),(0,0,4)]),(7,[(1,0,1),(3,0,3)]),(7,[(0,0,3),(1,0,1)]),(3,[(0,0,2)]),(0,[(1,1,2)]),(0,[(0,0,2)]),(7,[(2,1,3),(1,0,4)]),(0,[(0,0,2),(1,1,4)]),(7,[(2,1,3),(2,0,4)]),(0,[(2,0,2)]),(7,[(0,0,2),(1,1,4)]),(7,[(0,1,2),(1,0,4)]),(7,[(1,0,1),(0,2,4)]),(7,[(1,0,1),(2,2,4)]),(8,[(1,2,3)]),(0,[(3,1,2)]),(7,[(2,0,1),(2,2,4)]),(7,[(2,0,1),(1,2,4)]),(7,[(3,0,2),(1,1,4)]),(7,[(2,0,1),(3,0,3)]),(7,[(2,0,1),(0,1,3)]),(7,[(2,0,1),(2,1,3)]),(7,[(3,0,1),(1,0,1)]),(7,[(2,1,2),(2,0,4)]),(8,[(2,0,1)]),(7,[(2,0,1),(0,0,3)]),(7,[(0,1,3),(2,0,4)]),(7,[(3,0,3),(1,0,1)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(7,[(0,1,3),(0,0,1)]),(7,[(2,1,3),(0,0,1)]),(5,[(1,2,3)]),(7,[(3,1,2),(1,0,4)]),(7,[(3,0,1),(2,2,4)]),(7,[(3,0,1),(3,0,2)]),(7,[(3,0,1),(0,0,2)]),(8,[(2,2,3)]),(6,[(0,0,2),(1,3,4)]),(7,[(0,0,2),(1,2,3)]),(7,[(0,0,2),(3,0,3)]),(6,[(0,0,2)]),(0,[(1,1,2),(1,1,3)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,1,3)]),(7,[(0,0,2),(2,2,3)]),(5,[(3,2,3)]),(7,[(0,0,2),(0,3,4)]),(7,[(0,0,2),(3,3,4)]),(7,[(0,0,3),(3,2,4)]),(7,[(0,0,3),(3,0,2)]),(7,[(0,0,3),(0,0,2)]),(7,[(0,0,2),(0,0,3)]),(7,[(3,2,3),(2,0,4)]),(7,[(2,0,2),(3,3,4)]),(7,[(3,0,3),(3,0,2)]),(7,[(3,0,3),(0,0,2)]),(7,[(0,1,3),(1,2,4)]),(7,[(3,0,3),(2,2,4)]),(7,[(1,2,3),(2,0,2)]),(7,[(1,2,3),(0,0,2)]),(7,[(2,2,3),(2,0,2)]),(7,[(2,2,3),(0,0,2)]),(7,[(1,0,2),(2,1,4)]),(7,[(1,0,2),(0,1,4)]),(7,[(1,0,2),(1,1,4)]),(7,[(1,0,2),(3,1,4)]),(7,[(0,1,3),(2,2,4)]),(7,[(1,0,2),(3,3,4)]),(7,[(1,0,2),(0,3,4)]),(7,[(2,0,2),(1,1,4)]),(7,[(1,0,1),(3,2,4)]),(7,[(3,0,1),(1,2,4)]),(7,[(2,0,2),(2,1,4)]),(7,[(2,2,3),(2,0,4)]),(7,[(0,2,3),(2,0,4)]),(6,[(2,0,2)]),(4,[(1,1,3),(0,2,4)]),(7,[(2,0,2),(1,2,3)]),(7,[(2,0,2),(2,2,3)]),(7,[(2,1,2),(1,0,4)]),(7,[(3,0,2),(3,0,3)]),(7,[(3,0,2),(0,0,3)]),(7,[(0,0,3),(1,1,4)]),(7,[(1,0,1),(0,3,4)]),(7,[(3,0,3),(3,1,4)]),(7,[(3,0,3),(0,1,4)]),(7,[(3,0,1),(2,3,4)]),(7,[(0,0,3),(2,1,4)]),(7,[(3,0,3),(0,2,4)]),(7,[(3,0,2),(2,3,4)]),(7,[(0,0,3),(2,2,4)]),(7,[(0,0,3),(0,2,3)]),(7,[(0,0,3),(2,2,3)]),(7,[(2,2,3),(2,0,3)]),(7,[(2,2,3),(0,0,3)]),(7,[(0,1,3),(3,0,3)]),(7,[(1,0,3),(2,1,3)]),(7,[(1,0,3),(0,1,3)]),(7,[(0,1,3),(1,0,3)]),(7,[(0,1,3),(1,0,4)]),(7,[(1,0,3),(2,1,4)]),(7,[(1,0,3),(0,1,4)]),(7,[(3,1,3),(1,0,4)]),(7,[(1,0,1),(1,3,4)]),(7,[(1,0,3),(3,1,4)]),(7,[(1,0,3),(1,2,3)]),(7,[(3,2,3),(3,0,3)]),(7,[(3,2,3),(1,0,3)]),(7,[(0,2,3),(1,0,4)]),(7,[(1,0,3),(0,2,4)]),(7,[(3,0,2),(3,3,4)]),(7,[(2,0,3),(1,1,4)]),(7,[(1,0,1),(3,3,4)]),(7,[(3,0,1),(1,3,4)]),(7,[(2,0,3),(2,1,4)]),(7,[(2,0,3),(2,2,4)]),(7,[(3,0,2),(1,3,4)]),(6,[(1,1,2),(0,0,4)]),(7,[(0,2,3),(0,0,3)]),(7,[(2,0,3),(0,2,3)]),(7,[(2,0,3),(2,2,3)]),(7,[(1,1,3),(3,0,4)]),(7,[(3,0,3),(1,1,4)]),(7,[(3,0,3),(2,1,4)]),(7,[(3,0,3),(1,2,4)]),(7,[(2,2,3),(1,0,4)]),(5,[(3,1,3)]),(7,[(3,0,3),(0,1,3)]),(7,[(3,0,3),(2,1,3)]),(7,[(2,1,3),(1,0,3)]),(7,[(2,1,3),(3,0,3)]),(7,[(1,2,3),(1,0,3)]),(7,[(3,0,3),(1,2,3)]),(7,[(3,0,3),(3,2,3)]),(7,[(0,1,2),(1,1,2)]),(7,[(3,1,2),(2,1,2)]),(7,[(3,1,2),(0,1,2)]),(7,[(0,1,2),(2,3,4)]),(7,[(0,1,2),(1,3,4)]),(7,[(1,1,2),(2,1,2)]),(7,[(1,1,2),(0,1,2)]),(7,[(0,1,2),(3,1,2)]),(7,[(0,1,3),(2,1,2)]),(7,[(2,1,3),(2,1,2)]),(6,[(1,1,2),(1,1,3)]),(7,[(1,1,2),(1,2,3)]),(7,[(1,1,2),(2,2,3)]),(7,[(2,2,3),(3,1,2)]),(7,[(2,2,3),(1,1,2)]),(7,[(2,1,2),(1,1,2)]),(7,[(2,1,2),(3,1,2)]),(7,[(0,1,3),(0,1,2)]),(7,[(2,1,3),(0,1,2)]),(7,[(3,1,2),(2,3,4)]),(7,[(3,1,2),(1,2,3)]),(7,[(3,1,2),(1,3,4)]),(6,[(1,1,3),(1,1,2)]),(7,[(1,2,3),(1,1,2)]),(7,[(1,2,3),(3,1,2)]),(7,[(3,1,2),(2,2,3)]),(7,[(0,1,2),(3,3,4)]),(7,[(2,2,3),(2,1,4)]),(7,[(0,1,2),(0,3,4)]),(7,[(3,1,3),(0,2,4)]),(7,[(1,1,3),(2,1,3)]),(7,[(1,1,3),(0,1,3)]),(7,[(0,1,3),(3,1,3)]),(7,[(0,1,3),(1,1,3)]),(7,[(2,2,3),(2,1,3)]),(7,[(2,1,3),(0,1,3)]),(7,[(0,1,3),(0,2,3)]),(7,[(0,1,3),(2,2,3)]),(7,[(2,2,3),(0,1,3)]),(7,[(0,2,3),(1,1,4)]),(7,[(1,1,3),(0,2,4)]),(7,[(3,1,2),(3,3,4)]),(7,[(0,2,3),(2,1,4)]),(7,[(2,1,3),(2,2,4)]),(7,[(3,1,3),(0,1,3)]),(7,[(3,1,3),(2,1,3)]),(7,[(2,1,3),(1,1,3)]),(7,[(2,1,3),(3,1,3)]),(7,[(0,2,3),(0,1,3)]),(7,[(0,2,3),(2,1,3)]),(7,[(2,1,3),(0,2,3)]),(7,[(2,1,3),(2,2,3)]),(7,[(2,2,3),(1,1,4)]),(7,[(3,1,3),(2,2,4)]),(4,[(3,1,3)]),(7,[(1,2,3),(2,1,4)]),(7,[(1,2,3),(0,1,4)]),(7,[(0,1,3),(1,1,2)]),(7,[(0,1,3),(3,1,2)]),(7,[(2,1,3),(1,1,2)]),(7,[(2,0,2),(2,3,4)]),(7,[(3,1,3),(3,2,4)]),(7,[(0,1,3),(3,2,4)]),(7,[(2,1,2),(2,3,4)]),(7,[(0,0,3),(1,2,4)]),(7,[(1,1,2),(1,3,4)]),(7,[(3,1,3),(1,2,4)]),(7,[(1,2,3),(3,1,4)]),(7,[(2,0,2),(1,3,4)]),(7,[(2,1,2),(1,3,4)]),(4,[(2,2,3)]),(7,[(2,0,3),(1,2,4)]),(7,[(3,2,3),(1,1,4)]),(7,[(1,1,3),(3,2,4)]),(7,[(2,1,3),(1,2,4)]),(7,[(3,2,3),(2,1,4)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[]],[2,3,5,10,13,14,16,17,18,19,21,24,25,26,28,30],[0,1,4,6,7,8,9,11,12,15,20,22,23,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [4,8,32,0x400,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x200000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n73_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x800,0x1000,0x8000,0x100000,0x400000,0x800000,0x8000000,0x80000000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 307 307 32767 16 15 32768 0x200040008001000200040008001000200040008001000200040008001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d1_0 : List (List Nat) := [[w115,w274],[w141,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l1_0 : LevelN true n73_T 1 n73_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 0) rfl rfl (by decide +kernel)
def n73_d1 : List (List Nat) := n73_d1_0
theorem n73_l1 : LevelN true n73_T 1 n73_d1 := n73_l1_0
def n73_x1 := toC16 n73_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len1 : 2 = n73_d1.length := by decide +kernel
def n73_d2_0 : List (List Nat) := [[w115,w128,w261],[w27,w115,w271],[w6,w141,w302],[w5,w143,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l2_0 : LevelN true n73_T 2 n73_d2_0 :=
  levelStep_fast (nl := 2) (nx := n73_x1) (hintWords 512 7 [0x4d26933]) n73_cfg n73_l1 n73_len1 rfl (by decide +kernel)
def n73_d2 : List (List Nat) := n73_d2_0
theorem n73_l2 : LevelN true n73_T 2 n73_d2 := n73_l2_0
def n73_x2 := toC16 n73_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len2 : 4 = n73_d2.length := by decide +kernel
def n73_d3_0 : List (List Nat) := [[w8,w115,w128,w302],[w115,w155,w227,w261],[w115,w227,w272,w303],[w108,w128,w259,w302],[w115,w128,w259,w264],[w27,w115,w128,w258],[w115,w227,w271,w302],[w115,w277,w282,w302],[w4,w7,w115,w302],[w155,w200,w227,w302],[w32,w157,w227,w302],[w32,w146,w227,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 4) (nx := n73_x2) (hintWords 512 7 [0x359a4d26733]) n73_cfg n73_l2 n73_len2 rfl (by decide +kernel)
def n73_d3_1 : List (List Nat) := [[w79,w202,w227,w302],[w128,w146,w185,w264],[w27,w155,w185,w271],[w134,w153,w185,w302],[w134,w155,w184,w302],[w53,w134,w153,w185],[w134,w150,w185,w297],[w92,w134,w150,w185],[w134,w150,w185,w302],[w53,w134,w150,w185],[w141,w227,w259,w302],[w5,w6,w143,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_1 : LevelN true n73_T 3 n73_d3_1 :=
  levelStep_fast (nl := 4) (nx := n73_x2) (hintWords 512 7 [0x9b4d66b34]) n73_cfg n73_l2 n73_len2 rfl (by decide +kernel)
def n73_d3_2 : List (List Nat) := [[w143,w185,w259,w264],[w6,w143,w203,w259],[w43,w155,w180,w264],[w7,w150,w185,w302],[w7,w153,w185,w302],[w7,w155,w184,w302],[w7,w152,w185,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_2 : LevelN true n73_T 3 n73_d3_2 :=
  levelStep_fast (nl := 4) (nx := n73_x2) (hintWords 512 7 [0x2b5fb36]) n73_cfg n73_l2 n73_len2 rfl (by decide +kernel)
def n73_d3 : List (List Nat) := (n73_d3_0 ++ (n73_d3_1 ++ n73_d3_2))
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := (LevelN_append n73_l3_0 (LevelN_append n73_l3_1 n73_l3_2))
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 31 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w155,w185,w227,w265,w294],[w115,w155,w227,w265,w302],[w155,w185,w199,w227,w294],[w115,w155,w199,w227,w302],[w115,w194,w227,w259,w302],[w143,w185,w227,w259,w294],[w155,w185,w227,w239,w294],[w8,w155,w185,w227,w294],[w115,w128,w241,w259,w302],[w8,w115,w128,w185,w284],[w115,w143,w227,w259,w302],[w115,w155,w227,w239,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x26733]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_1 : List (List Nat) := [[w8,w115,w155,w227,w302],[w109,w155,w185,w227,w239],[w8,w109,w155,w185,w227],[w101,w115,w128,w259,w302],[w101,w153,w185,w259,w284],[w155,w185,w227,w272,w294],[w91,w155,w185,w227,w294],[w155,w185,w227,w250,w294],[w11,w155,w185,w227,w294],[w153,w185,w227,w259,w294],[w155,w185,w227,w259,w263],[w115,w155,w227,w272,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_1 : LevelN true n73_T 4 n73_d4_1 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x26734]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_2 : List (List Nat) := [[w91,w115,w155,w227,w302],[w99,w115,w155,w227,w259],[w115,w211,w227,w272,w284],[w115,w128,w227,w259,w303],[w115,w128,w227,w259,w292],[w115,w185,w227,w272,w296],[w115,w128,w227,w272,w302],[w91,w115,w128,w227,w302],[w111,w115,w128,w227,w259],[w99,w115,w128,w227,w259],[w115,w128,w259,w283,w302],[w6,w115,w128,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_2 : LevelN true n73_T 4 n73_d4_2 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x26f369acd66b35]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_3 : List (List Nat) := [[w115,w128,w226,w259,w302],[w27,w115,w128,w259,w302],[w115,w128,w227,w258,w302],[w12,w115,w128,w227,w302],[w108,w128,w185,w259,w284],[w115,w196,w227,w259,w302],[w71,w115,w227,w258,w302],[w12,w71,w115,w227,w302],[w115,w155,w227,w250,w302],[w11,w115,w155,w227,w302],[w111,w115,w155,w227,w258],[w12,w111,w115,w155,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_3 : LevelN true n73_T 4 n73_d4_3 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x3c489b4e27338]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_4 : List (List Nat) := [[w155,w227,w240,w259,w302],[w108,w155,w227,w259,w302],[w115,w153,w227,w259,w302],[w115,w155,w227,w259,w264],[w115,w131,w227,w259,w302],[w115,w129,w227,w259,w302],[w27,w115,w155,w227,w258],[w4,w115,w227,w259,w302],[w115,w155,w259,w282,w302],[w7,w115,w155,w259,w302],[w12,w115,w155,w227,w258],[w115,w227,w258,w277,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_4 : LevelN true n73_T 4 n73_d4_4 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x13a1ace26f36]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_5 : List (List Nat) := [[w4,w115,w227,w258,w302],[w115,w155,w258,w282,w302],[w7,w115,w155,w258,w302],[w110,w155,w185,w227,w259],[w155,w194,w199,w227,w302],[w155,w199,w227,w265,w302],[w155,w185,w257,w265,w284],[w30,w155,w185,w265,w284],[w32,w146,w227,w265,w302],[w32,w79,w227,w265,w302],[w32,w150,w227,w259,w302],[w32,w150,w227,w265,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_5 : LevelN true n73_T 4 n73_d4_5 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x88441f1acee753b]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_6 : List (List Nat) := [[w155,w185,w227,w265,w296],[w155,w185,w227,w265,w300],[w155,w185,w227,w265,w288],[w32,w155,w257,w259,w302],[w30,w32,w155,w259,w302],[w32,w155,w199,w257,w302],[w30,w32,w155,w199,w302],[w155,w185,w199,w227,w296],[w155,w185,w199,w227,w300],[w155,w173,w199,w227,w302],[w155,w185,w199,w227,w288],[w155,w185,w200,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_6 : LevelN true n73_T 4 n73_d4_6 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x13c110884422]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_7 : List (List Nat) := [[w32,w155,w227,w272,w302],[w112,w155,w185,w227,w284],[w32,w91,w155,w227,w302],[w32,w99,w155,w227,w259],[w32,w84,w227,w259,w302],[w6,w32,w146,w227,w302],[w12,w32,w146,w227,w302],[w32,w157,w185,w227,w284],[w32,w106,w227,w259,w302],[w32,w158,w227,w259,w302],[w32,w79,w227,w283,w302],[w12,w32,w79,w227,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_7 : LevelN true n73_T 4 n73_d4_7 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x88453d9f4f4453c,0x27b3f]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_8 : List (List Nat) := [[w79,w185,w202,w227,w284],[w32,w155,w255,w259,w302],[w32,w45,w155,w259,w302],[w27,w32,w83,w227,w259],[w155,w227,w230,w259,w302],[w155,w202,w227,w259,w302],[w32,w153,w227,w259,w302],[w32,w148,w227,w259,w302],[w32,w155,w227,w259,w264],[w27,w32,w155,w227,w258],[w32,w155,w259,w282,w302],[w7,w32,w155,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_8 : LevelN true n73_T 4 n73_d4_8 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x44229f4fc453f]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_9 : List (List Nat) := [[w12,w32,w155,w227,w258],[w32,w155,w258,w282,w302],[w7,w32,w155,w258,w302],[w32,w147,w227,w259,w302],[w12,w32,w159,w227,w302],[w12,w32,w147,w227,w302],[w143,w185,w227,w259,w289],[w155,w185,w227,w250,w289],[w11,w155,w185,w227,w289],[w153,w185,w227,w259,w289],[w155,w185,w227,w259,w262],[w91,w185,w207,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_9 : LevelN true n73_T 4 n73_d4_9 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 64 10 [0x8a2]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_10 : List (List Nat) := [[w64,w185,w227,w272,w296],[w155,w172,w185,w227,w259],[w155,w185,w227,w272,w303],[w91,w155,w185,w227,w303],[w6,w146,w185,w211,w284],[w119,w211,w227,w259,w284],[w144,w185,w227,w259,w284],[w155,w185,w227,w272,w292],[w91,w155,w185,w227,w292],[w55,w69,w155,w227,w259],[w79,w185,w227,w272,w296],[w79,w96,w185,w227,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_10 : LevelN true n73_T 4 n73_d4_10 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x135]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_11 : List (List Nat) := [[w153,w185,w227,w272,w296],[w55,w155,w185,w227,w272],[w96,w153,w185,w227,w272],[w99,w155,w185,w227,w272],[w155,w185,w227,w270,w302],[w91,w155,w185,w283,w296],[w91,w96,w155,w185,w283],[w55,w91,w155,w185,w227],[w91,w99,w155,w185,w227],[w136,w155,w185,w227,w302],[w6,w146,w155,w185,w296],[w58,w155,w185,w227,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_11 : LevelN true n73_T 4 n73_d4_11 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 256 8 [0x8b8a]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_12 : List (List Nat) := [[w6,w155,w180,w185,w296],[w150,w185,w227,w259,w296],[w155,w185,w227,w259,w267],[w118,w185,w227,w259,w296],[w55,w155,w185,w259,w283],[w6,w55,w155,w185,w259],[w6,w66,w128,w185,w284],[w6,w128,w146,w185,w302],[w6,w53,w128,w146,w185],[w119,w128,w227,w259,w302],[w79,w132,w185,w227,w284],[w6,w155,w185,w210,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_12 : LevelN true n73_T 4 n73_d4_12 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0xaa8086]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_13 : List (List Nat) := [[w98,w155,w185,w227,w259],[w97,w155,w185,w227,w259],[w99,w155,w185,w227,w258],[w12,w99,w155,w185,w227],[w90,w99,w155,w185,w227],[w1,w99,w155,w185,w227],[w27,w83,w128,w185,w259],[w128,w155,w185,w259,w264],[w27,w128,w155,w185,w258],[w155,w185,w227,w271,w302],[w137,w155,w185,w227,w302],[w155,w178,w227,w258,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_13 : LevelN true n73_T 4 n73_d4_13 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x283399c5068137]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_14 : List (List Nat) := [[w12,w155,w178,w227,w302],[w13,w155,w185,w227,w302],[w155,w185,w227,w260,w302],[w10,w155,w185,w227,w302],[w155,w185,w227,w243,w302],[w15,w155,w185,w259,w264],[w77,w185,w227,w259,w284],[w146,w198,w227,w259,w302],[w155,w198,w227,w259,w301],[w124,w155,w227,w258,w302],[w12,w124,w155,w227,w302],[w155,w163,w185,w227,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_14 : LevelN true n73_T 4 n73_d4_14 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 2 64 []) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_15 : List (List Nat) := [[w75,w143,w185,w259,w284],[w6,w143,w146,w185,w284],[w43,w155,w157,w185,w284],[w155,w157,w185,w227,w302],[w146,w155,w185,w227,w264],[w53,w155,w157,w185,w227],[w0,w155,w157,w185,w284],[w50,w155,w227,w259,w288],[w155,w185,w255,w278,w302],[w53,w155,w185,w255,w278],[w155,w183,w227,w258,w302],[w155,w185,w224,w227,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_15 : LevelN true n73_T 4 n73_d4_15 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x5027d3d]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_16 : List (List Nat) := [[w155,w185,w278,w282,w302],[w53,w155,w185,w224,w227],[w3,w7,w155,w185,w302],[w12,w119,w155,w227,w302],[w12,w155,w185,w237,w302],[w134,w143,w185,w259,w284],[w134,w155,w185,w259,w288],[w134,w150,w185,w227,w284],[w93,w155,w185,w227,w259],[w134,w155,w185,w283,w302],[w134,w153,w185,w284],[w134,w155,w184,w185,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_16 : LevelN true n73_T 4 n73_d4_16 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x50e89423198e8742]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_17 : List (List Nat) := [[w53,w134,w155,w185,w283],[w134,w155,w185,w259,w304],[w134,w155,w185,w259,w291],[w5,w134,w155,w185,w297],[w56,w134,w155,w185,w259],[w134,w135,w155,w185,w284],[w134,w150,w185,w284],[w5,w92,w134,w155,w185],[w5,w134,w155,w185,w302],[w5,w53,w134,w155,w185],[w93,w134,w155,w185,w259],[w12,w134,w155,w185,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_17 : LevelN true n73_T 4 n73_d4_17 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x51a9147a35168b44,0xa4159bf47]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_18 : List (List Nat) := [[w79,w150,w185,w227,w302],[w53,w79,w150,w185,w227],[w79,w153,w185,w227,w302],[w79,w155,w184,w227,w302],[w53,w79,w153,w185,w227],[w155,w227,w233,w259,w302],[w143,w185,w227,w259,w298],[w6,w140,w143,w185,w284],[w143,w185,w227,w259,w285],[w6,w143,w185,w259,w299],[w45,w143,w185,w259,w284],[w143,w185,w227,w259,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_18 : LevelN true n73_T 4 n73_d4_18 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x8b44a1d0a9147]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_19 : List (List Nat) := [[w6,w143,w180,w185,w284],[w141,w185,w227,w259,w284],[w143,w185,w227,w259,w286],[w5,w143,w227,w259,w302],[w87,w143,w185,w227,w259],[w6,w143,w185,w259,w302],[w6,w86,w143,w185,w259],[w6,w53,w143,w185,w259],[w45,w76,w185,w259,w284],[w76,w185,w227,w259,w301],[w76,w185,w227,w259,w286],[w150,w227,w256,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_19 : LevelN true n73_T 4 n73_d4_19 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x52a962ca5525ad49,0x113c6934c]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_20 : List (List Nat) := [[w155,w227,w251,w259,w302],[w155,w185,w256,w259,w264],[w6,w43,w155,w180,w302],[w43,w155,w185,w259,w264],[w12,w155,w185,w255,w302],[w12,w45,w155,w185,w302],[w155,w180,w185,w227,w264],[w156,w185,w227,w258,w302],[w150,w185,w227,w259,w295],[w150,w185,w219,w227,w302],[w150,w185,w227,w258,w302],[w150,w185,w227,w244,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_20 : LevelN true n73_T 4 n73_d4_20 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x535fb4d78d2de349,0xa721a9aad]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_21 : List (List Nat) := [[w53,w150,w185,w219,w227],[w5,w7,w155,w185,w302],[w142,w155,w227,w259,w302],[w138,w155,w227,w259,w302],[w12,w24,w155,w227,w302],[w114,w153,w227,w259,w302],[w31,w153,w227,w259,w302],[w153,w185,w227,w258,w302],[w82,w185,w227,w258,w302],[w33,w155,w227,w259,w302],[w155,w184,w227,w258,w302],[w116,w155,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_21 : LevelN true n73_T 4 n73_d4_21 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0xa853d474e]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_22 : List (List Nat) := [[w7,w155,w185,w283,w302],[w155,w185,w227,w258,w264],[w7,w155,w185,w259,w264],[w7,w27,w155,w185,w258],[w155,w185,w277,w282,w302],[w4,w7,w155,w185,w302],[w152,w185,w227,w258,w302],[w81,w185,w227,w258,w302],[w7,w155,w185,w282,w302],[w152,w185,w258,w282,w302],[w81,w185,w258,w282,w302],[w155,w184,w258,w282,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_22 : LevelN true n73_T 4 n73_d4_22 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 512 7 [0x2b6a33b9d2b6a14f,0x2a0ada8d42a2ad]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_23 : List (List Nat) := [[w51,w155,w258,w282,w302],[w7,w155,w185,w258,w264],[w12,w133,w155,w185,w302],[w12,w17,w155,w185,w302],[w153,w185,w227,w259,w293],[w153,w185,w227,w259,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_23 : LevelN true n73_T 4 n73_d4_23 :=
  levelStep_fast (nl := 31) (nx := n73_x3) (hintWords 256 8 [0xadad99]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := ((((n73_d4_0 ++ (n73_d4_1 ++ n73_d4_2)) ++ (n73_d4_3 ++ (n73_d4_4 ++ n73_d4_5))) ++ ((n73_d4_6 ++ (n73_d4_7 ++ n73_d4_8)) ++ (n73_d4_9 ++ (n73_d4_10 ++ n73_d4_11)))) ++ (((n73_d4_12 ++ (n73_d4_13 ++ n73_d4_14)) ++ (n73_d4_15 ++ (n73_d4_16 ++ n73_d4_17))) ++ ((n73_d4_18 ++ (n73_d4_19 ++ n73_d4_20)) ++ (n73_d4_21 ++ (n73_d4_22 ++ n73_d4_23)))))
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l4_0 (LevelN_append n73_l4_1 n73_l4_2)) (LevelN_append n73_l4_3 (LevelN_append n73_l4_4 n73_l4_5))) (LevelN_append (LevelN_append n73_l4_6 (LevelN_append n73_l4_7 n73_l4_8)) (LevelN_append n73_l4_9 (LevelN_append n73_l4_10 n73_l4_11)))) (LevelN_append (LevelN_append (LevelN_append n73_l4_12 (LevelN_append n73_l4_13 n73_l4_14)) (LevelN_append n73_l4_15 (LevelN_append n73_l4_16 n73_l4_17))) (LevelN_append (LevelN_append n73_l4_18 (LevelN_append n73_l4_19 n73_l4_20)) (LevelN_append n73_l4_21 (LevelN_append n73_l4_22 n73_l4_23)))))
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 282 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w115,w155,w185,w227,w265,w284],[w115,w155,w185,w199,w227,w284],[w32,w155,w185,w227,w259,w294],[w32,w115,w155,w227,w259,w302],[w115,w185,w194,w227,w259,w284],[w32,w115,w227,w259,w302],[w155,w185,w227,w241,w259,w294],[w115,w128,w185,w241,w259,w284],[w115,w143,w185,w227,w259,w284],[w115,w155,w227,w241,w259,w302],[w115,w155,w185,w227,w239,w284],[w8,w115,w155,w185,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x4ce6c1b9acd03533,0xe6e1c9b4d00735,0x88441e0f4dc3c01,0x4ea73380f0783820,0x4ec413d164e2793b,0x4fa81399fcf85b3d,0x9fcf2833a]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_1 : List (List Nat) := [[w101,w155,w185,w227,w259,w294],[w101,w115,w128,w185,w259,w284],[w101,w115,w155,w227,w259,w302],[w15,w101,w155,w185,w259,w284],[w101,w155,w185,w227,w259,w302],[w101,w155,w185,w259,w283,w284],[w155,w185,w227,w259,w269,w294],[w115,w155,w227,w259,w269,w302],[w105,w155,w185,w227,w259,w294],[w105,w115,w155,w227,w259,w302],[w115,w128,w185,w227,w259,w294],[w71,w115,w185,w227,w259,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_1 : LevelN true n73_T 5 n73_d5_1 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x828631a10b43d42,0x1c0de7035]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_2 : List (List Nat) := [[w128,w155,w185,w227,w259,w294],[w15,w155,w185,w227,w259,w294],[w146,w155,w185,w227,w259,w294],[w3,w155,w185,w227,w259,w294],[w155,w185,w227,w256,w259,w294],[w43,w155,w185,w227,w259,w294],[w155,w185,w227,w259,w280,w294],[w49,w155,w185,w227,w259,w294],[w155,w185,w219,w227,w259,w294],[w155,w185,w227,w259,w283,w294],[w6,w155,w185,w227,w259,w294],[w26,w155,w185,w227,w259,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_2 : LevelN true n73_T 5 n73_d5_2 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x5186d381c8b28b44,0x149148da9147]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_3 : List (List Nat) := [[w100,w185,w227,w259,w284],[w115,w185,w204,w227,w259,w284],[w115,w155,w211,w227,w259,w284],[w115,w155,w185,w227,w272,w284],[w91,w115,w155,w185,w227,w284],[w115,w155,w185,w227,w259,w296],[w115,w128,w155,w227,w259,w302],[w115,w128,w211,w227,w259,w284],[w69,w115,w128,w227,w259,w284],[w115,w128,w185,w227,w272,w284],[w91,w115,w128,w185,w227,w284],[w115,w128,w185,w227,w259,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_3 : LevelN true n73_T 5 n73_d5_3 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x10288321f8f84020,0xf85c2ca59068b4a,0x53a9a36a60fa974a,0x5488b51a85347f4f,0x53aa046]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_4 : List (List Nat) := [[w115,w128,w185,w227,w259,w302],[w115,w128,w227,w259,w302],[w115,w128,w185,w259,w283,w284],[w6,w115,w128,w185,w259,w284],[w115,w155,w189,w227,w259,w284],[w15,w115,w155,w227,w259,w302],[w115,w185,w196,w227,w259,w284],[w71,w115,w185,w227,w259,w302],[w71,w115,w227,w259,w302],[w115,w155,w215,w227,w259,w284],[w115,w146,w155,w227,w259,w302],[w115,w155,w186,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_4 : LevelN true n73_T 5 n73_d5_4 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x50a761e9e878842c,0x53aa551168d88553,0x56ab358abd5aab54,0x558862aaad6c862a,0xdab8362487ab837,0x9f5eae9249037]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_5 : List (List Nat) := [[w3,w115,w155,w227,w259,w302],[w103,w155,w185,w227,w259,w284],[w115,w155,w227,w256,w259,w302],[w115,w155,w185,w227,w250,w284],[w11,w115,w155,w185,w227,w284],[w155,w166,w185,w227,w259,w284],[w43,w115,w155,w227,w259,w302],[w107,w155,w185,w227,w259,w284],[w115,w155,w227,w259,w280,w302],[w155,w170,w185,w227,w259,w284],[w49,w115,w155,w227,w259,w302],[w115,w155,w185,w227,w258,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_5 : LevelN true n73_T 5 n73_d5_5 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x14e8d60af8da7a52,0x1603c2cb01528f5f,30]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_6 : List (List Nat) := [[w12,w115,w155,w185,w227,w302],[w111,w115,w155,w227,w259,w302],[w111,w115,w155,w227,w259],[w115,w155,w219,w227,w259,w302],[w115,w155,w227,w259,w283,w302],[w6,w115,w155,w227,w259,w302],[w26,w115,w155,w227,w259,w302],[w115,w155,w226,w227,w259,w302],[w27,w115,w155,w227,w259,w302],[w115,w155,w227,w258,w259,w302],[w115,w155,w227,w258,w302],[w12,w115,w155,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_6 : LevelN true n73_T 5 n73_d5_6 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x40962b09683c59,0x8041632454cb420,0x55acc3e1b596ab64,0x5a6b1681b55ece36,0x16c3d6db65aed436,0x5c2df6eaed64b161,0x2da5cb6da47d71]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_7 : List (List Nat) := [[w12,w115,w155,w227,w302],[w155,w185,w227,w240,w259,w284],[w108,w155,w185,w227,w259,w284],[w115,w153,w185,w227,w259,w284],[w120,w155,w185,w227,w259,w284],[w115,w155,w187,w227,w259,w284],[w115,w155,w185,w227,w259,w287],[w125,w155,w185,w227,w259,w284],[w115,w131,w185,w227,w259,w284],[w146,w185,w218,w227,w259,w302],[w146,w185,w204,w227,w259,w284],[w6,w146,w185,w218,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_7 : LevelN true n73_T 5 n73_d5_7 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x568b3622f078bb6d,0xaac95b2f8aac75e,0xaaca60a410c4f43,0xa87d72148f80029,0x633218c9f67]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_8 : List (List Nat) := [[w41,w155,w185,w227,w259,w284],[w155,w185,w218,w227,w259,w300],[w155,w185,w206,w227,w259,w284],[w155,w185,w218,w227,w259,w288],[w36,w155,w185,w227,w259,w284],[w155,w185,w218,w255,w259,w284],[w45,w155,w185,w218,w259,w284],[w155,w185,w218,w227,w259,w301],[w150,w185,w218,w227,w259,w284],[w155,w185,w214,w227,w259,w284],[w155,w185,w218,w227,w259,w286],[w155,w185,w204,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_8 : LevelN true n73_T 5 n73_d5_8 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 128 9 [0xfd46b4e8cf94de6]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_9 : List (List Nat) := [[w155,w185,w204,w259,w283,w284],[w25,w155,w185,w227,w259,w284],[w153,w185,w218,w227,w259,w284],[w155,w185,w216,w227,w259,w284],[w148,w185,w218,w227,w259,w284],[w155,w185,w213,w227,w259,w284],[w155,w185,w218,w227,w259,w287],[w155,w185,w205,w227,w259,w284],[w29,w146,w185,w227,w259,w284],[w29,w79,w185,w227,w259,w284],[w29,w155,w185,w259,w283,w284],[w155,w185,w227,w231,w265,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_9 : LevelN true n73_T 5 n73_d5_9 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 128 9 [0x264f8d3efc98371d,0x6e]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_10 : List (List Nat) := [[w155,w185,w199,w227,w231,w284],[w32,w155,w227,w231,w259,w302],[w155,w185,w194,w227,w265,w284],[w155,w185,w194,w199,w227,w284],[w32,w155,w194,w227,w259,w302],[w64,w185,w194,w227,w259,w284],[w15,w155,w185,w194,w259,w284],[w146,w185,w194,w227,w259,w284],[w79,w185,w194,w227,w259,w284],[w155,w185,w194,w227,w259,w302],[w155,w185,w199,w227,w265,w284],[w32,w146,w185,w227,w265,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_10 : LevelN true n73_T 5 n73_d5_10 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x78e537b987a6f73,0x5dc4f76badd03e69]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_11 : List (List Nat) := [[w32,w79,w185,w227,w265,w284],[w32,w150,w185,w227,w259,w284],[w32,w155,w227,w259,w265,w302],[w32,w150,w185,w227,w265,w284],[w32,w155,w227,w265,w302],[w128,w155,w185,w227,w265,w284],[w15,w155,w185,w227,w265,w284],[w155,w173,w185,w227,w265,w284],[w22,w155,w185,w227,w265,w284],[w155,w185,w227,w265,w302],[w32,w155,w199,w227,w259,w302],[w32,w155,w185,w257,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_11 : LevelN true n73_T 5 n73_d5_11 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x5e2ef74bc87c4f78,0x6e681ebd07ce779,0x783d78bd0683574,0x5f0357b228fcea74,0x15cae1a9a06afa1a,0x5d026110d068ae57,0x5fefc22111cc441e,0xbf07c4d75]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_12 : List (List Nat) := [[w30,w32,w155,w185,w259,w284],[w32,w155,w199,w227,w302],[w32,w155,w185,w199,w257,w284],[w30,w32,w155,w185,w199,w284],[w128,w155,w185,w199,w227,w284],[w15,w155,w185,w199,w227,w284],[w155,w173,w185,w199,w227,w284],[w22,w155,w185,w199,w227,w284],[w155,w185,w199,w227,w302],[w32,w69,w155,w227,w259,w284],[w32,w155,w185,w227,w272,w284],[w32,w91,w155,w185,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_12 : LevelN true n73_T 5 n73_d5_12 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x6a6c1ebf87c4d76,0x88441b0ddcc3d74,0x5d4ea74c0e003c1e,0x1147f810fddb001f,0x6f0b840de0c3782,0x6c3d842b1583736,0xfcf01308958ac1b,0x18922e230f86]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_13 : List (List Nat) := [[w32,w155,w185,w227,w259,w296],[w32,w128,w155,w227,w259,w302],[w32,w155,w177,w227,w259,w284],[w15,w32,w155,w227,w259,w302],[w32,w66,w155,w227,w259,w284],[w32,w146,w155,w227,w259,w302],[w32,w146,w185,w227,w259,w302],[w32,w146,w227,w259,w302],[w6,w32,w146,w185,w227,w284],[w32,w155,w182,w227,w259,w284],[w3,w32,w155,w227,w259,w302],[w32,w106,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_13 : LevelN true n73_T 5 n73_d5_13 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x61c8878c15ec6446,0xd8f0263c628f189,0xd86b771ade44468,0x634458c1162c4473,0x1e4f027c618c4f8e,0x31e1f]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_14 : List (List Nat) := [[w5,w32,w79,w185,w227,w284],[w32,w79,w185,w227,w259,w302],[w32,w79,w227,w259,w302],[w32,w79,w185,w227,w283,w284],[w32,w155,w185,w227,w259,w300],[w32,w155,w173,w227,w259,w302],[w32,w155,w185,w227,w259,w288],[w22,w32,w155,w227,w259,w302],[w32,w155,w185,w255,w259,w284],[w32,w45,w155,w185,w259,w284],[w32,w155,w185,w227,w259,w301],[w32,w155,w180,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_14 : LevelN true n73_T 5 n73_d5_14 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x5e06d8f11080ae65,0x6406c791b0d86c35,0x6471d93c90884591,0xf0b7dc200f077c,0x6544c7dca07c4c7c,0x65044222b80c4c57,0x195]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_15 : List (List Nat) := [[w32,w155,w185,w227,w259,w286],[w5,w32,w155,w227,w259,w302],[w32,w154,w155,w227,w259,w302],[w32,w154,w227,w259,w302],[w32,w83,w227,w259,w302],[w32,w155,w219,w227,w259,w302],[w32,w155,w227,w259,w283,w302],[w6,w32,w155,w227,w259,w302],[w26,w32,w155,w227,w259,w302],[w32,w155,w226,w227,w259,w302],[w27,w32,w155,w227,w259,w302],[w32,w155,w227,w258,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_15 : LevelN true n73_T 5 n73_d5_15 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0xad791b00cac27,0x787a031b0d80201,0x706c22110f46c1e,0xd83c1e1b078f078,0x1e0f1963c0846c22,0x66723980f0883d97,0x8b199b3c6686c36,0x884436116732c0f,0x67f3d9d]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_16 : List (List Nat) := [[w32,w155,w227,w258,w302],[w12,w32,w155,w227,w259,w302],[w12,w32,w155,w227,w302],[w155,w185,w227,w230,w259,w284],[w155,w185,w202,w227,w259,w284],[w32,w153,w185,w227,w259,w284],[w37,w155,w185,w227,w259,w284],[w32,w148,w185,w227,w259,w284],[w32,w155,w181,w227,w259,w284],[w32,w155,w185,w227,w259,w287],[w42,w155,w185,w227,w259,w284],[w155,w164,w185,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_16 : LevelN true n73_T 5 n73_d5_16 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x8822112d878fc1e,0x670f1a1d01e0f022,0x67f258dd10d8eb9f,0x78e99fd268cbc1e,0x6b2e783c04c267f,0x9c541b15663265f,0x9f34270d89b3243,0x3e1a3c2004e78]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_17 : List (List Nat) := [[w155,w164,w185,w259,w283,w284],[w155,w185,w227,w256,w259,w289],[w43,w155,w185,w227,w259,w289],[w155,w185,w227,w259,w280,w289],[w49,w155,w185,w227,w259,w289],[w155,w185,w219,w227,w259,w289],[w155,w185,w227,w259,w283,w289],[w6,w155,w185,w227,w259,w289],[w26,w155,w185,w227,w259,w289],[w128,w185,w207,w227,w259,w284],[w64,w128,w185,w227,w272,w284],[w64,w91,w128,w185,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_17 : LevelN true n73_T 5 n73_d5_17 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x7751a7d30774a1d,0x1aad5eab5229]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_18 : List (List Nat) := [[w64,w128,w185,w227,w259,w296],[w64,w128,w185,w227,w259,w302],[w64,w128,w185,w259,w283,w284],[w6,w64,w128,w185,w259,w284],[w64,w143,w185,w227,w259,w284],[w64,w155,w185,w227,w250,w284],[w11,w64,w155,w185,w227,w284],[w64,w155,w185,w227,w258,w302],[w12,w64,w155,w185,w227,w302],[w155,w185,w227,w234,w259,w284],[w155,w171,w185,w227,w259,w284],[w64,w153,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_18 : LevelN true n73_T 5 n73_d5_18 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x69859a52191089ab,0x1fcfe7e3f1534e53,0x1835060]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_19 : List (List Nat) := [[w67,w155,w185,w227,w259,w284],[w64,w155,w185,w227,w259,w287],[w70,w155,w185,w227,w259,w284],[w64,w131,w185,w227,w259,w284],[w155,w185,w211,w227,w272,w284],[w91,w155,w185,w211,w227,w284],[w155,w185,w211,w227,w259,w296],[w128,w155,w185,w227,w259,w303],[w146,w185,w211,w227,w259,w284],[w79,w185,w211,w227,w259,w284],[w155,w185,w211,w259,w283,w284],[w6,w155,w185,w211,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_19 : LevelN true n73_T 5 n73_d5_19 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x6b47f4dd60a40029,0x1a83c4620eb88a40,0x6c35f4e126bb5a00,0x2144daf151b855b1]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_20 : List (List Nat) := [[w128,w155,w185,w227,w259,w292],[w69,w155,w185,w227,w272,w284],[w69,w91,w155,w185,w227,w284],[w69,w155,w185,w227,w259,w296],[w91,w155,w185,w227,w272,w284],[w155,w185,w227,w259,w272,w296],[w128,w146,w185,w227,w272,w284],[w79,w128,w185,w227,w272,w284],[w155,w185,w227,w272,w296],[w128,w153,w185,w227,w272,w284],[w128,w155,w185,w227,w272,w302],[w155,w185,w227,w272,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_20 : LevelN true n73_T 5 n73_d5_20 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x103654f121ab67b2,0x190c9b4029a883b3,0x21d0c86236d48a45,0x6aea1b6da8fc3a3f,0x21b71addaedd148a,0x6b48264dcedc8a8b,0x15cae57c3d2aa3ba,0x57dd9008057]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_21 : List (List Nat) := [[w91,w155,w185,w227,w259,w296],[w91,w128,w155,w185,w283,w284],[w91,w155,w185,w227,w296],[w91,w128,w155,w185,w227,w302],[w91,w155,w185,w227,w302],[w128,w146,w185,w227,w259,w296],[w79,w128,w185,w227,w259,w296],[w55,w128,w155,w185,w227,w259],[w128,w155,w185,w259,w283,w296],[w146,w155,w185,w227,w259,w296],[w3,w155,w185,w227,w259,w296],[w155,w180,w185,w227,w259,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_21 : LevelN true n73_T 5 n73_d5_21 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x6f0dfbdde6f11887,0x54b7fae206fb5c32,0x107134be0158ac56,0xbb52318c8c41,0x2337886df6e3681e,0xa46446437046446,0x387c2]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_22 : List (List Nat) := [[w155,w185,w227,w259,w280,w296],[w5,w155,w185,w227,w259,w296],[w49,w155,w185,w227,w259,w296],[w55,w155,w185,w227,w259],[w155,w185,w259,w283,w296],[w6,w155,w185,w259,w296],[w6,w128,w146,w155,w185,w284],[w66,w128,w185,w227,w259,w284],[w128,w146,w185,w227,w259,w302],[w6,w128,w146,w185,w284],[w128,w185,w227,w235,w259,w284],[w119,w128,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_22 : LevelN true n73_T 5 n73_d5_22 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x7191886e28a7888c,0x22b91c7350a46446,0x1191bc7371188c8a,0x70d0dc1472010e46,0x7043a640ef210a86,0x10d121d0ef28c1c9,0x18cc7af150a91289,0x7487cbe57248663,0x73361b1]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_23 : List (List Nat) := [[w5,w79,w128,w185,w227,w284],[w79,w128,w185,w227,w259,w302],[w155,w185,w210,w227,w259,w284],[w128,w155,w185,w227,w259,w301],[w6,w128,w155,w180,w185,w284],[w94,w155,w185,w227,w259,w284],[w128,w151,w185,w227,w259,w284],[w132,w155,w185,w227,w259,w284],[w128,w150,w185,w227,w259,w284],[w128,w155,w185,w227,w259,w286],[w155,w165,w185,w227,w259,w284],[w118,w128,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_23 : LevelN true n73_T 5 n73_d5_23 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x264862a2b95799cd,0xa44c57e70005240,0xa88243e1f38cbcf,0x7c55cd000a48266,0x740525613a24d1c4,0x7185440]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_24 : List (List Nat) := [[w127,w155,w185,w227,w259,w302],[w99,w128,w155,w185,w227,w259],[w99,w155,w185,w227,w259,w302],[w99,w155,w185,w227,w259],[w128,w154,w185,w227,w259,w302],[w83,w128,w185,w227,w259,w302],[w128,w155,w185,w259,w283,w302],[w6,w128,w155,w185,w259,w302],[w128,w155,w185,w226,w259,w302],[w27,w128,w155,w185,w259,w302],[w128,w155,w185,w227,w258,w302],[w12,w128,w155,w185,w227,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_24 : LevelN true n73_T 5 n73_d5_24 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x5537fba35090ac57,0x74c0000e9744ae56,0xa488441662a99d4,0x7593436aa9b8add5,0xa6ae293672aac85,0x7445256ec75fab58,0x56ba4292bf67af59]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_25 : List (List Nat) := [[w95,w128,w155,w185,w259,w284],[w155,w178,w227,w259,w302],[w47,w155,w227,w259,w302],[w45,w155,w185,w249,w259,w284],[w48,w155,w185,w227,w259,w284],[w155,w185,w227,w249,w259,w301],[w155,w185,w227,w246,w259,w284],[w150,w185,w227,w249,w259,w284],[w155,w185,w227,w245,w259,w284],[w155,w185,w227,w249,w259,w286],[w155,w179,w185,w227,w259,w284],[w155,w185,w227,w242,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_25 : LevelN true n73_T 5 n73_d5_25 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x1206c5501805121d,0x101f6fb49f,0x9948a33e8983c1e,0x1594a681387d4a57,0x2946c551b0d94827,0x770aca5]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_26 : List (List Nat) := [[w9,w155,w185,w227,w302],[w155,w185,w227,w248,w259,w302],[w155,w185,w227,w249,w258,w302],[w12,w155,w185,w227,w249,w302],[w6,w155,w185,w189,w259,w284],[w15,w75,w155,w185,w259,w284],[w6,w15,w146,w155,w185,w284],[w15,w155,w185,w222,w259,w284],[w155,w185,w188,w227,w259,w284],[w15,w45,w155,w185,w259,w284],[w15,w155,w185,w227,w259,w301],[w6,w15,w155,w180,w185,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_26 : LevelN true n73_T 5 n73_d5_26 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x2906c361b0dbba57,0x7bb4572b00140a4,0x1903ddbef95fbc56,0xa94643]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_27 : List (List Nat) := [[w155,w185,w227,w236,w259,w284],[w21,w155,w185,w227,w259,w284],[w15,w150,w185,w227,w259,w284],[w15,w155,w185,w227,w259,w286],[w59,w155,w185,w227,w259,w284],[w15,w155,w176,w185,w259,w284],[w155,w185,w227,w238,w259,w302],[w6,w15,w155,w185,w259,w302],[w15,w155,w185,w226,w259,w302],[w15,w155,w185,w227,w258,w302],[w12,w15,w155,w185,w227,w302],[w146,w185,w198,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_27 : LevelN true n73_T 5 n73_d5_27 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x2b7c0ac0f89c4e66,0x3c5e1]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_28 : List (List Nat) := [[w155,w180,w198,w227,w259,w284],[w155,w198,w227,w259,w302],[w49,w124,w155,w227,w259,w284],[w124,w155,w227,w259,w302],[w66,w71,w185,w227,w259,w284],[w71,w146,w185,w227,w259,w302],[w155,w185,w197,w227,w259,w284],[w71,w155,w185,w227,w259,w301],[w155,w162,w185,w227,w259,w284],[w71,w151,w185,w227,w259,w284],[w74,w155,w185,w227,w259,w284],[w71,w150,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_28 : LevelN true n73_T 5 n73_d5_28 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0xc3c0113f8c6465,0x783c360f0dbc436,0x12006010f0780000,0x1943be2f0f97c830,0x1a4d2681078cca99,0x69]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_29 : List (List Nat) := [[w71,w155,w185,w227,w259,w286],[w102,w155,w185,w227,w259,w284],[w71,w118,w185,w227,w259,w284],[w155,w163,w185,w227,w259,w302],[w71,w154,w185,w227,w259,w302],[w71,w155,w185,w227,w258,w302],[w12,w71,w155,w185,w227,w302],[w6,w66,w155,w185,w227,w284],[w75,w155,w185,w256,w259,w284],[w75,w155,w185,w227,w259,w302],[w155,w185,w208,w227,w259,w284],[w40,w146,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_29 : LevelN true n73_T 5 n73_d5_29 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x7903c380f7980031,0x9ebde50f577cc29,0x1389bcfc9]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_30 : List (List Nat) := [[w146,w155,w185,w227,w259,w300],[w78,w155,w185,w227,w259,w284],[w143,w146,w185,w227,w259,w284],[w6,w146,w155,w185,w256,w284],[w155,w160,w185,w227,w259,w284],[w139,w146,w185,w227,w259,w284],[w146,w155,w185,w227,w259,w288],[w155,w167,w185,w227,w259,w284],[w6,w43,w146,w155,w185,w284],[w84,w155,w185,w227,w259,w302],[w6,w146,w155,w185,w227,w302],[w12,w146,w155,w185,w227,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_30 : LevelN true n73_T 5 n73_d5_30 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x117d1e7150a8a852,0x4cc7e9138abd026,0x637958cf5fa8ad8b]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_31 : List (List Nat) := [[w155,w157,w185,w227,w284],[w63,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w278,w300],[w143,w185,w227,w259,w278,w284],[w155,w183,w227,w256,w259,w284],[w155,w185,w227,w253,w259,w284],[w155,w185,w227,w232,w259,w284],[w155,w185,w227,w259,w278,w288],[w22,w50,w155,w227,w259,w284],[w155,w185,w191,w227,w259,w284],[w155,w185,w255,w278,w284],[w155,w180,w185,w227,w278,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_31 : LevelN true n73_T 5 n73_d5_31 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x1908a64c7190c845,0x7b3d5e922914c864,0x14c58270e8ffda45,0x19cce3ff77b8403f,0x307de671ffc3de67,30]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_32 : List (List Nat) := [[w155,w180,w185,w223,w227,w284],[w155,w183,w227,w259,w302],[w50,w155,w227,w259,w302],[w26,w155,w185,w227,w278,w302],[w155,w185,w223,w227,w259,w302],[w155,w185,w227,w258,w278,w302],[w155,w185,w227,w259,w276,w302],[w155,w174,w185,w227,w278,w284],[w155,w185,w224,w227,w284],[w155,w182,w185,w219,w227,w284],[w155,w185,w222,w227,w259,w302],[w155,w175,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_32 : LevelN true n73_T 5 n73_d5_32 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x15fe2c52400c023f,0x8800000f15c0203,0x7be240f915c3c36,0x7d3e457088018df3,0x401e]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_33 : List (List Nat) := [[w3,w155,w185,w227,w259,w300],[w155,w185,w227,w252,w259,w284],[w3,w143,w185,w227,w259,w284],[w23,w155,w185,w227,w259,w284],[w3,w155,w185,w227,w259,w288],[w44,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w268,w302],[w3,w155,w185,w219,w227,w302],[w3,w155,w185,w227,w258,w302],[w155,w201,w227,w259,w302],[w119,w155,w227,w259,w302],[w155,w185,w237,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_33 : LevelN true n73_T 5 n73_d5_33 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 512 7 [0x15c22d61514cf852,0x3c5601807ebf2,0xc403600878ac00,0xdbec561b7316c48,0x7dcacdd6e8d8aa36]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_34 : List (List Nat) := [[w134,w155,w185,w256,w259,w284],[w22,w134,w155,w185,w259,w284],[w5,w134,w155,w185,w227,w284],[w134,w155,w185,w227,w259,w302],[w134,w155,w185,w283,w284],[w134,w155,w185,w212,w259,w284],[w68,w134,w155,w185,w259,w284],[w134,w155,w185,w259,w297],[w5,w134,w155,w185,w284],[w134,w155,w185,w259,w302],[w155,w185,w195,w227,w259,w284],[w40,w79,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_34 : LevelN true n73_T 5 n73_d5_34 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x1144522426075f8,0x114457e845269f9,0x159fc7ec2910413,0x114640c8321146f,0x7f0457f864191fd,0x800890981d7e1ff,0xc89a804450989a,0x2309a2688020080,0x81203802022008c,0x81469224691a445,0x81a022248919426,0x82600159fc82207,0x81c560d8360d836,0xc8dd828562689a]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_35 : List (List Nat) := [[w79,w155,w185,w227,w259,w300],[w145,w155,w185,w227,w259,w284],[w79,w143,w185,w227,w259,w284],[w89,w155,w185,w227,w259,w284],[w79,w139,w185,w227,w259,w284],[w79,w155,w185,w227,w259,w288],[w104,w155,w185,w227,w259,w284],[w43,w79,w155,w185,w283,w284],[w79,w150,w185,w227,w284],[w5,w79,w155,w185,w227,w302],[w155,w158,w185,w227,w259,w302],[w79,w155,w185,w227,w283,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_35 : LevelN true n73_T 5 n73_d5_35 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0xa4542682c0c855,0x1149a7e02a11400,0x3741d7e42a09c2a,0x1a4691a4271a5e9,0x3820b8320b815fa,0x4c003719081c1e,0x83a0d645ea7f056]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_36 : List (List Nat) := [[w12,w79,w155,w185,w227,w302],[w79,w153,w185,w227,w284],[w79,w155,w184,w185,w227,w284],[w155,w185,w209,w227,w259,w300],[w40,w155,w185,w227,w259,w300],[w40,w155,w185,w227,w259,w302],[w155,w185,w227,w259,w279,w300],[w61,w155,w185,w227,w259,w300],[w155,w185,w227,w259,w280,w300],[w49,w155,w185,w227,w259,w300],[w60,w155,w185,w259,w284],[w62,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_36 : LevelN true n73_T 5 n73_d5_36 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x19192829f77d81e,0x7f445190641903f,0xe0e19dfe83e0d,0x2008020]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_37 : List (List Nat) := [[w155,w185,w227,w233,w259,w284],[w49,w155,w173,w227,w259,w302],[w155,w173,w185,w227,w258,w302],[w12,w155,w173,w185,w227,w302],[w143,w155,w185,w227,w259,w299],[w143,w155,w185,w227,w259,w302],[w6,w143,w155,w185,w259,w284],[w140,w143,w185,w227,w259,w284],[w143,w185,w227,w259,w275,w284],[w2,w143,w185,w227,w259,w284],[w85,w143,w185,w227,w259,w284],[w143,w185,w227,w259,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_37 : LevelN true n73_T 5 n73_d5_37 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x4003c0ef84210,0x214260793d0106a,0xb21179c2a359e8,0xa8d60b2130fe12,0x781e0b02c115f8,0x85046]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_38 : List (List Nat) := [[w143,w180,w185,w227,w259,w284],[w5,w143,w185,w227,w259,w284],[w143,w185,w227,w259,w302],[w6,w143,w185,w259,w284],[w76,w180,w185,w227,w259,w284],[w5,w76,w185,w227,w259,w284],[w76,w185,w227,w259,w302],[w45,w155,w185,w256,w259,w284],[w46,w155,w185,w227,w259,w284],[w155,w185,w227,w256,w259,w301],[w6,w155,w180,w185,w256,w284],[w156,w185,w227,w256,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_38 : LevelN true n73_T 5 n73_d5_38 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x6c6170b2168542a,0x4f4d68682c86618,0x78551561b0781e,0x7a1c1542c0b21a,0x3582a0a81e07855,0x85e1d850d6848d6,0x8821f0aa1e870d6,0xd8528841d78452,0x8541e0785214836,0x1f45428c7d09a1f,0x1f61715c2688216,0x9c3b075b1]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_39 : List (List Nat) := [[w150,w185,w227,w256,w259,w284],[w155,w185,w227,w251,w259,w284],[w155,w185,w227,w256,w259,w286],[w5,w155,w227,w256,w259,w302],[w6,w155,w185,w256,w259,w302],[w155,w185,w227,w250,w302],[w11,w155,w185,w227,w302],[w139,w155,w185,w227,w273,w284],[w88,w139,w155,w185,w227,w284],[w139,w155,w185,w227,w259,w302],[w155,w185,w227,w259,w280,w288],[w49,w155,w185,w227,w259,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_39 : LevelN true n73_T 5 n73_d5_39 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x9c1f1f22278618,0x14c7c2662307618,0x88e2209c5688619,0x3c61c890563c61a,0x158551541e57c56,0x44561545314c56,0x441115c5704c13,0xfc451505407960,0x805615c03]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_40 : List (List Nat) := [[w22,w155,w227,w259,w280,w302],[w22,w155,w185,w227,w258,w302],[w12,w22,w155,w185,w227,w302],[w123,w155,w185,w227,w259,w302],[w123,w155,w185,w259,w283,w284],[w6,w123,w155,w185,w259,w284],[w43,w149,w185,w227,w259,w284],[w43,w80,w185,w227,w259,w284],[w43,w155,w185,w227,w259,w301],[w43,w155,w180,w227,w259,w302],[w6,w43,w155,w180,w185,w284],[w43,w156,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_40 : LevelN true n73_T 5 n73_d5_40 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x1f41e004f93e210,0x2251f22515623]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_41 : List (List Nat) := [[w43,w150,w185,w227,w259,w284],[w43,w155,w185,w227,w259,w286],[w43,w155,w185,w259,w283,w302],[w6,w43,w155,w185,w259,w302],[w43,w155,w185,w192,w259,w284],[w35,w155,w185,w227,w259,w302],[w6,w35,w155,w185,w227,w284],[w155,w185,w255,w259,w302],[w121,w155,w185,w227,w259,w284],[w45,w155,w185,w227,w259,w302],[w45,w155,w169,w185,w259,w284],[w45,w121,w155,w185,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_41 : LevelN true n73_T 5 n73_d5_41 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0xe25898a30807d,0x802a194650801b,0x154567bc5515594,0x154992645615855,0x1f42609a2726455]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_42 : List (List Nat) := [[w45,w155,w185,w259,w302],[w57,w155,w185,w227,w284],[w155,w180,w185,w225,w227,w284],[w6,w155,w180,w185,w227,w302],[w12,w155,w180,w185,w227,w302],[w151,w155,w185,w227,w259,w302],[w155,w185,w225,w227,w259,w302],[w18,w155,w185,w227,w259,w284],[w156,w185,w227,w259,w302],[w150,w155,w185,w227,w259,w302],[w150,w155,w185,w219,w227,w284],[w126,w150,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_42 : LevelN true n73_T 5 n73_d5_42 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x8a0a328ca365420,0x895091562908020,0x7801428138a227,0x8a866198360d90e,0x82d790801a00c66,0x1a22b07c271a469,0x89]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_43 : List (List Nat) := [[w150,w185,w227,w247,w259,w284],[w14,w150,w185,w227,w259,w284],[w73,w150,w185,w227,w259,w284],[w150,w185,w227,w259,w302],[w150,w185,w219,w227,w284],[w19,w155,w185,w227,w259,w284],[w155,w185,w221,w227,w259,w302],[w5,w155,w176,w185,w227,w284],[w5,w155,w185,w219,w227,w302],[w5,w155,w185,w227,w258,w302],[w118,w155,w185,w227,w259,w302],[w38,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_43 : LevelN true n73_T 5 n73_d5_43 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x1a4ac07c2709c1f,0x88a0b15d790d427,0x8b0681a02208820,0x8b0698b8688b457,0x8b0134442707e2f,0x428118b62a07917,0x1e00630]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_44 : List (List Nat) := [[w155,w176,w185,w227,w259,w302],[w72,w155,w185,w227,w259,w302],[w130,w155,w185,w227,w259,w302],[w27,w83,w155,w185,w227,w259],[w20,w155,w185,w227,w259,w302],[w155,w227,w254,w259,w302],[w24,w155,w227,w259,w302],[w28,w155,w185,w227,w259,w302],[w12,w155,w185,w219,w227,w302],[w153,w155,w185,w227,w259,w302],[w153,w185,w227,w259,w302],[w82,w185,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_44 : LevelN true n73_T 5 n73_d5_44 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x158570c40e03d1b,0x81d56580f09024,0x158561581e8c41e,0x801e158000001e,0x446331590337e32,0x82330785604c00,0x83457665651001e,0x18060834578d634,0xd83615e3615455,0x15e3717c5f0d836]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_45 : List (List Nat) := [[w155,w184,w227,w259,w302],[w52,w155,w227,w259,w302],[w155,w185,w227,w258,w283,w302],[w155,w185,w227,w259,w281,w302],[w148,w155,w185,w227,w259,w302],[w155,w185,w227,w259,w264,w302],[w155,w185,w227,w259,w264],[w6,w155,w185,w227,w258,w302],[w131,w155,w185,w227,w259,w302],[w155,w185,w227,w228,w259,w302],[w12,w26,w155,w185,w227,w302],[w16,w155,w185,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_45 : LevelN true n73_T 5 n73_d5_45 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x8055838578e020,0x15e39154554791d,0x15c1e000008e81e,0x2b63b07a398de36,0x15c112640047cad,0x15e3c0448528d9a,0x15deb781d666d66,0x15e2989a24,0x2b63c8f4852b4ad,0x4d67104558f029,86]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_46 : List (List Nat) := [[w129,w155,w185,w227,w259,w302],[w27,w155,w185,w227,w258,w259],[w27,w155,w185,w227,w258],[w4,w155,w185,w227,w259,w302],[w155,w185,w259,w282,w302],[w7,w155,w185,w227,w259,w302],[w7,w155,w185,w259,w302],[w12,w155,w185,w227,w258],[w155,w185,w227,w258,w277,w302],[w4,w155,w185,w227,w258,w302],[w155,w185,w227,w258,w282,w302],[w155,w185,w258,w282,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_46 : LevelN true n73_T 5 n73_d5_46 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x2b5025a02415857,0x2b63c480ad04411,0x78ad2b5d767169,0x6756b5a81b8f8ad,0x1545515455159f3,0x1b8991545526499,0x15a3b2163b408fa,0x7d4566796c8f485,0x214a328ca38c0a3,0x44132b4ad04411,0x1585604c1367d6d,0x9016f8fc5b7c56e,0x2b6434863990a41,0x8fda05c0ad480ad,0x2664791a4591056,0x2b46e15a4328c99,0xad]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_47 : List (List Nat) := [[w7,w155,w185,w227,w258,w302],[w7,w155,w185,w258,w302],[w147,w155,w185,w227,w259,w302],[w155,w185,w220,w227,w259,w302],[w12,w155,w159,w185,w227,w302],[w12,w147,w155,w185,w227,w302],[w12,w155,w185,w227,w229,w302],[w12,w155,w185,w220,w227,w302],[w142,w155,w185,w227,w259,w284],[w138,w155,w185,w227,w259,w284],[w114,w153,w185,w227,w259,w284],[w153,w185,w217,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_47 : LevelN true n73_T 5 n73_d5_47 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x90e3e216438f120,0x159a15c64821499,0x158a328e3028e40,0x3f111039a206885,0x6924a9245e7d9a3,0x8c4000a633488ad,0x9d430aa321141a,0x8d06092c43]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_48 : List (List Nat) := [[w31,w153,w185,w227,w259,w284],[w65,w153,w185,w227,w259,w284],[w33,w155,w185,w227,w259,w284],[w116,w155,w185,w227,w259,w284],[w117,w155,w185,w227,w259,w284],[w34,w155,w185,w227,w259,w284],[w54,w155,w185,w227,w259],[w122,w155,w185,w227,w259,w284],[w39,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_48 : LevelN true n73_T 5 n73_d5_48 :=
  levelStep_fast (nl := 282) (nx := n73_x4) (hintWords 1024 6 [0x6c609323510c27,0x6c3f000298ea38,0x7c1a46c29]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := (((((n73_d5_0 ++ (n73_d5_1 ++ n73_d5_2)) ++ (n73_d5_3 ++ (n73_d5_4 ++ n73_d5_5))) ++ ((n73_d5_6 ++ (n73_d5_7 ++ n73_d5_8)) ++ (n73_d5_9 ++ (n73_d5_10 ++ n73_d5_11)))) ++ (((n73_d5_12 ++ (n73_d5_13 ++ n73_d5_14)) ++ (n73_d5_15 ++ (n73_d5_16 ++ n73_d5_17))) ++ ((n73_d5_18 ++ (n73_d5_19 ++ n73_d5_20)) ++ (n73_d5_21 ++ (n73_d5_22 ++ n73_d5_23))))) ++ ((((n73_d5_24 ++ (n73_d5_25 ++ n73_d5_26)) ++ (n73_d5_27 ++ (n73_d5_28 ++ n73_d5_29))) ++ ((n73_d5_30 ++ (n73_d5_31 ++ n73_d5_32)) ++ (n73_d5_33 ++ (n73_d5_34 ++ n73_d5_35)))) ++ (((n73_d5_36 ++ (n73_d5_37 ++ n73_d5_38)) ++ (n73_d5_39 ++ (n73_d5_40 ++ n73_d5_41))) ++ ((n73_d5_42 ++ (n73_d5_43 ++ n73_d5_44)) ++ ((n73_d5_45 ++ n73_d5_46) ++ (n73_d5_47 ++ n73_d5_48))))))
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l5_0 (LevelN_append n73_l5_1 n73_l5_2)) (LevelN_append n73_l5_3 (LevelN_append n73_l5_4 n73_l5_5))) (LevelN_append (LevelN_append n73_l5_6 (LevelN_append n73_l5_7 n73_l5_8)) (LevelN_append n73_l5_9 (LevelN_append n73_l5_10 n73_l5_11)))) (LevelN_append (LevelN_append (LevelN_append n73_l5_12 (LevelN_append n73_l5_13 n73_l5_14)) (LevelN_append n73_l5_15 (LevelN_append n73_l5_16 n73_l5_17))) (LevelN_append (LevelN_append n73_l5_18 (LevelN_append n73_l5_19 n73_l5_20)) (LevelN_append n73_l5_21 (LevelN_append n73_l5_22 n73_l5_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l5_24 (LevelN_append n73_l5_25 n73_l5_26)) (LevelN_append n73_l5_27 (LevelN_append n73_l5_28 n73_l5_29))) (LevelN_append (LevelN_append n73_l5_30 (LevelN_append n73_l5_31 n73_l5_32)) (LevelN_append n73_l5_33 (LevelN_append n73_l5_34 n73_l5_35)))) (LevelN_append (LevelN_append (LevelN_append n73_l5_36 (LevelN_append n73_l5_37 n73_l5_38)) (LevelN_append n73_l5_39 (LevelN_append n73_l5_40 n73_l5_41))) (LevelN_append (LevelN_append n73_l5_42 (LevelN_append n73_l5_43 n73_l5_44)) (LevelN_append (LevelN_append n73_l5_45 n73_l5_46) (LevelN_append n73_l5_47 n73_l5_48))))))
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 585 = n73_d5.length := by decide +kernel
def n73_d6_0 : List (List Nat) := [[w32,w115,w155,w185,w227,w259,w284],[w32,w115,w185,w227,w259,w284],[w113,w155,w185,w227,w259,w284],[w115,w155,w185,w227,w241,w259,w284],[w101,w115,w155,w185,w227,w259,w284],[w101,w155,w185,w227,w259,w284],[w115,w155,w185,w227,w259,w269,w284],[w105,w115,w155,w185,w227,w259,w284],[w115,w155,w185,w227,w259,w294],[w155,w185,w227,w259,w294],[w115,w185,w218,w227,w259,w284],[w115,w128,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_0 : LevelN true n73_T 6 n73_d6_0 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 512 7 [0x7407350e4d26619,0x643a000080e6c1d,0x7c381d0f07a6e1e,0x86702110084401f,0x9440241008c4021,0x9840271389c4026,0xa05029140800026,0x945420140800000,0x4f6782d9dce85739,0x4fc402016878573e,0xbc1006175068025,0x985020188401c30,0x4a25000984e27,0x5104b43100828432,0x51869451989c4032,0x5206747100983e34,0x8272201b0da6a20,0x4034710514413f,0x52a9236100806c00,0xd802011b0040201,0x5346d4c1b52c6d35,0x45201008da9c36,0x82a220a80829e20,0x236000040352,0xa45229ab556a953,0xe83a29148a45229,0xf0403b1dd5c3a20,0xa03b580c8803a3d,0x169632150b8722c,0x74035cadd684159,0x2ba1d]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_1 : List (List Nat) := [[w115,w128,w185,w227,w259,w284],[w15,w115,w155,w185,w227,w259,w284],[w71,w115,w185,w227,w259,w284],[w115,w146,w155,w185,w227,w259,w284],[w3,w115,w155,w185,w227,w259,w284],[w115,w155,w185,w227,w256,w259,w284],[w43,w115,w155,w185,w227,w259,w284],[w115,w155,w185,w227,w259,w280,w284],[w49,w115,w155,w185,w227,w259,w284],[w115,w155,w185,w227,w259,w302],[w115,w155,w227,w259,w302],[w115,w155,w185,w219,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_1 : LevelN true n73_T 6 n73_d6_1 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 512 7 [0x1083a1e150b0553b,0x5248643a00a8553a,0xb43b5f0f07abc44,0x5906f631bd8ac360,0x11c5e39b35946e37,0x532842a1059c6e28,0x743a1eb4876d007,0x128942a151243a37,0xe0716b1c5a8714a,0x984e4f27134984b,0x1409b6d105b0134d,0x5384c27105b89651,0x76760ea7dc2de0b,0x5403a1eba5cee571,0x5e2ee12a8ddaea10,0x106c03105e42952,0x15cae56a1954aa20,0x4d84036020104056,0x5c4416ab18da7020,0x6f220bb882ea20,0x8007389b5eef401,0x520414610504413c,0x5a06d64ae812fb7c,0x46d6f1b5b6d636,0x607017fbf0d87c36,0xfb0b84c18f87d82,0x9841881361f0c3e,0x17e0ad4c4e26]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_2 : List (List Nat) := [[w115,w155,w185,w227,w259,w283,w284],[w6,w115,w155,w185,w227,w259,w284],[w26,w115,w155,w185,w227,w259,w284],[w146,w185,w218,w227,w259,w284],[w155,w173,w185,w218,w227,w259,w284],[w22,w155,w185,w218,w227,w259,w284],[w155,w180,w185,w218,w227,w259,w284],[w5,w155,w185,w218,w227,w259,w284],[w155,w185,w218,w227,w259,w302],[w155,w185,w204,w227,w259,w284],[w155,w185,w218,w219,w227,w259,w284],[w155,w185,w218,w227,w259,w283,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_2 : LevelN true n73_T 6 n73_d6_2 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 512 7 [0xa854201309e882a,0x5fc3b8ab285aa989,0x634418c1009f1627,0x5eaa27130c85401,0x74402ac70ab0166,0xef0218ab0984f8f,0x749e610e8747620,0xec761d0ee44c590,0xb2d95016532792,0x66b3398cb9943a3b,0x677399b0e994ca02,0xd84036349a4d202,0xd83c36c80d80836,0xdb3c020100c6c03,0x6c571b1586c55,0x76b01e0f0000602,0x6443a1d1801cd605,0xc83c2e079a81a1d,0x9c4e2636874d99e,0x1b0d829360c80026,0xecd86c1967c0000,0x1904e260ee803a26,0xa83ba21567c3ba1,29]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_3 : List (List Nat) := [[w6,w155,w185,w218,w227,w259,w284],[w26,w155,w185,w218,w227,w259,w284],[w29,w155,w185,w227,w259,w284],[w32,w155,w185,w227,w231,w259,w284],[w32,w155,w185,w194,w227,w259,w284],[w155,w185,w194,w227,w259,w284],[w32,w155,w185,w227,w259,w265,w284],[w32,w155,w185,w227,w265,w284],[w155,w185,w227,w265,w284],[w32,w155,w185,w199,w227,w259,w284],[w32,w155,w185,w199,w227,w284],[w155,w185,w199,w227,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_3 : LevelN true n73_T 6 n73_d6_3 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 512 7 [0x697481d0e89f461d,0xa84e26150cb2402,0xc85e3237e983a1d,0x9c4e32131c0646a,0xb86400130986427,0x783c00000b85c29,0x7865a91707b51a7,0x1c66facd5ea8e02a,0x6c26fafd76b43c32,0x6cb62320408c0c28,0xc83c6d079c81bb3,0x9c4e26170c8e1b4,0x1c0e000381c00026,0x6e36fb60ded44e1e,0x78d2699987b7273,0x6837b50deb43daa,0x78d2690f068341a,0x6835bb0d07b6fba,0x6f4d3bc34868d333,0x9cd2273489c4e69,0x6fc3dbe0d068341a,0x683427139a44e1e,0x9c4e270d06835c0,0x68341a0d0683427,0x7c3db513068341a,0x7b87c2e087c3e73,0x7835b50d194cb34,0x6c361b0deb83dab,0x783e1f0f194ca1e,0x4d38dc50d86f881b,0x1944c65131943665,0x6c361b32f20cbc7,0x7b9265130984c1b,0x6c37cb0d86c3dca,0x984c26130984c1b,0x6c361b0d86c361b,27]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_4 : List (List Nat) := [[w32,w64,w185,w227,w259,w284],[w32,w128,w155,w185,w227,w259,w284],[w15,w32,w155,w185,w227,w259,w284],[w32,w146,w155,w185,w227,w259,w284],[w32,w146,w185,w227,w259,w284],[w3,w32,w155,w185,w227,w259,w284],[w32,w79,w185,w227,w259,w284],[w32,w155,w173,w185,w227,w259,w284],[w22,w32,w155,w185,w227,w259,w284],[w32,w155,w180,w185,w227,w259,w284],[w5,w32,w155,w185,w227,w259,w284],[w32,w155,w185,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_4 : LevelN true n73_T 6 n73_d6_4 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 512 7 [0x6c03c760ed5c3a1e,0x743e1d108743c1e,0xa08e7717070401c,0x7303dc7de0c85444,0x8c8fd001f3f9dcd,0x6f7622ae88785c39,0x9c96513413ba5c8,0x6e3a81d0ef4c3c26,0x69cc41d0f87cd01f,0x7c3e1f0f87f6db2,0x758f3d539874401f,0x134f451eb87cf279,0x7644c27ec078f24e,0x6df67a83d8743bda,0x74401d0f87c4e1f,0x1cfb9db0f9e43a1d,0x6fb2a1fef1cce7dd,0xfc393f000fbfc9,0x7c4c27ce78b95bf,0x79807e5f278c3e1d,0x984e03f3ee03b97,0x78043600883d1db,0x700ae1e2b6d0aa55,0xc0400e59583c57,0x806c369c0826c00,0x7883de00f07bb9d5,0xc061ef407bcc1e,0x3c1e]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_5 : List (List Nat) := [[w32,w155,w227,w259,w302],[w32,w155,w185,w219,w227,w259,w284],[w32,w155,w185,w227,w259,w283,w284],[w6,w32,w155,w185,w227,w259,w284],[w26,w32,w155,w185,w227,w259,w284],[w155,w164,w185,w227,w259,w284],[w155,w185,w227,w259,w289],[w64,w128,w185,w227,w259,w284],[w64,w155,w185,w227,w256,w259,w284],[w43,w64,w155,w185,w227,w259,w284],[w64,w155,w185,w227,w259,w280,w284],[w49,w64,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_5 : LevelN true n73_T 6 n73_d6_5 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x79ac078014e136,0x7041e6edb9079af,0xc030d80000dc4,0x750367483674000,0x7a5dd0d9d90d9d6,0x7b1eb0d8030d9ea,0x1e0787c1ef7b9ed,0x7d0781e1f37c9f1,0x9c26079f6099f5,0x9c2a6a5ec07c26,0x779f70a82a07826,0x9df909ded075f8,0x7f1fb079fa0741e,0x75c2609c2a0c803,0x9c1e0a9fd0a9ee,0x1c81015ef07c26,0x400e0a01d0746d,0x9c270983007424,0x80002088200026,0x74327fc827f820,0x74040741d0741d,0x741d0741d0741d,0x80040101d0101d,0x82020820108200,0x10290000401203,0xa60781a0581000,0xa4290a4290a429,0xa8440760807429,0x7842074430741d,0x82e0a824830741e,0x5d20e8348483084,0x846100760f03a00,0x5e0108041d07970,0x1480d7604a02]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_6 : List (List Nat) := [[w64,w155,w185,w227,w259,w302],[w64,w155,w185,w219,w227,w259,w284],[w64,w155,w185,w227,w259,w283,w284],[w6,w64,w155,w185,w227,w259,w284],[w26,w64,w155,w185,w227,w259,w284],[w128,w155,w185,w211,w227,w259,w284],[w155,w185,w211,w227,w259,w284],[w69,w128,w155,w185,w227,w259,w284],[w69,w155,w185,w227,w259,w284],[w128,w155,w185,w227,w259,w272,w284],[w128,w155,w185,w227,w272,w284],[w155,w185,w227,w272,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_6 : LevelN true n73_T 6 n73_d6_6 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0xd8010043600836,0xd8570d9fe0d855,0xd836004010d856,0x10040da0c08036,0x981d8501d84e12,0x7fc2a0560409827,0x5a058541d0a81d,0x9e170741d85a0d,0x9c320a8048601d,0x8641d8381781826,0x62078681d0742a,0x8761c86c240c832,0x161e1082a5786a,0x782c0781e07959,0x87c1e010470082c,0x78320c8320ba20,0x986d03c0e1b06a,0x1a81e0002609c27,0x884000006a1a829,0x16231082a1aa22,0x9226896240c820,0x8077010020e55f,0x988203c0e0c028,0x90200002609c27,0x80000002409029,0xc82408032081cc,0x8a4408a04189c27,0x21c89224880aa2a,0xca1b0c83f0fc1d,0x106271046419224,0x100408ac400c840,0xfc648256010040,0x1022d8aa2c1903f,0x191cd1915a19089,0x9c271903f19040,0x1004009c640fc64,0xc83f0fc3210040,0x1004009c2709c27,0xfc27100401022e,0x10040100400fc64,0x1004010040]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_7 : List (List Nat) := [[w91,w128,w155,w185,w227,w259,w284],[w91,w128,w155,w185,w227,w284],[w91,w155,w185,w227,w284],[w128,w155,w185,w227,w259,w296],[w155,w185,w227,w259,w296],[w128,w146,w155,w185,w227,w259,w284],[w128,w146,w185,w227,w259,w284],[w3,w128,w155,w185,w227,w259,w284],[w79,w128,w185,w227,w259,w284],[w128,w155,w180,w185,w227,w259,w284],[w128,w155,w185,w227,w259,w280,w284],[w5,w128,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_7 : LevelN true n73_T 6 n73_d6_7 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x981d21c880a840,0x10c431062f0ca27,0x11440102270ca30,0xc845114328c043,0x1046f1be250ca1c,0x104411063110432,0x114451be0a58441,0x1bc6f114418c86f,0x1bc260982609826,0x104260984509845,0x7386f56c4110441,0x1046f1146f1046f,0x114450c84110441,0x104418cc4110432,0x118411044110441,0x232260ca1d0c846,0xca2b8a0320c88c,0x5016318bc32,0x230461188c82d62,0xca378da1e8d634,0x23005231cf2315c,0x232392323823046,0x118320144601405,0x8f63c8ee3a0c846,0x8f8290a4290a429,0x11a400ca3f11832,0xa4290148c01405,0x244901808f0a429,0xc82a0263809827,0x10c2a9041d0741d,0x75a787c2a10c60,0x8d04310c438a492,0xa82a10e4210c93,0x10c9490c8807443,0x254909104318c43,0x9c320a89423c96,0x9141d2240b8e426,0x742a0a81d9181d,0x75a8880940741d,0x10c4309c438a897,0x2624891c4326235,0x924261144310c45,0x463a0982709832,0x928320a84307443,0x9c320982792c05,0x764d04a3b93027,0x93c1d0c82793827,0x4e3c0982701650,0x22647]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_8 : List (List Nat) := [[w49,w128,w155,w185,w227,w259,w284],[w128,w155,w185,w227,w259,w302],[w128,w155,w185,w259,w283,w284],[w6,w128,w155,w185,w259,w284],[w155,w178,w185,w227,w259,w284],[w47,w155,w185,w227,w259,w284],[w155,w180,w185,w227,w249,w259,w284],[w155,w185,w227,w249,w259,w280,w284],[w5,w155,w185,w227,w249,w259,w284],[w49,w155,w185,w227,w249,w259,w284],[w155,w185,w227,w249,w259,w302],[w155,w185,w227,w242,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_8 : LevelN true n73_T 6 n73_d6_8 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x9481d0c82694426,0x523d098270c82a,0x801e0782001c55,0x8b8578b45602036,0x87a538cc568c857,0x95a55950290a429,0xda0c7416458d5d,0x95e4890c3615455,0x96e5a9640501658,0x8849b0aa5e9765c,0x98268c089099a9,0x2723f272370aa5f,0x1906410e0d5949c,0x742a0741d0a843,0x74260a88d21e59,0x741d224260749a,0xa88d224870a889,0xc889098328889d,0x2789e9009e0c826,0x2264410e4183966,0x49e9688992c43,0xa81d0743000c6b,0xe42b0349f0741d,0x2609c2709810,0xa02802928020,0x980a00802a0a800,0x46d20403280a0,0x34471c4102841d,0x288000982709c26,0xa82a0741d000a2,0xa8a228a612881e,0x992630741d09a62,0x994270982709806,0x9e660741d09c1d,0x98069a2670741d,0x9a690741d09827,0xd8550d8360d827,0x980360803602036,0x1a610d81e0d836,0x9a8560d83601c06,0x9b0369ac570d836,0x766e9b4360a436,0x2942a0741d0741d,0x741d0741d0741d,0xa8a5294a52941d,0x98260982a0a82a,0x294a59a8a529426,0x2942a0a82a0a8a5,0x294a5294a5294a5,0xa5]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_9 : List (List Nat) := [[w9,w155,w185,w227,w284],[w155,w185,w189,w227,w259,w284],[w155,w177,w185,w227,w259,w284],[w15,w146,w155,w185,w227,w259,w284],[w3,w15,w155,w185,w227,w259,w284],[w15,w155,w180,w185,w227,w259,w284],[w15,w155,w185,w227,w259,w280,w284],[w5,w15,w155,w185,w227,w259,w284],[w15,w49,w155,w185,w227,w259,w284],[w15,w155,w185,w227,w259,w302],[w6,w15,w155,w185,w259,w284],[w155,w185,w198,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_9 : LevelN true n73_T 6 n73_d6_9 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x9c270741d0741d,0xa82a0a82a09c27,0x741d290a4290a4,0x74a40741d0741d,0x290a4290a40741d,0x290a40a82a0a82a,0x290a4290a42926b,0x82f07967290a4,0xa82a0a8470102e,0x40a72840d2981e,0x298000982709c26,0x8289bc2a000a6,0xa82a7442001023,0x409f2a00d0e42a,0x80000982709c26,0x2a4a90a4a9,0x2a8912a4200a82a,0xa82609c9323c96,0x244902ac969c670,0xa8ac098279c82a,0xa82609c260aa73,0x9c2a9d8079d674,0xa8279e02a9dc2a,0x982701e7a9e41d,0xa8260aa7b0a8ac,0x1541e154051567c,0x15457154060d820,0x5a27d1542915456,0x1c550d836155d2,0xa00559fe7e15407,0xa81d0742a2b281,0x9bc9e0a8af2b0ae,0x274260a82a0a82a,0x9f8ac9d8ac9c49d,0x41d0741d0789d,0x1481d148032841e,0xc8320746d07682,0x1ca841c81e07a83,0x782e03c0e1c072,0x9c270782709826,0x1c87200026]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_10 : List (List Nat) := [[w124,w155,w185,w227,w259,w284],[w71,w146,w185,w227,w259,w284],[w71,w155,w180,w185,w227,w259,w284],[w71,w155,w185,w227,w259,w280,w284],[w5,w71,w155,w185,w227,w259,w284],[w49,w71,w155,w185,w227,w259,w284],[w71,w155,w185,w227,w259,w302],[w155,w185,w215,w227,w259,w284],[w66,w155,w185,w227,w259,w284],[w75,w155,w185,w227,w259,w284],[w146,w155,w173,w185,w227,w259,w284],[w146,w155,w185,w227,w256,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_10 : LevelN true n73_T 6 n73_d6_10 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0xc01d00c9f2c001,0x9c260940f03828,0xa4310800009827,0x741d000000c431,0xc420a14200c820,0xa084a074310c686,0x744a074930741d,0x742a0aa871281d,0x7463128b2a20b1,0x19420a0c2607689,0xc82a1941d12865,0xa2c1d09c1d0228a,0x7427a341d0768c,0x1a4690228fa381d,0x741d09a9007469,0xd8060da8507a91,0x80360da8407836,0xd8570d8050da86,0xda920d8290d856,0xd8360d8365ad6a,0xda930da8815436,0x796ca569402008,0x984e010510084c,0xa8322cc1e09826,0x2d413048b40c82a,0x804d000b32cc00,0x98681a02001002,0x2d8320a82a0804b,0x2e020000b704c12,0x8000000b82e029,0x1a6879082074c20,0x98b80802609869,0x80aa0200624296,0x2e48f098200c81e,0x2ecbb000ba05c16,0xa6032a5e700c800,0x98bb2ec26098bb,0xa6e9a0742009a99,0xa82a09a970a809,0x9c26a781da769c]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_11 : List (List Nat) := [[w22,w146,w155,w185,w227,w259,w284],[w43,w146,w155,w185,w227,w259,w284],[w146,w155,w185,w227,w259,w302],[w6,w146,w155,w185,w227,w284],[w155,w173,w185,w227,w259,w278,w284],[w155,w185,w227,w256,w259,w278,w284],[w22,w155,w185,w227,w259,w278,w284],[w43,w155,w185,w227,w259,w278,w284],[w155,w180,w185,w227,w278,w284],[w155,w183,w185,w227,w259,w284],[w50,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w278,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_11 : LevelN true n73_T 6 n73_d6_11 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0xa801d0982aa7c2a,0xa8826026a109827,0xc82a075a709832,0x1581e1580b15aa3,0xda981545515820,0x5b6a4158291580c,0xa2243759d575190,0x24090d85615836,0x9827a9856a9456,0x981d09c1d09ea7,0x98be098bd09cbc,0x6482a0982a09a96,0x18e7191063905d7,0x2fcbf2fea5a8e9e,0xaa01d0742009827,0x7aab076aa02aa9,0x741dab0270983f,0x741d0a83f0fc2a,0x9eaf0800aabaad,0x1f6b00741d0c826,0x30426194c019465,0x98260feb10fc26,0xac81e194c209865,0x41104465accc3,0x741d074b600cc4,0x44320a82a080c5,0x318200001413434,0xaac00000c631829,0xad0c60802709c20,0x4b531c03318c6,0xc82a0a8323201d,0x78510681a09c14,0x7400324c900011,0x7aaf0781d07c1d,0xad4c90782709c27,0x158360d836324c9,0x15eb20d80c0d836,0x78360dab40d820,0xad8570280aad436,0xd80b154360dab7,0xd8290dab915eb8]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_12 : List (List Nat) := [[w26,w155,w185,w227,w278,w284],[w155,w185,w223,w227,w259,w284],[w155,w185,w186,w227,w259,w284],[w155,w182,w185,w227,w259,w284],[w155,w185,w222,w227,w259,w284],[w3,w155,w173,w185,w227,w259,w284],[w3,w155,w185,w227,w256,w259,w284],[w3,w22,w155,w185,w227,w259,w284],[w3,w43,w155,w185,w227,w259,w284],[w3,w155,w185,w227,w259,w302],[w3,w155,w185,w219,w227,w284],[w155,w185,w201,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_12 : LevelN true n73_T 6 n73_d6_12 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x3283fae83f1bc6f,0xad86f32ebb1bc3f,0x1ccd0146f0fccc,0x74430741d074b9,0xacc320801e0801d,0x54cf074ceadc27,0x603f2404010027,0x9c3f000ce33800,0x8500796e0fc27,0x9c510ec3b0104e,0xa8323401e09c27,0x50d1320110c82a,0x84b000d034000,0x19465760200107a,0xc82a0a82013427,0x8000050c534811,0x34cd30a4d3,0x9ebc34c2009c27,0x9c832020ab0188f,0xc820078201284a,0x3541524027352bd,0xd435000060cf,0x8027af82709c27,0xb002a0a82702ebf,0xa8270987c076c1,0xb0c2609c2a09ec2,0x1f43209ec409c0b,0x80570785702456,0x2836af45515457,0x7656fb14570a457,0x2c0b158360d856,0x35c2615ec715ec6,0xaabb09827af027,0x98d8b181d0742a,0xcc80041d074d9,0x78260981d2d4da,0x36cdbb20db07826,0x6c260c82a0a832,0x4e04c1e0481b,0x36cdb]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_13 : List (List Nat) := [[w119,w155,w185,w227,w259,w284],[w155,w185,w237,w259,w284],[w134,w155,w185,w227,w259,w284],[w134,w155,w185,w259,w284],[w79,w155,w173,w185,w227,w259,w284],[w79,w155,w185,w227,w256,w259,w284],[w22,w79,w155,w185,w227,w259,w284],[w43,w79,w155,w185,w227,w259,w284],[w5,w79,w155,w185,w227,w284],[w79,w155,w185,w227,w259,w302],[w79,w155,w185,w227,w283,w284],[w155,w173,w185,w209,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_13 : LevelN true n73_T 6 n73_d6_13 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x80c51986607401,0xa82a080b607403,0x3304c1212c32,0xdc3702937020,0x9181d0801d07400,0xb24dc080260981d,0x741d0741d370dc,0x741d0741d0a81d,0x374dd3741d0741d,0xa82a0a82a374dd,0x374dd0982609826,0xa82a374dd376ca,0x374dd374dd0a82a,0x37805374dd374dd,0x80320782001ccf,0x5c161148f2e41d,0x268320004110426,0x74000009a26829,0xc81d0741d0741d,0xb3acd09832b32cb,0x9acf098450989a,0x2689a2682609845,0xc81d0741d0749a,0xb3c2609ad10cad0,0xb489a2682609826,0x741d0749a2689a,0x741d0741d0741d,0x989a2689a2689a,0x26826b4c2609826,0x2689a2689ab509a,0x76d50749a2689a,0x9ed6074320a820,0x76cb0a80cb5c26,0x1141db66d80742a,0x742ab681d09c26,0x32dc11445b6c1d,0x7432b741db302a,0xc82a09827075a8,0x9c691a46909ede,0x1144538026b7c69,0x1a41e3886938427,0x4ed3b34691a469,0xb806991ddb1a413,0x78360d80a0d8e3,0xdac9080360dac8,0xb38360daca15436,0xd8290d8090dad4,0x775dc0d8360dae1,0x158360d8360da48,0x15ae20300cb8056,0x1906439064b8c56,0xa9c45192cf11464,0x190641146477864,0x11464192e411464,0x398e5b8845b96de,0x8c1d080e539445,0x1aee6]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_14 : List (List Nat) := [[w40,w155,w173,w185,w227,w259,w284],[w40,w155,w185,w227,w259,w284],[w43,w155,w173,w185,w259,w284],[w155,w173,w185,w227,w259,w279,w284],[w61,w155,w173,w185,w227,w259,w284],[w155,w173,w185,w227,w259,w300],[w155,w185,w227,w259,w300],[w155,w173,w185,w256,w259,w284],[w155,w173,w185,w227,w259,w280,w284],[w49,w155,w173,w185,w227,w259,w284],[w155,w173,w185,w227,w259,w302],[w143,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_14 : LevelN true n73_T 6 n73_d6_14 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x8023b9c200806b,0xb8a900c020e428,0x9c270987001c06,0x800008c2300026,0xba2d6a68320c820,0x39c2a0000d04023,0x3a4201f47d3a02a,0x3a8270807d3a420,0xba820098eb3aee9,0x15420b9ee6080ea,0x82e90803208055,0x154200000d036ea,0x650200340d08055,0xc85515432081df,0xa429b5ebfaa69b,0xc8551540d0a429,0x340dbb020bac20,0x154320000d15400,0x34290340d15432,0xa82a0a4290a429,0x1f2ed0a8203b02a,0x802a3b8ed0807c,0x4aebbb82a0a8e7,0xd820bc014bb2ef,0x3c55780200dae8,0x1585715c5604020,0x154550800f03c20,0xbc40d036f008020,0xb86a004470aaf2,0x98080e42b01404,0xb2f30002609c27,0x4ec000002c0b029,0xa82a0aa0f0781e,0xb2d9b06aaa742a,0xa82cbd02c0b02c,0x2f5]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_15 : List (List Nat) := [[w143,w185,w227,w259,w284],[w76,w185,w227,w259,w284],[w155,w180,w185,w227,w256,w259,w284],[w5,w155,w185,w227,w256,w259,w284],[w155,w185,w227,w256,w259,w302],[w6,w155,w185,w256,w259,w284],[w155,w185,w227,w250,w284],[w11,w155,w185,w227,w284],[w139,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w288],[w22,w43,w155,w185,w259,w284],[w22,w155,w185,w227,w259,w280,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_15 : LevelN true n73_T 6 n73_d6_15 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0xa82a83c1e0793b,0xbe6f8bdef60a82a,0xb02c0b2fa0b02c,0x7afb0a82a0b02a,0xb2fd0b02c07afc,0xa82a0a82a0b02c,0xb02c0b02c0aafe,0x741d0b02c0b02c,0x741d0741d0741d,0x148520741d0741d,0xa82a1482a14852,0x1485207b0007aff,0xa82a1485214b01,0x14852148520a82a,0xbfefb1485214852,0xc140ec1303c082a,0xa87cc1f0609c26,0xc2b00bf00ec2708,0xbd01e5c4270987c,0x1543615436bf455,0x40551545508301,0x3c0e03b0a07855,0x1545507b0b15455,0xc345715455c3056,0x78000400e00055,0xa82a1f0201f01e,0xbf82abd4f31f0f2,0xa8f41f29e0a82a,0x982a3d70b1f305,0x5c8f53d42a0a826,0xa82a0aa100781e,0x14c26098260982a,0xa8530a85314c53,0x14c26098260982a,0xa85314c53c3053,0x14c2a0982a0a82a,0x14c5314c5314c53,0x9c2709c2709c53,0xa82a0a82709c27,0x1505409c541502a,0xaa110781e5cc54,0x150541502a0a82a,0x1502a0a8540a854,0x1505415054c3454,0xa0390a85415054,0x11c710142400c02,0x9c2709f0e09808,0x1dc770002609b0f,0xa802a0a82008000,0x7859608077c42db,0xa842a0a82a0a820,0xa4290a6dcb0eae,0x802a03c2a0a829,0xf03f1208311,0xa82a0a80003c29,0xa40f03c2a03c2a,0xbb41e0a8290a429,0x3a02a0a87d3a42a,0xc46ef3dc203d82a,0xc4c12]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_16 : List (List Nat) := [[w22,w49,w155,w185,w227,w259,w284],[w22,w155,w185,w227,w259,w302],[w43,w155,w168,w185,w227,w259,w284],[w43,w123,w155,w185,w227,w259,w284],[w123,w155,w185,w227,w259,w284],[w43,w155,w185,w227,w259,w266,w284],[w43,w155,w185,w190,w227,w259,w284],[w43,w155,w180,w185,w227,w259,w284],[w5,w43,w155,w185,w227,w259,w284],[w43,w155,w185,w227,w259,w302],[w43,w155,w185,w259,w283,w284],[w6,w43,w155,w185,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_16 : LevelN true n73_T 6 n73_d6_16 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0xd83615414c4aee,0x1540e1540d15710,0x340d1545615457,0x154201545578820,0xc571403c0f08313,0xc8322042f07432,0x1047298010b832,0x9c260940701828,0x2f0bc0009827,0xbf160c8320781e,0xc64fa09c32c6317,0x98fc1f4fb1f71a,0x9b080c8323ec32,0xc7010c6c320a827,0xa87dc7f1ec0f1d,0x787d09c2604320,0x800e157160d836,0x5615c571580d,0x801e5d4000400e,0x401ec705508055,0x781e07b22c8410,0x98fe0ab176a41e,0x1f4ff3fc2ac8c26,0xc842a0802a0aade,0x28c320982a400fb,0x807d1f47d0987d,0xc60324007d3ec2a,0x98321f4263d42a,0x1f71d1f6a33d0f4,0x3d322]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_17 : List (List Nat) := [[w35,w155,w185,w227,w259,w284],[w155,w185,w255,w259,w284],[w45,w155,w185,w227,w259,w284],[w45,w155,w185,w259,w284],[w155,w185,w227,w259,w301],[w155,w180,w185,w227,w280,w284],[w155,w180,w185,w227,w259,w302],[w6,w155,w180,w185,w227,w284],[w151,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w280,w302],[w155,w185,w225,w227,w259,w284],[w156,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_17 : LevelN true n73_T 6 n73_d6_17 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x34c030084d12c26,0x1944e0c82a0a832,0x1b06c2602c0a,0x9820080001e87a,0x987ac902619465,0xa82078d9808325,0x982a0a82a0a82a,0x2642609826ac426,0xa82a0a89926499,0x26426098262642a,0xa89926499c9899,0x2642a0a82a0a82a,0x264992649926499,0x407270741d0c899,0x41103099020400e,0x28ca3000fa05c16,0x80329d2620c800,0x98a3ca03208302,0x28ca328c2609826,0x1f72a0cb290c8a3,0x9826098200cb02,0x80a328ca328c26,0x98260982079199,0x28ca328ca328c26,0xcaca328c2609826,0x28ca328ca328ca3,0x928207959a080a3,0x982609a8a9d664,0x80290a4290a426,0x98260471b08304,0x44570001104426,0xa4260982609800,0x4411044290a429,0x98651941104426,0xcb0270982609905,0x420200990741826,0xd8560441109f2d,0x15ab2798200db24,0xc98551585604c56,0x5056caf2815855,0x831c0801304c56,0x158110445615856,0x9c651972f0472e,0x450b0982707826,0xc94260441143027,0xa826424269da4b,0xc150d098260a82a,0x9d0d4350dcbb1d,0xc804138b300451,0x13434024320a82a,0x78001304c0000c,0xcc02709e8c9341e,0x15c36cc01e5dc4c,0x15c560831307836,0xcc4120485605056,0x785704c5515c55,0xc8000501200057,0x3d0e0341dcc81d,0xcc427cb43207904,0x404eb0551009d0f,0x9c0043d0f00018,0x741d0741d07427,0x741d0741d0741d,0x8066198661981d,0x198270ef1e08306,0x19866ccc661983b,0x1983b09c270ec66,0x198661986619866,0x66]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_18 : List (List Nat) := [[w150,w155,w185,w227,w259,w284],[w150,w185,w227,w259,w284],[w155,w185,w221,w227,w259,w284],[w155,w185,w227,w259,w286],[w5,w49,w155,w185,w227,w284],[w5,w155,w185,w227,w259,w302],[w5,w155,w185,w219,w227,w284],[w118,w155,w185,w227,w259,w284],[w155,w176,w185,w227,w259,w284],[w49,w155,w185,w227,w259,w302],[w154,w155,w185,w227,w259,w302],[w83,w155,w185,w227,w259,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_18 : LevelN true n73_T 6 n73_d6_18 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x2e0030084b13427,0x9c090c82a0a832,0xc1a4510681a,0x6e19b080001a068,0x7e8e9e66693c20,0xb7c1f1a42709c69,0x1a3341a0681a068,0x81b866c1f09f35,0x9c1fce738cdf36,0x1a068b7c1f09c27,0xc7c20c1c201a068,0x1a06807c6809c1f,0xcec1f1a0681a33a,0x1a06807c2709c27,0x1a0681a0681a068,0x39030773c07432,0x44b3d0802004111,0x61103f01540427,0x9c270011244800,0x9a250081e767420,0x1582709c56a3e7a,0xc24200a4290a429,0x1581309c56c8020,0x131580004c13,0xa4291582709c56,0x4c2704c130a429,0x9f2c0982704c13,0x1a51409d1309827,0x4f3e0991509869,0xd85715d1608013,0x15b3acd0570db33,0x15f3d1545515c11,0x7a0200441115c12,0x15c560830ab8057,0x15f3f04c1315820,0xcd42709c2704f40,0xa82609d1709b3b,0x78691a51809c2a,0x4d1a09919cfc26,0x144d00044e09813,0x12c320a82a0c804,0x140500003302c0a,0x9a919481e07800,0xc850d045014026,0x367c0c81dd081d,0x40d040980f4411b,0x47032000ea05c16,0x78000011c47029,0x991cd0f3e09832,0xd8361591c47026,0x154551581215b41,0x50120001115b43,0x1581ebc01e5e400,0x158140505608056,0x401004030a41e,0x94c040000000400,0x15c5715b4415455,0x7a41e004040d856,0xa436a4e577a81e,0xa429004010d829,0x100400836,0x15436004010d800,0x1583615c36d1436,0x78360d83600436,0xd8360d836961eb,0xa7460a40401029,41]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_19 : List (List Nat) := [[w155,w185,w219,w227,w259,w302],[w155,w185,w227,w259,w283,w302],[w6,w155,w185,w227,w259,w302],[w26,w155,w185,w227,w259,w302],[w155,w185,w226,w227,w259,w302],[w27,w155,w185,w227,w259,w302],[w155,w185,w227,w258,w259,w302],[w155,w185,w227,w258,w302],[w12,w155,w185,w227,w259,w302],[w12,w155,w185,w227,w302],[w20,w155,w185,w227,w259,w284],[w155,w185,w227,w254,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_19 : LevelN true n73_T 6 n73_d6_19 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0xdb470d8567b17e,0xd205607856b1856,0xcfc5615b4915820,0x605505c5605415,0x15855d28560a456,0x7b57fd2c5615456,0x1574cb885715659,0xd38550d8550db4d,0x1574f15420c8455,0x5816d405507855,0x154181545515855,0x15f51154171b855,0xd8571542915752,0x805707857d4c36,0x15c570585505456,0xd575415c570a429,0x15ea59fa5a7b980,0x5c1715f2ec8b0b,0x214851585515456,0xd5c360d85515f56,0x58550805507855,0xd60550a45505455,0x601815ab67bd81,0xd64561585515455,0xdb5a0da537c182,0xf0000d9fe5b,0x40290340d0781e,0x3c551585715c56,0xa429154290a455,0xfd6c360d855,0x15c550385503400,0x7c5830345515855,0x7855d18291565c,0xa4551545503c0f,0x610290a75d0a75c,0x15836d7836159f2,0x4c0004456b1eb8,0x4456d001e04400,0xd835f1585515811,0xd5b5115855d8456,0x1581415b5c0a456,0xa4561582915813,0x7cc1e079855eb62,0x15a94a026d97612,0xa4290a456d9363,0x441ec501ebc429,0x441104411d0011,0x15b68d9f66d9456,0xd74290a4290a429,0xd83615c13d8829,0x15c110000004f69,0x1581215f6a15455,0x15c57a99f461811,0x4c1e04c57cbee3,0x15b5915c57d2c13,0x15c2915857d8829,0x4c1304f6c15f6b,0xa76e15f6d15f2f,0x781e61d7b04762,0xa56819ba5e84df5,0x7af20a4290a429,0xa41304c1307b15,0x808f098290a429,0x1c06240200781e,0x12302c0a244d4,0x98320c8002acab,0xdbc26098abd1c26,0x410320c81d0781d,0x78260782609826,0x390f4390ed210e,0x14c260982603d10,0x12404c1e04853,0x4390e]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_20 : List (List Nat) := [[w24,w155,w185,w227,w259,w284],[w153,w155,w185,w227,w259,w284],[w153,w185,w227,w259,w284],[w82,w185,w227,w259,w284],[w155,w184,w185,w227,w259,w284],[w52,w155,w185,w227,w259,w284],[w148,w155,w185,w227,w259,w284],[w155,w185,w187,w227,w259,w284],[w155,w181,w185,w227,w259,w284],[w155,w185,w227,w259,w287],[w131,w155,w185,w227,w259,w284],[w155,w185,w193,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_20 : LevelN true n73_T 6 n73_d6_20 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x40c26dc01d07420,0x49254480f03901,0xa5110800049813,0xc8200000044511,0x447494442009826,0x781e080960a911,0x24082452701420,0x30642404010027,0x6858a0006018000,0xa82a0a82a859f8,0x1902709c2719043,0x1806018060b9043,0xdcb710a82a1834c,0xa82a0a82add373,0xb904309c2709c43,0xa82a1806018060,0x10c2709c430a82a,0x180601834d18060,0xa82a0a8600a82a,0x180601806018060,0x741d0741d18060,0x741d0741d0741d,0x17c5f0741d0741d,0xa82a0a82a17c5f,0x17c5f1282709c4a,0x17c2a17c5f17f4e,0x17c5f17c5f0a82a,0x742017c5f17c5f,0x4782ab942707775,0x8125264990a80d,0x14404eb04410,0x11f47c2947c20,0x9c200a82a0a800,0x47d1fd3d1f08027,0xdd81d0741e0a82a,0x35244a4104a02a,0x4a800045103f014,0x9c270a82a0012a,0x9d2a4ab504a81e,0x23c200781e08090,0x2592b024bb01c06,0x68c002a8aa0000c,0xd4c2709c320c9fa,0x781dddc1e630aa,0x78320c8274401d,0x4711b0782709c27,0x4a0110790403c0e,0x78000505415027,0x46d1b0a51b,0x7ec200777807420,0x3c0e0810340427,0x4792c044a328c20,0x408294082000014,0x80200800000102,0x635020802709c32,0x4b52d0ca187f1a5,0xa48009c2720032,0x4b52d0c8290a429,0xa48009c2720032,0x203790a4290a429,0x2001705d2d05d2d,0xa81705d2d05c17,0x14200781e08091,0x286f23c082592e,0x25400104410980b,0xa82a8698f00095,0x257570986f1bc26,0x777a0982a0a82a,0xa82a0a9240741e,0x4a00d4bc1e09826,0x41013048fa04130,0x982a0012f4bc00]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_21 : List (List Nat) := [[w155,w174,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_21 : LevelN true n73_T 6 n73_d6_21 :=
  levelStep_fast (nl := 585) (nx := n73_x5) (hintWords 1024 6 [0x9aba0777b07420,0x411e4c40d4942a,0x80003a81304903,0x4c9320a532,0x4c820098260a82a,0xa82a]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6 : List (List Nat) := ((((n73_d6_0 ++ n73_d6_1) ++ (n73_d6_2 ++ (n73_d6_3 ++ n73_d6_4))) ++ ((n73_d6_5 ++ (n73_d6_6 ++ n73_d6_7)) ++ (n73_d6_8 ++ (n73_d6_9 ++ n73_d6_10)))) ++ (((n73_d6_11 ++ n73_d6_12) ++ (n73_d6_13 ++ (n73_d6_14 ++ n73_d6_15))) ++ ((n73_d6_16 ++ (n73_d6_17 ++ n73_d6_18)) ++ (n73_d6_19 ++ (n73_d6_20 ++ n73_d6_21)))))
theorem n73_l6 : LevelN true n73_T 6 n73_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l6_0 n73_l6_1) (LevelN_append n73_l6_2 (LevelN_append n73_l6_3 n73_l6_4))) (LevelN_append (LevelN_append n73_l6_5 (LevelN_append n73_l6_6 n73_l6_7)) (LevelN_append n73_l6_8 (LevelN_append n73_l6_9 n73_l6_10)))) (LevelN_append (LevelN_append (LevelN_append n73_l6_11 n73_l6_12) (LevelN_append n73_l6_13 (LevelN_append n73_l6_14 n73_l6_15))) (LevelN_append (LevelN_append n73_l6_16 (LevelN_append n73_l6_17 n73_l6_18)) (LevelN_append n73_l6_19 (LevelN_append n73_l6_20 n73_l6_21)))))
def n73_x6 := toC16 n73_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len6 : 253 = n73_d6.length := by decide +kernel
def n73_d7_0 : List (List Nat) := [[w115,w155,w185,w227,w259,w284],[w155,w185,w218,w227,w259,w284],[w32,w155,w185,w227,w259,w284],[w64,w155,w185,w227,w259,w284],[w128,w155,w185,w227,w259,w284],[w155,w185,w227,w249,w259,w284],[w15,w155,w185,w227,w259,w284],[w71,w155,w185,w227,w259,w284],[w146,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w278,w284],[w3,w155,w185,w227,w259,w284],[w79,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_0 : LevelN true n73_T 7 n73_d7_0 :=
  levelStep_fast (nl := 253) (nx := n73_x6) (hintWords 512 7 [0x80081d0e80e6933,0x4e26e2a100aa6d35,0x4e84e2013ce44c20,0x4f0033b008000226,0x740000008040201,0x4f83a1d9a4ce7a1d,0x7685410ed003b3f,0x800201008043b43,0x51c4146105144144,0x4034900d200201,0x69b4ca5d280201,0x40201008040201,0x743a1d0ecf43a1d,0x743a1d0e874081d,0x83a1d0e8769c1d,0x53c3a030e8080402,0x7aa41ea887aa01e,0x7404020154c0402,0x743a2a0e8743b54,0x744e1d0e8744c1d,0x8040201000041d,0xab157ab5540002,0x80402010080402,0x78041d0e8066933,0x572b62a0f0aab559,0x7abe27af5744c1e,0x76213586c027,0x4cc00030180c0603,0x592c61d0e8743b34,0x5a03b67b3076ca1d,0x5a806030180ed21d,0x7ada1eb607ad61e,0xc076f01db80603,0xee772b8dc00603,0xc06030180c0603,0x74021d0e8083a1d,0x5d03a1d0e8a83a1d,0x743a1d138743a1d,0x5d4081d020000826,0x740000020100804,0x76c61d0e8743a1d,0x743a1d0e8743b76,0x800804020103a1d,0x5e84179105e04177,0x5f00804025ec0804,0x100804025fefd7d,0x1c542a020100804,0x60ab232c0e026a32,0x6104c32040743b83,0x6230e27196184f85,0x171405000171226,0x5028140b8b,0x76ec1db20767f3e,0x6303a1d150a8541d,0x140b8f0ee383b8d,0x640642a150c80a05,0x17280502e4f2591,0x6586595150c80a05,0x140a05028140a2a,0x743a1d0e8740a05,0x743a1d0e874541d,0x183a1d0e8743a08,0xa8542a150180c06,0x743a1d0e8772e1d,0x180d9ccde6b3398,0x740e1d030180d9d,0x180c06150a8542a,0x743b9e130743a06,0x183a1dcf89c3a1d,0xc06030180c00,0x14542a030180c06,0xa8542ad00a8542a,0xa8542a030743ba1,0xe26150a85427,0x50000070381c0e07,0x743a2a15076ca1d,0x77461dd10a83a1d,0xa8542a0381c0e07,0x1c0fa7d3697482a,0xa8542a0381c0fa8,0x1c0e07038ab522a,0x183a1d0381c0e07,0x743a1dd50743a1d,0x743a1d028743bab,0x10260e8743a27,0x740008040201008,0x743a1d0e8743b41,0x6b03a2a0e8743a1d,0x2010080e8743a1d,0x6bb5a32150a86408,0x2011b10402361af,0x20102a190a86408,0x981008040201008,0x9b6426130981626,0xa84c26136cc4c26,0x303a1dda0985426,0x241209048240009,0x76cf66a70768400,0x77581dd10771b8c,0x243a1d130984c1d,0x6e36fb6da8241209,0x6e41209130984c26,0x984c26130241209,0x241209048244dba,0x743a1d0e8241209,0x983a1d0e8743a1d,0x74181d0e8743a1d,0x6f779bb05028140a,0x984e2713efc4dbe,0x743a1d0e877801d,0x28140ae102815c1,0x7786261389c4e26,0xa83a1d0e8743bc4,0x74161d05028140a,0x28000a05028140a,0x984c0005028140a,0x9c4fc51389c4e09,0x9c54271389f8c27,0x2c141d0ef1c4e2a,0x160b0582c1600,0x68c3b8e0eda03b43,0x743a1d0e8984c1d,0x727900b0582c1626,0x2c4c271389b97ca,0x7344c0b0582f980b,0x2c160b1309c4e27,0x743a0b0582c160b,0x743bce0e8743a0a,0xa83a1d0e8779e1d,0x74ba21d0e8743bd0,0x301800060243a1d,0x743a1d00030180c,0x743b8f0e876d21d,0x743a1d0e8743a1d,0x74c180c060304c1d,0x984c261375babd4,0x3019d8060304dd7,0x984c26ec8984c0c,0x30180c06030180c,12]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_1 : List (List Nat) := [[w155,w173,w185,w227,w259,w284],[w155,w185,w227,w256,w259,w284],[w22,w155,w185,w227,w259,w284],[w43,w155,w185,w227,w259,w284],[w155,w180,w185,w227,w259,w284],[w155,w185,w227,w259,w280,w284],[w5,w155,w185,w227,w259,w284],[w49,w155,w185,w227,w259,w284],[w155,w185,w227,w259,w302],[w155,w185,w219,w227,w259,w284],[w155,w185,w227,w259,w283,w284],[w6,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_1 : LevelN true n73_T 7 n73_d7_1 :=
  levelStep_fast (nl := 253) (nx := n73_x6) (hintWords 1024 6 [0x771db075da4d420,0x816a53c2007420,0x6edb50c82a0a832,0x340d0340d74dc8,0x41dd0c80f0a82a,0x9c2009dde09820,0x7800d0000d099df,0x340d0340d7840d,0xa82a7882a00000,0x81e3081dd0c82a,0x340d7940d035e4,0x342a0c82a0c80d,0x340d0340d0340d,0xa9770781e5100d,0xa9e60a82a0a82a,0xa82a0a81d0a9e7,0x725bc6d9e80a81d,0xa80e0380e039d4,0xa82a0a82a0a9e2,0x7a81e7a42a0402a,0x380e7ac0e0381e,0xa82a0a80f0a80e,0x380e0a9ec0a82a,0x7b4260a82a0380e,0x7b8270a82a0a82a,0x380e0000e0a82a,0x380e0000e0380e,0x742a0a82a0380e,0xa82a7bc2a0742a,0xa82a0382a0a80d,0x982a0a82a09c2a,0x7c00f0a80f0000f,0x3c0f03c0f,0xa82a0816b54020,0x755ca6f5b70a82a,0xa82a03c0f03c0f,0x802a7c42a0a82a,0x7d00f03df3081f2,0xa82a0a80f03c0f,0x3c0f03c0f03c2a,0x7d5590c80f03c0f,0xa9f77d81d0c81d,0xc80d774320382a,0x7e4270c8277e026,0x40100400004026,0x781e5140004010,0x6e0320a82a0c978,0x4010041d672dbe,0xa82a0a9dd0c810,0x79fb079fa0a9f1,0x4010041fc04010,0xa9fe0c9fd0a832,0x40100401004010,0x74260982604010,0x54420074267fc26,0x6b5a4665900816c,0x9826099bf09826,0x98260441104411,0xa8260982609813,0x804260982a09a00,0x110502609a02,0x441180c1109811,0x7a4200000004411,0x9826810267e820,0x814110442609826,0x98260981104411,0x44110442681826,0x44110441104411,0x645790781e51811,0x9c27099ae6959a,0x9c1d09e0709c26,0x48120481d09c27,0x981e7c81e78c12,0x982609c2709a04,0x820120482605026,0x9c270981204812,0x9c2a09e0909c26,0x48120482a09c27,0x481209c1309c12,0x48120001204812,0x9c270001204812,0x74278281d09c27,0x98268320b09c27,0x9c2a09c2709c11,0x482709e0d09c2a,0x8381309c1300013,0x4c1304c13,0x66d920816d54820,0x9c2709c266bda6,0x4c1304c1375c26,0x98267ec207a820,0x4c2683c2609c27,0x981304c1384013,0x4c2609c2709e11,0x4c1304c1304c13,0x98260981304c13,0x9a120981d0981d,0xa8260982604826,0x982684c260a826,0x50140500005011,0x781e51c0005014,0x99b069d9c64d7a,0x50140502609826,0x981e7cc1e79014,0x9a0f0982609826,0x50140521405014,0x50140982609826,0x50140501405014,0x5ed6f5b95352548,0x709b96c5a867594,0x858290a615761cc,0x822057f1f47ade5,0x85c000000085210,0xa42986e1a86618,0x87c290a61e8761c,0x997c5c15552a20,0x9a210981d09826,0x98320a82a0c81d,0x54267342609826,0x98260981505415,0xc82609a2309a22,0x9826098320a82a,0x85c150542684426,0x5c260981505415,0x5400054180a82a,0xa8000541505415,0xa82a098260982a,0x54150541505415,0x5f5715594b05415,0xa82a0a82a6542a,0x7642609c2709c26,0x742a8942a8902a,0x8982a0742a0a82a,0xa82a0581605816,0x9c267f42a0a82a,0xa82a89c2a09827,0x58168a02a0a82a,0xa82a0581605a18,0xa82a0a82a0a826,0x5816058160a818,0x582a05c2a05816,0x58000581605816,0x9c000581605816,0x9c1d09c1d09c27,0x9e2a09c2709e29,0x542609a2b09c27,0x5c0005c160a82a,0x5c1705e2c05c27,0x5c9575300000017,0x6a42a0a9960c97e,0x9c2709dba09832,0xc81705c1705c26,0x99fe0c82a7b02a,0x5c2609c2709e06,0x981705c1786417,0x982a0a82a0a826,0x5c1705c1705c17,0x5c1705c17]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_2 : List (List Nat) := [[w26,w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_2 : LevelN true n73_T 7 n73_d7_2 :=
  levelStep_fast (nl := 253) (nx := n73_x6) (hintWords 1024 6 [0x742a0742a0a82a,0x8b82a0a82a8b42a,0xa82a8bc2a0a82a,0x180542a0a816,0x180601806018,0xa82a5fd735614d,0x99c3098260a82a,0x60180601809826,0x98260a82a0a82a,0x621a0601809826,0xa82a0a82a06018,0x6018060260a82a,0x180601806018]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7 : List (List Nat) := (n73_d7_0 ++ (n73_d7_1 ++ n73_d7_2))
theorem n73_l7 : LevelN true n73_T 7 n73_d7 := (LevelN_append n73_l7_0 (LevelN_append n73_l7_1 n73_l7_2))
def n73_x7 := toC16 n73_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len7 : 25 = n73_d7.length := by decide +kernel
def n73_d8_0 : List (List Nat) := [[w155,w185,w227,w259,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l8_0 : LevelN true n73_T 8 n73_d8_0 :=
  levelStep_fast (nl := 25) (nx := n73_x7) (hintWords 512 7 [0x4e671379b4d66933,0x13e9ecf2773a,0x50e8541a04fc0000,0x28e000051a8b44,0x2974aa4d200000,0]) n73_cfg n73_l7 n73_len7 rfl (by decide +kernel)
def n73_d8 : List (List Nat) := n73_d8_0
theorem n73_l8 : LevelN true n73_T 8 n73_d8 := n73_l8_0
def n73_x8 := toC16 n73_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len8 : 1 = n73_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 9 :=
  lowSearch n73_B n73_l8 (by decide +kernel)

def n74_T : Nat := 0x772f642c222f202c
def n74_R : List Nat := [0,1,2,3,4,5]
def n74_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16),(5,10,42)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0xffffffff00000000,9,[0,1,2,3,4],false) :=
  mkSlice (w := 32) n74_B n73_B n73_L (by decide +kernel)
def n74_Z : List SliceD := [(0xffffffff00000000,9,[0,1,2,3,4],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n74_s0
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[2,3,5,13,16,18,19,21,25,35,37,42,45,46,60,62],[0,1,4,7,9,10,20,23,24,26,27,28,33,44,52,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [4,8,32,0x2000,0x10000,0x40000,0x80000,0x200000,0x2000000,0x800000000,0x2000000000,0x40000000000,0x200000000000,0x400000000000,0x1000000000000000,0x4000000000000000]
def n74_QM : List Nat := [1,2,16,0x80,0x200,0x400,0x100000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x200000000,0x100000000000,0x10000000000000,0x800000000000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d9_0 : List (List Nat) := [[w155,w185,w227,w259,w284,w305]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l9_0 : LevelN true n74_T 9 n74_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x289207181040005,0x8249140f38d30b,0x617595513082082,0x821047030db699,0x9238a181f79d082,0x82a279a5082082,0x82082082082]) n74_cfg (LevelN_nil true n74_T 8) rfl rfl (by decide +kernel)
def n74_d9 : List (List Nat) := n74_d9_0
theorem n74_l9 : LevelN true n74_T 9 n74_d9 := n74_l9_0
def n74_x9 := toC16 n74_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len9 : 1 = n74_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 10 :=
  lowSearch n74_B n74_l9 (by decide +kernel)


def raw : Nat := 8588193155133677612
def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n74_T) (V := 12) (p0 := 2) (p1 := 6) (p2 := 46) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n74_B n74_L h hlt

end PEqualNP.Outside.V_meta_127562__k12

theorem PEqualNP.Outside.V_meta_127562__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8588193155133677612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8588193155133677612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127562__k12.upper, PEqualNP.Outside.V_meta_127562__k12.lower⟩
