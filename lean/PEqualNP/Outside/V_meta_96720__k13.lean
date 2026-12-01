import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96720__k13_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
def mk128 (hi lo : Nat) : Nat := hi * 2^64 + lo
def dup64 (x : Nat) : Nat := mk128 x x
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := mk128 0xffffffffffffffff 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => dup64 0xaaaaaaaaaaaaaaaa
  | 1 => dup64 0xcccccccccccccccc
  | 2 => dup64 0xf0f0f0f0f0f0f0f0
  | 3 => dup64 0xff00ff00ff00ff00
  | 4 => dup64 0xffff0000ffff0000
  | 5 => dup64 0xffffffff00000000
  | _ => mk128 0xffffffffffffffff 0
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 128 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this
def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 128) := by
  by_cases h : n < 128
  · have : ∀ r : Fin 128, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 128 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 128)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 128) : sepStep ub pm acc w < 2 ^ 128 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 128) :
    sepFold ub pm acc l < 2 ^ 128 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 128
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 128) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 128 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 128 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 128 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 128 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 128 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) : List (Nat × Nat × Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1, pm.2, m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : (sepPair u T posRows rest).any (fun r => sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb) = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm, m⟩, hmem, hf⟩ := List.any_eq_true.mp h
  simp only [sepPair, List.mem_filterMap] at hmem
  obtain ⟨⟨p', pm'⟩, hp', hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0, Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm' = pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest = m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hpm_eq1; subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p', pm') hp'
    simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z, Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z, Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2 ≠ 0 := by intro hz; change !(Nat.beq m2 0) = true at hf; rw [hz, Nat.beq_refl] at hf; exact Bool.noConfusion hf
        have hex : ∃ n, m2.testBit n = true := by
          by_contra hnone; apply hnz; apply Nat.eq_of_testBit_eq; intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n, hb⟩)
        obtain ⟨n, hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 128 := by
          have hb0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 128 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 128 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 128 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 128 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit; exact Bool.noConfusion hn_bit
        have ⟨hm1, hb_ok⟩ : m1.testBit n = true ∧ (!kb || same u (p', n) b) = true := by
          cases kb
          · exact ⟨hn_bit, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hn_bit; exact ⟨h1, by simp [h2]⟩
        have ⟨hm0, ha_ok⟩ : m0.testBit n = true ∧ (!ka || same u (p', n) a) = true := by
          cases ka
          · exact ⟨hm1, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hm1; exact ⟨h1, by simp [h2]⟩
        obtain ⟨hmB, hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt, hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor, full_testBit, decide_eq_true hn128, Bool.true_xor, Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p', n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn128, hp2, hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p', n) = true := by
          simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z, Bool.cond_true] at hf; cases hf
    · rw [h0z, Bool.cond_true] at hf; cases hf
  · rw [hm0, Bool.cond_true] at hfm; cases hfm
abbrev PCutV := CutV × Nat × Bool × Bool × Nat × Nat
def prepCuts (u : Bool) (shCuts : List CutV) (rest : List Nat) (a b : Nat) : List PCutV :=
  shCuts.filterMap fun c =>
    bif rest.all (av u c.1 c.2.2.2) then
      some (c, sumc c.1 rest, av u c.1 c.2.2.2 a, av u c.1 c.2.2.2 b, cn c.1 a, cn c.1 b)
    else none
def pCutEval (u : Bool) (k z : Nat) (ka kb : Bool) (pc : PCutV) : Bool :=
  let c := pc.1
  let sr := pc.2.1
  let ava := pc.2.2.1
  let avb := pc.2.2.2.1
  let ca := pc.2.2.2.2.1
  let cb := pc.2.2.2.2.2
  (!ka || ava) && (!kb || avb) &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0))))
  else ava && avb &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0)))))
theorem pCutEval_sound {u k rest a b z ka kb} {shCuts : List CutV}
    (h : (prepCuts u shCuts rest a b).any (pCutEval u k z ka kb) = true) :
    ∃ c ∈ shCuts, cutEval u k rest a b z ka kb c = true := by
  obtain ⟨pc, hmem, hpe⟩ := List.any_eq_true.mp h
  simp only [prepCuts, List.mem_filterMap] at hmem
  obtain ⟨c, hc, hfm⟩ := hmem
  cases hall : rest.all (av u c.1 c.2.2.2)
  · rw [hall, Bool.cond_false] at hfm; cases hfm
  · rw [hall, Bool.cond_true] at hfm
    have heq := Option.some.inj hfm
    subst heq
    refine ⟨c, hc, ?_⟩
    unfold cutEval
    rw [hall, Bool.true_and]
    dsimp only [pCutEval] at hpe
    have hka : keepB u c.1 c.2.2.2 ka a = (!ka || av u c.1 c.2.2.2 a) := by cases ka <;> rfl
    have hkb : keepB u c.1 c.2.2.2 kb b = (!kb || av u c.1 c.2.2.2 b) := by cases kb <;> rfl
    have hca : keepC c.1 ka a = (bif ka then cn c.1 a else 0) := by cases ka <;> rfl
    have hcb : keepC c.1 kb b = (bif kb then cn c.1 b else 0) := by cases kb <;> rfl
    rw [hka, hkb, hca, hcb]
    exact hpe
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n, own v p n → v ∈ P ∧ bit p v = true ∧ bit n v = false) ∧
    (∀ v w p n, own v p n → own w p n → v = w) ∧
    (∀ v p n p' n', own v p n → own v p' n' → own v p n') ∧
    (∀ v ∈ P, ∀ p n, bit p T = true → bit n T = false →
      bit p v = true → bit n v = false →
      (∀ u ∈ S, u ≠ v → ¬(bit p u = true ∧ bit n u = false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m, ∀ c : Fin m, KWIndep S T (S.filter fun v => col v = c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n => v = a ∧ bit p a = true ∧ bit n a = false, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  · intro v hv p n _ _ hp hn _; rw [Finset.mem_singleton.mp hv] at *; exact ⟨rfl, hp, hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d = 0 ∨ d = 1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a = true ∧ bit n a = false)) (hb : ¬(bit p b = true ∧ bit n b = false)) :
    ¬(bit p (bin d a b) = true ∧ bit n (bin d a b) = false) := by
  rw [bit_bin, bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d = 0 ∨ d = 1)
    (haP : a ∉ P) (hbP : b ∉ P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨own, hval, huniq, hrect, ?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h => haP (h ▸ hv))
    · exact honly b (by simp) (fun h => hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q ⊆ P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨fun v p n => v ∈ Q ∧ own v p n, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨hvQ, ho⟩; exact ⟨hvQ, (hval v p n ho).2⟩
  · rintro v w p n ⟨_, ho1⟩ ⟨_, ho2⟩; exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ, ho1⟩ ⟨_, ho2⟩; exact ⟨hvQ, hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly; exact ⟨hvQ, hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (haU : a ∉ U) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  have hPU : P'.erase (bin d a b) ⊆ U := by
    intro v hv; obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n => if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)
  have pick_not : ∀ p n, pick p n ∉ P'.erase (bin d a b) := by
    intro p n hm; have := hPU hm; simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ P'.erase (bin d a b) ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = pick p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), (hval' v p n ho).2⟩
    · obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick]; split <;> split <;> simp, ?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, ?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at e2 ⊢; exact e2
      · rw [if_neg hd0] at e1 ⊢; exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => haU (h ▸ hu))
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, ?_⟩
      simp only [pick]; rcases d01 with rfl | rfl <;> simp [hpv, hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
        have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
        obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz, ?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2, ?_⟩
        have hvU : v ∈ U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h => haU (h ▸ hvU))) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q ⊆ U := by
    intro v hv
    obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b ∉ Q := fun hb => hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n => if d = 0 then bit n a = true else bit p a = false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ Q ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = b ∧ pickB p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv, (hval' v p n ho).2⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv'; exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw'; exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1, hpb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hpb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, e1, ?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hpb2 ⊢; exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢; exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
      have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, rfl, ?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ, ?_⟩
      have hvU : v ∈ U := hQU hvQ
      have hva : v ≠ a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k + 2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun c => ?_⟩
    have hc0 : c.val = 0 := by have := c.isLt; simp at this; omega
    have hfilt : ({T} : Finset Sig).filter (fun _ => (⟨0, by simp⟩ : Fin (0 + 2 - ({T} : Finset Sig).card)) = c) = {T} := by
      ext v; simp [Fin.ext_iff, hc0]
    rw [hfilt]; exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d = 0 ∨ d = 1 := by rcases hd with h | ⟨h, _⟩; omega; exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k + 1 := live_size tail
    obtain ⟨col', hcol'⟩ := ih
    have hm'_eq : k + 2 - (insert (bin d a b) U).card = k + 1 - U.card := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card = U.card := by rw [hS]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨k + 2 - (insert (bin d a b) U).card + 1, by omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card + 1
        · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
            constructor
            · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
              · dsimp at hv; omega
              · exact h2
              · dsimp at hv; have := (col' v).isLt; omega
            · rintro rfl; simp [hab.symm]
          rw [hfilt]; exact kwIndep_singleton _ T b
        · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
          let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
          let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcb hvcol.symm
            simp only [hva, hvb, ↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS), hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert b ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hva : v = a
              · subst hva; simp at hvcol; exact absurd hvcol.symm hca
              · by_cases hvb : v = b
                · exact Or.inl hvb
                · simp only [hva, hvb, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hva, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hva, hvz, hv', hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hva, hvb, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b = bin d b a := by rcases d01 with rfl | rfl <;> simp [bin, BitVec.and_comm, BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = b then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = a then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T b
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert a ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hvb : v = b
              · subst hvb; simp at hvcol; exact absurd hvcol.symm hcb
              · by_cases hva : v = a
                · exact Or.inl hva
                · simp only [hvb, hva, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hvb, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hvb, hvz, hv', hvcol⟩)
              · exact ⟨Or.inl rfl, by simp [hab, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hva : v ≠ a := fun h => haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hvb, hva, hvcol]⟩
          rw [hfilt, Finset.insert_comm a b U]
          have hmem' : bin d b a ∈ (insert (bin d b a) U).filter (fun v => col' v = c') := by
            rw [←hcomm]; exact Finset.mem_filter.mpr ⟨by simp, hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm]; exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v => col' v = c')) := by
            rw [←hcomm]; exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1; exact h1
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hvb : v ≠ b := by rintro rfl; simp at hvcol; exact hcb hvcol.symm
            have hva : v ≠ a := by rintro rfl; simp [hab] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hvb, hva, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a ∨ v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, by have := c.isLt; omega⟩
      by_cases hcz : col' (bin d a b) = c'
      · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
          constructor
          · rintro ⟨hvS, hvcol⟩
            by_cases hva : v = a
            · exact Or.inl hva
            · by_cases hvb : v = b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva, hvb, or_self, ↓reduceIte] at hvcol
                have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                exact Or.inr (Or.inr ⟨fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz, hv', hvcol⟩)
            · exact ⟨Or.inl rfl, by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [hczv]⟩
            · have hvU : v ∈ U := hv'.resolve_left hvz
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v => col v = c)
        have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, true_or, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, or_true, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hPU : P ⊆ U := by
          intro v hv; have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h => haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h => hbP (h ▸ hv))
        have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v ≠ a := fun h => haU (h ▸ hvU)
          have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col, hva, hvb, or_self, ↓reduceIte, Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU, Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b) then
    some (a, b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), W a ∈ (l.map W).toFinset ∧
      bit ⟨p, hp⟩ (W a) = true ∧ bit ⟨n, hn⟩ (W a) = false ∧
      ∀ u ∈ (l.map W).toFinset, u ≠ W a → ¬(bit ⟨p, hp⟩ u = true ∧ bit ⟨n, hn⟩ u = false) := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  obtain ⟨v, hv, hpv, hnv⟩ := mono_row_difference run rfl (r := ⟨p, hp⟩) (s := ⟨n, hn⟩)
    (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x = a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv; exact Bool.noConfusion hpv
    · rw [h] at hnv; exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp, hn, hv, by rw [bit_W]; exact hpv, by rw [bit_W]; exact hnv, ?_⟩
  intro u hu hne ⟨hpu, hnu⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu; exact Bool.noConfusion hpu
  · rw [h] at hnu; exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^128)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m, KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v => col v = c))
    {q : KwD} (hT : kwOK T q = true) {a b : Nat} (he : kwEdgeF l q = some (a, b)) :
    col (W a) ≠ col (W b) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1) && only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1) && only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩ := hchk
    obtain ⟨hp, hna, haM, hpa1, hna1, ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa, hn, _, hpa2, hna2, ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_, hnb, hbM, hpb1, hnb1, ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb, _, _, hpb2, hnb2, ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own, _, huniq, hrect, hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨haM, rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨hbM, hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t2) (by rw [bit_W]; exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1, hp⟩ ⟨q.2.2.2.2.1, hnb⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2, hpb⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t3) (by rw [bit_W]; exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwK3 kwAt l e0 e1 e2 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none => rw [r0, r1] at h; cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt; have c1 := (col (W p0.2)).isLt; have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val ≠ (col (W p0.1)).val := fun e => d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3), kwEdgeF l (kwAt e4), kwEdgeF l (kwAt e5) with
  | some (a, b), some (a1, c), some (a2, d), some (b1, c1), some (b2, d1), some (c2, d2) =>
    Nat.beq a a1 && Nat.beq a a2 && Nat.beq b b1 && Nat.beq b b2 && Nat.beq c c1 && Nat.beq c c2 && Nat.beq d d1 && Nat.beq d d2
  | _, _, _, _, _, _ => false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h3 : kwOK T (kwAt e3) = true) (h4 : kwOK T (kwAt e4) = true) (h5 : kwOK T (kwAt e5) = true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card + 1 = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none => rw [r0, r1] at h; cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none => rw [r0, r1, r2] at h; cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none => rw [r0, r1, r2, r3] at h; cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none => rw [r0, r1, r2, r3, r4] at h; cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none => rw [r0, r1, r2, r3, r4, r5] at h; cases h
  | some p5 =>
    rw [r0, r1, r2, r3, r4, r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2, ←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt; have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt; have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
    have nac : (col (W p0.1)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
    have nad : (col (W p0.1)).val ≠ (col (W p2.2)).val := fun e => d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val ≠ (col (W p2.2)).val := fun e => d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val ≠ (col (W p2.2)).val := fun e => d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = pol v ∧ bit n v = !(pol v)) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns, KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d = 3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d = 2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d = 0 then (if pz then bit n a = false else bit p a = false)
  else if d = 1 then (if pz then bit p a = true else bit n a = true)
  else if d = 2 then (if pz then bit n a = false else bit p a = false)
  else (if pz then bit n a = true else bit p a = true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b) = pz) (hnz : bit n (bin d a b) = !pz) :
    (uPickA d pz a p n → bit p a = uPolA d pz ∧ bit n a = !(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b = uPolB d pz ∧ bit n b = !(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA, uPolA, uPolB, pa, na, pb, nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2 => by assumption, fun h1 h2 => by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _ => true, fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ U ∧ own' v p n) ∨
    (own' z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
  refine ⟨pol, own, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
      · exact ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hvU, hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
    · have hva : v ≠ a := fun h => ha (h ▸ hvU)
      have hvb : v ≠ b := fun h => hb (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [pol, hva, hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp, by simp [pol, hv.1, hv.2]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp, by simp [pol, hab.symm, hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · rw [hv, hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
    · exact Or.inl ⟨hvU, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card = k + 1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact kwLeafU T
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
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig), A ⊆ S ∧ KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n, own0 v p n → v ∈ S \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v)) ∧
      (∀ v w p n, own0 v p n → own0 w p n → v = w) ∧
      (∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n, bit p T = true → bit n T = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∉ U) (hzU : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a}, a, by simp, kwLeafU a, fun v => if v = b then uPolB d pz else pol' v,
    fun v p n => (v ∈ U.erase a ∧ own' v p n) ∨ (own' z p n ∧ v = b ∧ ¬uPickA d pz a p n), ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hnb⟩
    · obtain ⟨hva, hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [hva]⟩, by simp [hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp, by simp [hab.symm]⟩, by simp [hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v ∈ U := Finset.mem_of_mem_erase hv; rw [huniq' v z p n ho1 ho2] at hvU; exact absurd hvU hzU
    · have hwU : w ∈ U := Finset.mem_of_mem_erase hw; rw [←huniq' z w p n ho1 ho2] at hwU; exact absurd hwU hzU
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl, hnb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hnb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, rfl, (uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v, hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right; obtain ⟨_, hpz, hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1, ha1.2]; cases uPolA d pz <;> simp
      · left; exact ⟨b, Or.inr ⟨hv, rfl, hpa⟩⟩
    · by_cases hva : v = a
      · subst hva; right; obtain ⟨_, hpv, hnv⟩ := hval' v p n hv
        rw [hpv, hnv]; cases pol' v <;> simp
      · left; exact ⟨v, Or.inl ⟨Finset.mem_erase.mpr ⟨hva, hvU⟩, hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card = k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU] at hcard; omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_, h⟩ <;> omega
        have hbf : bin d a b = bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a ∉ U := by rw [←hbf]; exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf]; exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card = k + 1 := by rw [←hbf]; omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A, g, hAS', hAg, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z ∈ A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z ⊆ U := by
            intro v hv; obtain ⟨hvz, hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z) = A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g; rw [hAeq]; exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h => haU (hAEU h)) (fun h => hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A' = insert z U \ A := by
            ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU, hva, hvb, hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU, fun h => hvA ⟨fun e => hzU (e ▸ hvU), h⟩⟩
            · rintro ⟨rfl | hvU, hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU), fun e => haU (e ▸ hvU), fun e => hbU (e ▸ hvU), fun h => hvA h.2⟩
          refine ⟨A', g, ?_, hAg', pol0, own0, ?_, huniq0, hrect0, hcov0⟩
          · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv1; simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2; simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho; rw [hsdiff]; exact hval0 v p n ho
        · have hAU : A ⊆ U := fun v hv => (Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e => hzA (e ▸ hv))
          have haA : a ∉ A := fun h => haU (hAU h)
          have hbA : b ∉ A := fun h => hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v ∈ U \ A ∧ own0 v p n) ∨
            (own0 z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
          refine ⟨A, g, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)), hAg,
            pol, own, ?_, ?_, ?_, ?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
            · obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              obtain ⟨_, hpv, hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), hvA⟩, by simp [pol, hva, hvb, hpv, hnv]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, haA⟩, by simp [pol, hv.1, hv.2]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hbA⟩, by simp [pol, hab.symm, hv.1, hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · rw [hv, hw]
            · exact absurd hpa1 hpa2
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv, hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
            · exact Or.inl ⟨hv, hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v, hv⟩ | hg
            · obtain ⟨hvSA, _, _⟩ := hval0 v p n hv
              obtain ⟨hvS', hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
                · exact Or.inl ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
              · exact Or.inl ⟨v, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU, hvA⟩, hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
def findWU (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b && onlyU l q.2.2.2.2.2 q.2.1 b && (Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a, b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1, h2] at heq; cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv; exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^128) (p n : Nat) : findWU l p n < 2^128 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 128
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^128) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨pol, own, H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent, Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩, _⟩, hne⟩ := hchk
      obtain ⟨_, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_, _, oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_, _, ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_, _, ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · rw [hsent, Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
      obtain ⟨hp1, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2, _, oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128),
      (W a ∈ (l.map W).toFinset \ A ∧ own0 (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
      (W a ∈ A ∧ ((bit ⟨p, hp⟩ g = true ∧ bit ⟨n, hn⟩ g = false ∧ ownA (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
                  (bit ⟨p, hp⟩ g = false ∧ bit ⟨n, hn⟩ g = true ∧ ownA (W a) ⟨n, hn⟩ ⟨p, hp⟩))) := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  have huniq : ∀ v ∈ (l.map W).toFinset, bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v → v = W a := by
    intro v hv hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W, bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn) with ⟨v, hv⟩ | hg
  · obtain ⟨hvSA, h1, h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases pol0 v <;> simp
    have hva : v = W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva; exact Or.inl ⟨hvSA, hv⟩
  · cases hpg : bit ⟨p, hp⟩ g <;> cases hng : bit ⟨n, hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v, hv⟩ := hAg.1 ⟨n, hn⟩ ⟨p, hp⟩ hng hpg
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inr ⟨rfl, rfl, hv⟩⟩
    · obtain ⟨v, hv⟩ := hAg.1 ⟨p, hp⟩ ⟨n, hn⟩ hpg hng
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inl ⟨rfl, rfl, hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (hp : kwPolU l q = some a) : W a ∈ A := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, _⟩, t4⟩, t5⟩, _⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk, Bool.cond_false] at hp; cases hp
  · rw [hchk, Bool.cond_true] at hp
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
    obtain ⟨hp1, _, r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2, _, r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1, ho1⟩ | ⟨hA1, _⟩
    · rcases r2 with ⟨_, ho2⟩ | ⟨hA2, _⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x ∈ l, x < 2^128)
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (huniq0 : ∀ v w p n, own0 v p n → own0 w p n → v = w)
    (hrect0 : ∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (he : kwEdgeU l q = some (a, b)) :
    (W a ∈ A) ↔ (W b ∉ A) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hpa_eq⟩, h3⟩, h4⟩, hpb_eq⟩, hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1) ≠ W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee; have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this, Nat.beq_refl] at hne; exact Bool.noConfusion hne
    obtain ⟨hp, hna, ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa, hn, ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_, hnb, rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb, _, rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x ∈ A) (hxe : Nat.testBit x q.1 = Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1, hp⟩ g = true ∧ bit ⟨q.2.2.1, hna⟩ g = false ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩) ∨
              (bit ⟨q.1, hp⟩ g = false ∧ bit ⟨q.2.2.1, hna⟩ g = true ∧ ownA (W x) ⟨q.2.2.1, hna⟩ ⟨q.1, hp⟩))
        (r2 : (bit ⟨q.2.2.2.1, hpa⟩ g = true ∧ bit ⟨q.2.1, hn⟩ g = false ∧ ownA (W x) ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩) ∨
              (bit ⟨q.2.2.2.1, hpa⟩ g = false ∧ bit ⟨q.2.1, hn⟩ g = true ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.2.2.2.1, hpa⟩)),
        (bit ⟨q.1, hp⟩ g = true ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
        (bit ⟨q.1, hp⟩ g = false ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases r2 with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
      · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA, _⟩ | ⟨_, ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA, _⟩ | ⟨_, ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA, _⟩ | ⟨_, rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA, _⟩ | ⟨_, rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1, hp⟩ g = true ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
                  (bit ⟨q.1, hp⟩ g = false ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
        rcases rb1' with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases rb2' with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
        · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1, oa⟩ | ⟨hg1, oa⟩ <;> rcases hb_o with ⟨hg2, ob⟩ | ⟨hg2, ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2; cases hg2
      · rw [hg1] at hg2; cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_, oa1⟩ | ⟨hA, _⟩
      · rcases ra2 with ⟨_, oa2⟩ | ⟨hA, _⟩
        · rcases rb1 with ⟨_, ob1⟩ | ⟨hA, _⟩
          · rcases rb2 with ⟨_, ob2⟩ | ⟨hA, _⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2 && Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0, kwPolU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some a, some b, some (a', b') => Nat.beq a a' && Nat.beq b b'
    | _, _, _ => false
  else
    match kwEdgeU l q0, kwEdgeU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some (a, b), some (b', c), some (c', a') => Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
    | _, _, _ => false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwU1 kwAt l e0 e1 e2 = true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hk_cases : k' + 1 = k ∨ k' = k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol, own, H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅, zero, Finset.empty_subset _, ⟨fun _ => true, fun _ _ _ => False, ?_, ?_, ?_, ?_⟩,
        pol, own, ?_, H.2.2.1, H.2.2.2, ?_⟩
      · intro p n hp _; rw [bit_zero] at hp; cases hp
      · intro _ _ _ h; exact False.elim h
      · intro _ _ _ _ h; exact False.elim h
      · intro _ _ _ _ _ h; exact False.elim h
      · intro v p n ho; obtain ⟨hv, h1, h2⟩ := H.2.1 v p n ho; exact ⟨by simp [hv], h1, h2⟩
      · intro p n hp hn; exact Or.inl (H.1 p n hp hn)
    obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
def hiM : Nat → Nat
  | 0 => dup64 0x2222222222222222
  | 1 => dup64 0x0c0c0c0c0c0c0c0c
  | 2 => dup64 0x00f000f000f000f0
  | 3 => dup64 0x0000ff000000ff00
  | 4 => dup64 0x00000000ffff0000
  | _ => mk128 0 0xffffffff00000000
def loM : Nat → Nat
  | 0 => dup64 0x4444444444444444
  | 1 => dup64 0x3030303030303030
  | 2 => dup64 0x0f000f000f000f00
  | 3 => dup64 0x00ff000000ff0000
  | 4 => dup64 0x0000ffff00000000
  | _ => mk128 0x00000000ffffffff 0
def keM : Nat → Nat
  | 0 => dup64 0x9999999999999999
  | 1 => dup64 0xc3c3c3c3c3c3c3c3
  | 2 => dup64 0xf00ff00ff00ff00f
  | 3 => dup64 0xff0000ffff0000ff
  | 4 => dup64 0xffff00000000ffff
  | _ => mk128 0xffffffff00000000 0x00000000ffffffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 6) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 6) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 6) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 6) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
  rw [this]
  exact r2
abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc
def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)
structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat × Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nKcs : Nat
  kcAt : Nat → List Nat
  nPerms : Nat
  permAt : Nat → List Nat
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0, e1, e2] => Nat.beq kd.length k && (bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0, e1, e2, e3, e4, e5] => !u && Nat.beq (Nat.add kd.length 1) k && kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _ => false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKws && Nat.beq kd.length (k+1) && (bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKcs && kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)
def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp
def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (pCuts : List PCutV) (pRest : List (Nat × Nat × Nat)) (rest : List Nat) (hints : List (Nat × Nat))
    (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  pCuts.any (pCutEval u k z kk.1 kk.2.1) ||
  pRest.any (fun r => sepFast u r.2.1 r.2.2 a b z kk.1 kk.2.1)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  let pRest := sepPair u T t.posRows p.2.2
  let pCuts := prepCuts u shCuts p.2.2 p.1 p.2.1
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u k rlen nextN nextAt t pCuts pRest p.2.2 hints p.1 p.2.1 z oBase)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)
abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2.2
def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset
theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1
theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with ((hk | hk) | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
        apply List.dedup_eq_self.mp
        apply (List.dedup_sublist _).eq_of_length
        have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
          rw [kid_fin,List.toFinset_card_of_nodup nk]
        rw [List.card_toFinset] at c1
        rw [c1,List.length_map]
        have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
          intro z l
          induction l with
          | nil => rfl
          | cons x xs ih =>
            unfold ins
            cases Nat.ble z x
            · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
            · rfl
        unfold kidN kidW
        cases ja <;> cases jb <;> simp [kept,il]
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl, Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl, Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨hlt_kc, hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil => rw [hkl] at hkc; cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil => rw [hkl] at hkc; cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil => rw [hkl] at hkc; cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck, Bool.and_eq_true] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil => rw [hkl] at hkc; cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil => rw [hkl] at hkc; cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck, Bool.and_eq_true, Bool.not_eq_true'] at hkc
                          obtain ⟨⟨hu, hlen⟩, hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _ => rw [hkl] at hkc; cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hlt_kw, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := pCutEval_sound hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepFast_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)
theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff0000ffff0000,dup64 0xffff8888ffff8888,dup64 0x8888888888888888,dup64 0xeeeeeeeeeeeeeeee]) (
  TL [dup64 0xfff0fff0fff0f0f0,mk128 0xff00ff00ff000000 0,dup64 0xffffa0a0ffffa0a0,dup64 0xfafa0000fafa0000,mk128 0xfafafafafafafafa 0,dup64 0xffffaa00ffffaa00,dup64 0xf0a0f0a0f0a0f0a0,dup64 0xffaa0000ffaa0000])) (
  TL [dup64 0xfaaaaaaafaaaaaaa,dup64 0xfffffffff0000000,dup64 0xff00ff00f0000000,dup64 0xffff0000f0000000,dup64 0xf000f000f0000000,dup64 0xff00ff00ff000000,mk128 0xfff0fff0fff0fff0 0,dup64 0xf0f0f0f0f0f00000])) (TN (TN (
  TL [dup64 0xf0f03030f0f03030,dup64 0xf0f00000f0f00000,dup64 0xfff00000fff00000,dup64 0xfff00000fff0,dup64 0xaaaaaa00aaaaaa,dup64 0xffffff00000000,dup64 0xf0f0f000f0f0f000,dup64 0xff00f000ff00f0]) (
  TL [mk128 0xffffffff00000000 0])) (
  TL [dup64 0xf0f0f0f0a0a0a0a0,dup64 0xffffffffaaaaaaaa,dup64 0xff00ff00aa00aa00,dup64 0xfff0fff0aaa0aaa0,dup64 0xffffff00aaaaaa00,dup64 0xffffff00ffffaa00,dup64 0xfaaafaaafaaafaaa,dup64 0xfffffffff000f000]))) (TN (TN (TN (
  TL [dup64 0xc0c0c0c0c0c0c0c0,dup64 0xf888f888f888f888,dup64 0xeca0eca0eca0eca0,dup64 0xaa00aa00aa00aa,dup64 0xfffff000fffff000,dup64 0xff00f000ff00f000,dup64 0xc0c0c0c0c0c0c0c,dup64 0xaa00a000aa00a000]) (
  TL [dup64 0xfffff0f0ffff0000,dup64 0xaaaaaaaaa0a0a0a0,dup64 0xff00ff00f000f000,dup64 0xffff0000f0f00000,mk128 0xfffffffff0f0f0f0 0,mk128 0xfffff0f0fffff0f0 0xffff0000ffff0000,mk128 0xffffffffffffffff 0xff000000ff000000,dup64 0xaaaaaa00aaaaaa00])) (
  TL [mk128 0xffffff00ffff0000 0xffff0000ffff0000,dup64 0xfa000000fa000000,dup64 0xfafa000000000000,dup64 0xfafafafafafafafa,dup64 0xffffaa0000000000,dup64 0xeeeecccccccccccc,dup64 0xffaaff00aaaa0000,dup64 0xf0f0a0a0f0f0a0a0])) (TN (
  TL [dup64 0xff000000ff000000,dup64 0xff00ff0000000000,dup64 0xfff0fff0f0f0f0f0,dup64 0xffffcccccccccccc,dup64 0xffa0ffa0a0a0a0a0,dup64 0xfa00fa00fa00fa00,dup64 0xfafafafa00000000,dup64 0xfefecccccccccccc]) (
  TL [dup64 0xfff0fff0fff00000,dup64 0xfff0ff00f0f00000,dup64 0xfffff0f000000000,dup64 0xff00f000ff000000,dup64 0xf0f0f0f000000000,mk128 0xf0f0f0f0f0f0f0f0 0,dup64 0xf0f0f0f0f0000000,dup64 0xffffff00ffffff00])))) (TN (TN (TN (TN (
  TL [dup64 0x2222222222222222,dup64 0xffffaaaaffffaaaa,dup64 0xaaaa0000aaaa,dup64 0xeac0eac0eac0eac0,dup64 0xffffffff00000000,dup64 0xf888f88800000000,dup64 0xf000f000f000f000,dup64 0xaa00aa00aa00aa00]) (
  TL [dup64 0xffaaffaa00000000,mk128 0xffaaffaaffaaffaa 0,dup64 0xaaaa000000000000,dup64 0xaa00aa0000000000,mk128 0xffffffffaaaaaaaa 0,dup64 0xf000f00000000000,dup64 0xaaa0aaa0aaa0aaa0,dup64 0xaaaaa0a0aaaaa0a0])) (
  TL [mk128 0xfcfcfcfcfcfcfcfc 0xcccccccccccccccc,dup64 0xffff000000000000,dup64 0xffffff0000000000,mk128 0xffffff00ffffff00 0xffff0000ffff0000,mk128 0xffffffcccccccccc 0xffffcccccccccccc,dup64 0xfffffcfcfcfcfcfc,mk128 0xffffffffffffffff 0xffffcccccccccccc,mk128 0xfff0fff0fff0f0f0 0])) (TN (
  TL [dup64 0xff000000ff00,dup64 0xa0a0aaaaa0a0aaaa,dup64 0xcc00cc00cc00cc,dup64 0xaaaa0000aaaa0000,dup64 0xfff0fff0fff0fff0,dup64 0xf000f000f000f0,dup64 0xff000000ff0000,mk128 0xffffffffffffffff 0]) (
  TL [dup64 0xf0000000f0000000,dup64 0xfaaafaaaaaaaaaaa,dup64 0xaaaaaaaaa000a000,dup64 0xfffffffff0f00000,dup64 0xffffffffff000000,dup64 0xffaaffaaaaaaaaaa,dup64 0xffffffffffff0000,dup64 0xfffffff0ffff0000]))) (TN (TN (TN (
  TL [dup64 0xaa0aaa00aa0aaa,dup64 0x22aa22aa22aa22aa,dup64 0x30f030f030f030f0,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xcc00cc00cc00cc00,dup64 0xf0f00000f0f0,dup64 0xfffff0f0fffff0f0,dup64 0xa2a2a2a2a2a2a2a2]) (
  TL [dup64 0xaaaaaaaaaa00aa00,dup64 0xf0f0f0f0f000f000,dup64 0xffff0000ff000000,dup64 0xffaaffaaffaaffaa,mk128 0xaaaaaaaaaaaaaaaa 0,dup64 0xfffffffff0f0f0f0,dup64 0xffffffffff00ff00,mk128 0xffff0000ffff0000 0])) (
  TL [dup64 0xff00aa00ff00aa00,dup64 0xfafafafaf0f0f0f0,dup64 0xffaaffaaff00ff00,dup64 0xfaf0faf0f0f0f0f0,dup64 0xf0a0f0a0f000f000,dup64 0xfff0fff000000000,dup64 0xaaaaaa0000000000,dup64 0xffffff00ffff0000])) (TN (
  TL [dup64 0xfaaafaaaf000f000,dup64 0xaaaaaaaa00000000,dup64 0xfa00fa00f000f000,dup64 0xfa00fa0000000000,dup64 0xfaaa0000f0000000,dup64 0xfaaafaaa00000000,mk128 0xfcfcfcfca8a8a8a8 0xcccccccc88888888,dup64 0xfaaa0000faaa0000]) (
  TL [dup64 0xffffffaaaaaaaaaa,dup64 0xf0f0f00000000000,dup64 0xf0f0f000f0f00000,mk128 0xffffff0000000000 0xffff000000000000,mk128 0xff00ff00ff00ff00 0,dup64 0xfffff0f0f0f0f0f0,mk128 0xffffffffffffffff 0xffff000000000000,dup64 0xaa00aa00aa000000]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s18_T : Nat := dup64 0xeee0eac0eee0eac0
def s18_R : List Nat := [0, 1, 2, 3, 4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 0, SliceN true s18_R s18_T (s18_zAt i) := by omega
noncomputable def s18_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwT : BTree KwD := 
  TL [(21,10,17,14,5,26),(26,5,24,7,18,13),(21,10,20,11,5,26),(21,10,20,11,17,14)]
noncomputable def s18_kwAt (i : Nat) : KwD := s18_kwT.get (0,0,0,0,0,0) i
noncomputable def s18_kcAt (_ : Nat) : List Nat := []
def s18_permAt (_ : Nat) : List Nat := []
noncomputable def s18_t : FTabs := ⟨0, s18_cutAt, [(6,64),(9,512),(21,2097152),(26,67108864),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(25,33554432)], 4, s18_kwAt, 0, s18_kcAt, 0, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 4 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s18_kcAt j).all (fun e => Nat.blt e 4)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s18_st5 (_ : Nat) : List Nat := []
theorem s18_I5 : LevelNF true s18_T 5 0 s18_st5 := by intro j hj; omega
noncomputable def s18_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s18_st6 (i : Nat) : List Nat := getW swAt (s18_stT6.get (0,0) i)
noncomputable def s18_hT6 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa400c03e8802,0xfa201403e9804,0xfa601c03ea006,0xfa802403e9008]]
noncomputable def s18_h6 (i : Nat) : List Nat := s18_hT6.get [] i
noncomputable def s18_chk6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 0 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_C6 : sp s18_chk6 1 0 := span_ok (by decide +kernel)
theorem s18_I6 : LevelNF true s18_T 6 1 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchF s18_B s18_I6 (by omega) (by decide +kernel)

def s32_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s32_R : List Nat := [0, 1, 2]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 0, SliceN true s32_R s32_T (s32_zAt i) := by omega
noncomputable def s32_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s32_kcAt (_ : Nat) : List Nat := []
def s32_permAt (_ : Nat) : List Nat := []
noncomputable def s32_t : FTabs := ⟨0, s32_cutAt, [(3,8),(5,32),(6,64)], 0, s32_kwAt, 0, s32_kcAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s32_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st2 (_ : Nat) : List Nat := []
theorem s32_I2 : LevelNF true s32_T 2 0 s32_st2 := by intro j hj; omega
noncomputable def s32_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s32_st3 (i : Nat) : List Nat := getW swAt (s32_stT3.get (0,0) i)
noncomputable def s32_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s32_h3 (i : Nat) : List Nat := s32_hT3.get [] i
noncomputable def s32_chk3 (j : Nat) : Bool := stOKF true s32_T s32_t 2 0 s32_st2 (s32_st3 j) (s32_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_C3 : sp s32_chk3 1 0 := span_ok (by decide +kernel)
theorem s32_I3 : LevelNF true s32_T 3 1 s32_st3 := levelStepF s32_B s32_W s32_I2 s32_C3
theorem s32_L : LowN true s32_R s32_T 4 := lowSearchF s32_B s32_I3 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xa880a880a880a880
def s31_R : List Nat := [0, 1, 2, 3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_S0 : SliceN true s31_R s31_T (dup64 0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s31_B s32_B s32_L (by decide +kernel)
def s31_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 1, SliceN true s31_R s31_T (s31_zAt i) := by
  intro i hi; interval_cases i
  · exact s31_S0
noncomputable def s31_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s31_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s31_cT.get (0,[]) i
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s31_kcAt (_ : Nat) : List Nat := []
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨1, s31_cutAt, [(7,128),(11,2048),(13,8192)], 0, s31_kwAt, 0, s31_kcAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s31_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st3 (_ : Nat) : List Nat := []
theorem s31_I3 : LevelNF true s31_T 3 0 s31_st3 := by intro j hj; omega
noncomputable def s31_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s31_st4 (i : Nat) : List Nat := getW swAt (s31_stT4.get (0,0) i)
noncomputable def s31_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s31_h4 (i : Nat) : List Nat := s31_hT4.get [] i
noncomputable def s31_chk4 (j : Nat) : Bool := stOKF true s31_T s31_t 3 0 s31_st3 (s31_st4 j) (s31_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_C4 : sp s31_chk4 1 0 := span_ok (by decide +kernel)
theorem s31_I4 : LevelNF true s31_T 4 1 s31_st4 := levelStepF s31_B s31_W s31_I3 s31_C4
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchF s31_B s31_I4 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xeae8ea00eae8ea00
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (dup64 0xff00ff00ff00ff,5,[4, 0, 1, 2]) := mkSlice (w:=0) s30_B s31_B s31_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[4,0,1,2])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 1, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
noncomputable def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s30_kcAt (_ : Nat) : List Nat := []
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨1, s30_cutAt, [(9,512),(14,16384),(19,524288),(21,2097152),(11,2048),(13,8192),(22,4194304),(25,33554432)], 0, s30_kwAt, 0, s30_kcAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s30_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st4 (_ : Nat) : List Nat := []
theorem s30_I4 : LevelNF true s30_T 4 0 s30_st4 := by intro j hj; omega
noncomputable def s30_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s30_st5 (i : Nat) : List Nat := getW swAt (s30_stT5.get (0,0) i)
noncomputable def s30_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s30_h5 (i : Nat) : List Nat := s30_hT5.get [] i
noncomputable def s30_chk5 (j : Nat) : Bool := stOKF true s30_T s30_t 4 0 s30_st4 (s30_st5 j) (s30_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C5 : sp s30_chk5 1 0 := span_ok (by decide +kernel)
theorem s30_I5 : LevelNF true s30_T 5 1 s30_st5 := levelStepF s30_B s30_W s30_I4 s30_C5
theorem s30_L : LowN true s30_R s30_T 6 := lowSearchF s30_B s30_I5 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xe888e888e888e888
def s35_R : List Nat := [0, 1, 2, 3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s35_B s32_B s32_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 1, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
noncomputable def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
noncomputable def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
noncomputable def s35_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s35_kcAt (_ : Nat) : List Nat := []
def s35_permAt (_ : Nat) : List Nat := []
noncomputable def s35_t : FTabs := ⟨1, s35_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s35_kwAt, 0, s35_kcAt, 0, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s35_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s35_st3 (_ : Nat) : List Nat := []
theorem s35_I3 : LevelNF true s35_T 3 0 s35_st3 := by intro j hj; omega
noncomputable def s35_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s35_st4 (i : Nat) : List Nat := getW swAt (s35_stT4.get (0,0) i)
noncomputable def s35_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s35_h4 (i : Nat) : List Nat := s35_hT4.get [] i
noncomputable def s35_chk4 (j : Nat) : Bool := stOKF true s35_T s35_t 3 0 s35_st3 (s35_st4 j) (s35_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C4 : sp s35_chk4 1 0 := span_ok (by decide +kernel)
theorem s35_I4 : LevelNF true s35_T 4 1 s35_st4 := levelStepF s35_B s35_W s35_I3 s35_C4
theorem s35_L : LowN true s35_R s35_T 5 := lowSearchF s35_B s35_I4 (by omega) (by decide +kernel)

def s34_T : Nat := dup64 0xa8808080a8808080
def s34_R : List Nat := [0, 1, 2, 3, 4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (dup64 0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s34_B s35_B s35_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 1, SliceN true s34_R s34_T (s34_zAt i) := by
  intro i hi; interval_cases i
  · exact s34_S0
noncomputable def s34_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s34_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s34_cT.get (0,[]) i
noncomputable def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
noncomputable def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s34_kcAt (_ : Nat) : List Nat := []
def s34_permAt (_ : Nat) : List Nat := []
noncomputable def s34_t : FTabs := ⟨1, s34_cutAt, [(7,128),(27,0x8000000),(29,0x20000000),(15,32768),(23,8388608)], 0, s34_kwAt, 0, s34_kcAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s34_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st4 (_ : Nat) : List Nat := []
theorem s34_I4 : LevelNF true s34_T 4 0 s34_st4 := by intro j hj; omega
noncomputable def s34_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s34_st5 (i : Nat) : List Nat := getW swAt (s34_stT5.get (0,0) i)
noncomputable def s34_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s34_h5 (i : Nat) : List Nat := s34_hT5.get [] i
noncomputable def s34_chk5 (j : Nat) : Bool := stOKF true s34_T s34_t 4 0 s34_st4 (s34_st5 j) (s34_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_C5 : sp s34_chk5 1 0 := span_ok (by decide +kernel)
theorem s34_I5 : LevelNF true s34_T 5 1 s34_st5 := levelStepF s34_B s34_W s34_I4 s34_C5
theorem s34_L : LowN true s34_R s34_T 6 := lowSearchF s34_B s34_I5 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xeae8eae8eae8eae8
def s33_R : List Nat := [0, 1, 2, 3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s33_B s32_B s32_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 1, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
noncomputable def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s33_kcAt (_ : Nat) : List Nat := []
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨1, s33_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s33_kwAt, 0, s33_kcAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s33_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st3 (_ : Nat) : List Nat := []
theorem s33_I3 : LevelNF true s33_T 3 0 s33_st3 := by intro j hj; omega
noncomputable def s33_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_C4 : sp s33_chk4 1 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchF s33_B s33_I4 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xeac8eac8eac8eac8
def s37_R : List Nat := [0, 1, 2, 3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 0, SliceN true s37_R s37_T (s37_zAt i) := by omega
noncomputable def s37_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
noncomputable def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s37_kcAt (_ : Nat) : List Nat := []
def s37_permAt (_ : Nat) : List Nat := []
noncomputable def s37_t : FTabs := ⟨0, s37_cutAt, [(3,8),(6,64),(9,512)], 0, s37_kwAt, 0, s37_kcAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s37_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st2 (_ : Nat) : List Nat := []
theorem s37_I2 : LevelNF true s37_T 2 0 s37_st2 := by intro j hj; omega
noncomputable def s37_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s37_st3 (i : Nat) : List Nat := getW swAt (s37_stT3.get (0,0) i)
noncomputable def s37_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s37_h3 (i : Nat) : List Nat := s37_hT3.get [] i
noncomputable def s37_chk3 (j : Nat) : Bool := stOKF true s37_T s37_t 2 0 s37_st2 (s37_st3 j) (s37_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_C3 : sp s37_chk3 1 0 := span_ok (by decide +kernel)
theorem s37_I3 : LevelNF true s37_T 3 1 s37_st3 := levelStepF s37_B s37_W s37_I2 s37_C3
theorem s37_L : LowN true s37_R s37_T 4 := lowSearchF s37_B s37_I3 (by omega) (by decide +kernel)

def s38_T : Nat := dup64 0xeac8e888eac8e888
def s38_R : List Nat := [0, 1, 2, 3, 4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_S0 : SliceN true s38_R s38_T (dup64 0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s38_B s33_B s33_L (by decide +kernel)
theorem s38_S1 : SliceN true s38_R s38_T (dup64 0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s38_B s33_B s33_L (by decide +kernel)
theorem s38_S2 : SliceN true s38_R s38_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s38_B s35_B s35_L (by decide +kernel)
theorem s38_S3 : SliceN true s38_R s38_T (dup64 0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s38_B s37_B s37_L (by decide +kernel)
theorem s38_S4 : SliceN true s38_R s38_T (dup64 0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s38_B s32_B s32_L (by decide +kernel)
theorem s38_S5 : SliceN true s38_R s38_T (dup64 0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s38_B s32_B s32_L (by decide +kernel)
def s38_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 1 => (dup64 0xff00ff00ff00ff00,5,[0,1,2,4])
  | 2 => (dup64 0xffff0000ffff,5,[0,1,2,3])
  | 3 => (dup64 0xffff0000ffff0000,4,[0,1,2,3])
  | 4 => (dup64 0xf0f00000f0f0,4,[0,1,3])
  | 5 => (dup64 0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s38_Y : ∀ i < 6, SliceN true s38_R s38_T (s38_zAt i) := by
  intro i hi; interval_cases i
  · exact s38_S0
  · exact s38_S1
  · exact s38_S2
  · exact s38_S3
  · exact s38_S4
  · exact s38_S5
noncomputable def s38_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
noncomputable def s38_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s38_cT.get (0,[]) i
noncomputable def s38_cutAt (i : Nat) : CutV := mkCutF true s38_zAt (s38_cAt i)
noncomputable def s38_kwT : BTree KwD := TN (TN (
  TL [(22,9,18,13,6,25),(3,12,2,13,1,14),(13,10,9,14,12,11),(14,9,12,11,10,13),(13,6,5,14,12,7),(14,5,12,7,6,13),(25,6,17,14,9,22),(25,6,24,7,17,14)]) (
  TL [(13,10,12,11,9,14),(22,9,20,11,6,25)])) (
  TL [(25,6,9,22,24,7),(22,9,20,11,18,13),(22,9,6,25,20,11),(25,6,9,22,8,7),(3,12,2,29,1,30),(22,9,4,11,6,25),(13,18,12,19,9,22),(13,6,12,7,5,14)])
noncomputable def s38_kwAt (i : Nat) : KwD := s38_kwT.get (0,0,0,0,0,0) i
noncomputable def s38_kcT : BTree (List Nat) := TN (
  TL [[2,1,3],[4,1,5],[7,6,8],[9,0,10],[11,12,13],[5,6,10],[3,0,10],[15,6,8]]) (
  TL [[16,0,8],[1,17,8]])
noncomputable def s38_kcAt (i : Nat) : List Nat := s38_kcT.get [] i
def s38_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
noncomputable def s38_t : FTabs := ⟨6, s38_cutAt, [(13,8192),(3,8),(14,16384),(22,4194304),(25,33554432),(19,524288),(7,128),(11,2048),(29,0x20000000)], 18, s38_kwAt, 10, s38_kcAt, 2, s38_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_W : FTabsP true s38_R s38_T s38_t :=
  ⟨cutsGoodF s38_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s38_T (s38_kwAt j)) 18 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s38_kcAt j).all (fun e => Nat.blt e 18)) 10 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s38_T (s38_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s38_st4 (_ : Nat) : List Nat := []
theorem s38_I4 : LevelNF true s38_T 4 0 s38_st4 := by intro j hj; omega
noncomputable def s38_stT5 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s38_st5 (i : Nat) : List Nat := getW swAt (s38_stT5.get (0,0) i)
noncomputable def s38_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s38_h5 (i : Nat) : List Nat := s38_hT5.get [] i
noncomputable def s38_chk5 (j : Nat) : Bool := stOKF true s38_T s38_t 4 0 s38_st4 (s38_st5 j) (s38_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_C5 : sp s38_chk5 1 0 := span_ok (by decide +kernel)
theorem s38_I5 : LevelNF true s38_T 5 1 s38_st5 := levelStepF s38_B s38_W s38_I4 s38_C5
noncomputable def s38_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001007,5),(0x4003008002001,5),(0x4003002001009,5),(0x5004003002001,10),(0x400300200100b,5)]
noncomputable def s38_st6 (i : Nat) : List Nat := getW swAt (s38_stT6.get (0,0) i)
noncomputable def s38_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xfa200403e8800,0xfa4f0803e8802,0xfa200c1388c02,0xfa20101389403,0xfa20143a98a04,0xfae02403e8807],[0x4003002001,0xfa200403e8800,0xfa202403e8805,0x4e2642403eb809,0x4e2842803e880a,0x4e2ac2c03e880b],[16387,0xfa200403e8800,0xfa200c03eb802,0xfae02403e8805],[0x6005004003,0xfa2e2003ef808],[0x1002005001003004,6,0xfa2f0403ec1c1]]
noncomputable def s38_h6 (i : Nat) : List Nat := s38_hT6.get [] i
noncomputable def s38_chk6 (j : Nat) : Bool := stOKF true s38_T s38_t 5 1 s38_st5 (s38_st6 j) (s38_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_C6 : sp s38_chk6 5 0 := span_ok (by decide +kernel)
theorem s38_I6 : LevelNF true s38_T 6 5 s38_st6 := levelStepF s38_B s38_W s38_I5 s38_C6
noncomputable def s38_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s38_st7 (i : Nat) : List Nat := getW swAt (s38_stT7.get (0,0) i)
noncomputable def s38_hT7 : BTree (List Nat) := 
  TL [[0x6005003002001,0xea665003a98840,0xea6cd003a9aa40,0x4e2e008138b001,0xea7290c3a9b943,0x4e32014138c004,0xea749183a9c146,20500551]]
noncomputable def s38_h7 (i : Nat) : List Nat := s38_hT7.get [] i
noncomputable def s38_chk7 (j : Nat) : Bool := stOKF true s38_T s38_t 6 5 s38_st6 (s38_st7 j) (s38_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_C7 : sp s38_chk7 1 0 := span_ok (by decide +kernel)
theorem s38_I7 : LevelNF true s38_T 7 1 s38_st7 := levelStepF s38_B s38_W s38_I6 s38_C7
theorem s38_L : LowN true s38_R s38_T 8 := lowSearchF s38_B s38_I7 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xeac8eac0eac8eac0
def s36_R : List Nat := [0, 1, 2, 3, 4]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 0, SliceN true s36_R s36_T (s36_zAt i) := by omega
noncomputable def s36_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s36_kcAt (_ : Nat) : List Nat := []
def s36_permAt (_ : Nat) : List Nat := []
noncomputable def s36_t : FTabs := ⟨0, s36_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s36_kwAt, 0, s36_kcAt, 0, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s36_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s36_st3 (_ : Nat) : List Nat := []
theorem s36_I3 : LevelNF true s36_T 3 0 s36_st3 := by intro j hj; omega
noncomputable def s36_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s36_st4 (i : Nat) : List Nat := getW swAt (s36_stT4.get (0,0) i)
noncomputable def s36_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s36_h4 (i : Nat) : List Nat := s36_hT4.get [] i
noncomputable def s36_chk4 (j : Nat) : Bool := stOKF true s36_T s36_t 3 0 s36_st3 (s36_st4 j) (s36_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C4 : sp s36_chk4 1 0 := span_ok (by decide +kernel)
theorem s36_I4 : LevelNF true s36_T 4 1 s36_st4 := levelStepF s36_B s36_W s36_I3 s36_C4
theorem s36_L : LowN true s36_R s36_T 5 := lowSearchF s36_B s36_I4 (by omega) (by decide +kernel)

def s28_T : Nat := dup64 0xeac8e888eac00000
def s28_R : List Nat := [0, 1, 2, 3, 4, 5]
def s28_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22),(5,3,35)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 5, 2]) := mkSlice (w:=1) s28_B s18_B s18_L (by decide +kernel)
theorem s28_S1 : SliceN true s28_R s28_T (dup64 0xcccccccccccccccc,7,[0, 2, 4, 5, 3]) := mkSlice (w:=2) s28_B s18_B s18_L (by decide +kernel)
theorem s28_S2 : SliceN true s28_R s28_T (dup64 0xf0f0f0f0f0f0f0f0,6,[1, 0, 3, 4, 5]) := mkSlice (w:=4) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S3 : SliceN true s28_R s28_T (dup64 0xff00ff00ff00ff00,6,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S4 : SliceN true s28_R s28_T (dup64 0xffff0000ffff,6,[5, 0, 1, 2, 3]) := mkSlice (w:=0) s28_B s34_B s34_L (by decide +kernel)
theorem s28_S5 : SliceN true s28_R s28_T (dup64 0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S6 : SliceN true s28_R s28_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s28_B s36_B s36_L (by decide +kernel)
theorem s28_S7 : SliceN true s28_R s28_T (dup64 0xf0f00000f0f0,5,[5, 0, 1, 3]) := mkSlice (w:=4) s28_B s31_B s31_L (by decide +kernel)
theorem s28_S8 : SliceN true s28_R s28_T (dup64 0xff000000ff00,5,[5, 0, 1, 2]) := mkSlice (w:=8) s28_B s31_B s31_L (by decide +kernel)
theorem s28_S9 : SliceN true s28_R s28_T (dup64 0xff00ff0000000000,5,[0, 1, 2, 4]) := mkSlice (w:=40) s28_B s33_B s33_L (by decide +kernel)
theorem s28_S10 : SliceN true s28_R s28_T (dup64 0xf0f000000000,4,[0, 1, 3]) := mkSlice (w:=36) s28_B s32_B s32_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,3,4,5,2])
  | 1 => (dup64 0xcccccccccccccccc,7,[0,2,4,5,3])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f0,6,[1,0,3,4,5])
  | 3 => (dup64 0xff00ff00ff00ff00,6,[0,1,2,4,5])
  | 4 => (dup64 0xffff0000ffff,6,[5,0,1,2,3])
  | 5 => (dup64 0xffffffff00000000,8,[0,1,2,3,4])
  | 6 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 7 => (dup64 0xf0f00000f0f0,5,[5,0,1,3])
  | 8 => (dup64 0xff000000ff00,5,[5,0,1,2])
  | 9 => (dup64 0xff00ff0000000000,5,[0,1,2,4])
  | 10 => (dup64 0xf0f000000000,4,[0,1,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 11, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
  · exact s28_S1
  · exact s28_S2
  · exact s28_S3
  · exact s28_S4
  · exact s28_S5
  · exact s28_S6
  · exact s28_S7
  · exact s28_S8
  · exact s28_S9
  · exact s28_S10
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1)]),(5,[(0,0,3),(0,0,1)]),(1,[(0,0,4)])]) (
  TL [(5,[]),(1,[(0,1,4)]),(5,[(0,2,3)]),(0,[(1,2,4)]),(1,[(1,2,4),(0,5,1)]),(1,[(1,1,2),(0,5,4)]),(0,[(3,2,4)]),(1,[(2,1,2)])])) (
  TL [(5,[(0,0,2)]),(1,[(0,0,1)]),(5,[(0,1,2),(0,0,2)]),(0,[(0,0,4)]),(1,[(1,0,4)]),(8,[]),(9,[]),(5,[(0,0,3)])])) (TN (
  TL [(6,[]),(5,[(0,1,3),(3,5,0)]),(1,[(2,0,4)]),(0,[(0,0,1)]),(5,[(0,1,3),(3,5,2)]),(0,[(0,0,1),(3,5,4)]),(1,[(2,1,4)]),(7,[])]) (
  TL [(0,[(0,1,4)]),(5,[(0,0,3),(0,2,3)]),(10,[]),(1,[(2,0,2)]),(0,[(2,0,2),(3,5,4)]),(1,[(0,1,2)]),(5,[(2,0,4)]),(0,[(2,2,4)])]))
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwT : BTree KwD := TN (TN (TN (
  TL [(22,41,18,45,6,57),(35,28,34,29,33,30),(22,41,20,43,18,45),(45,26,41,30,44,27),(25,38,17,46,9,54),(46,49,44,51,38,57),(22,41,6,57,20,43),(46,21,44,23,38,29)]) (
  TL [(45,42,44,43,41,46),(45,38,37,46,44,39),(46,41,44,43,42,45),(46,37,38,45,44,39),(51,28,50,29,49,30),(22,41,20,43,6,57),(45,26,44,27,41,30),(25,38,17,46,13,54)])) (
  TL [(45,19,44,27,13,51),(46,19,44,23,14,51),(29,38,21,46,13,54),(30,41,26,45,14,57),(25,38,24,39,17,46),(46,19,42,23,38,27),(46,19,14,51,42,23),(30,41,28,43,14,57)])) (TN (TN (
  TL [(25,38,17,46,24,39),(45,50,44,51,41,54),(25,38,9,54,24,39),(45,19,41,23,37,27),(45,19,37,27,13,51),(45,19,13,51,41,23),(22,41,6,57,18,45),(45,19,44,23,13,51)]) (
  TL [(25,38,13,54,24,39),(29,38,28,39,13,54)])) (
  TL [(30,41,20,43,26,45),(30,41,14,57,20,43),(30,41,28,43,18,45),(30,41,18,45,14,57),(46,9,38,25,9,46),(22,41,18,45,14,57),(22,41,14,57,20,43),(45,6,41,22,6,45)]))
noncomputable def s28_kwAt (i : Nat) : KwD := s28_kwT.get (0,0,0,0,0,0) i
noncomputable def s28_kcT : BTree (List Nat) := TN (TN (
  TL [[1,2,3],[5,4,6],[1,7,8],[9,0,10],[11,12,13],[11,4,14],[20,4,10],[21,12,22]]) (
  TL [[34,11,35],[1,37,10],[38,19,10],[20,39,40],[38,11,8]])) (
  TL [[7,4,6],[2,0,6],[1,23,10],[24,0,25],[26,27,6],[2,29,30],[32,11,8],[32,11,33]])
noncomputable def s28_kcAt (i : Nat) : List Nat := s28_kcT.get [] i
def s28_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
noncomputable def s28_t : FTabs := ⟨40, s28_cutAt, [(22,4194304),(25,33554432),(35,0x800000000),(45,0x200000000000),(23,8388608),(29,0x20000000),(46,0x400000000000),(30,0x40000000),(27,0x8000000),(39,0x8000000000),(43,0x80000000000),(51,0x8000000000000),(54,0x40000000000000),(57,0x200000000000000)], 42, s28_kwAt, 21, s28_kcAt, 2, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 42 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s28_kcAt j).all (fun e => Nat.blt e 42)) 21 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s28_st4 (_ : Nat) : List Nat := []
theorem s28_I4 : LevelNF true s28_T 4 0 s28_st4 := by intro j hj; omega
noncomputable def s28_stT5 : BTree (Nat × Nat) := 
  TL [(0x500400300c007,13),(0x400e003002001,5),(0x500f00c002001,13)]
noncomputable def s28_st5 (i : Nat) : List Nat := getW swAt (s28_stT5.get (0,0) i)
noncomputable def s28_hT5 : BTree (List Nat) := 
  TL [[0,4129033],[0,0xfc441403f0903],[16,4129024]]
noncomputable def s28_h5 (i : Nat) : List Nat := s28_hT5.get [] i
noncomputable def s28_chk5 (j : Nat) : Bool := stOKF true s28_T s28_t 4 0 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C5 : sp s28_chk5 3 0 := span_ok (by decide +kernel)
theorem s28_I5 : LevelNF true s28_T 5 3 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
noncomputable def s28_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x4003011010007,53253),(0x4012003002001,53253),(0x4003013002001,53253),(0x400300c002001,53253),(0xf002011001010,53253),(0xf002011001014,53253),(0x5003002001010,53269),(0x16003002001010,53253)]) (
  TL [(0xf002001017014,53253),(0x16003002001018,53253),(0x16003002001019,53253)])
noncomputable def s28_st6 (i : Nat) : List Nat := getW swAt (s28_stT6.get (0,0) i)
noncomputable def s28_hT6 : BTree (List Nat) := TN (
  TL [[0,0xfc243c3a98a06],[6,0xfc441803f0903,61446417],[],[0x9005001002,0xea6a43c3a98900],[0,0xfc241c3a9aa01],[],[4],[4099,4109314]]) (
  TL [[],[12326,0xfad00803e9401],[]])
noncomputable def s28_h6 (i : Nat) : List Nat := s28_hT6.get [] i
noncomputable def s28_chk6 (j : Nat) : Bool := stOKF true s28_T s28_t 5 3 s28_st5 (s28_st6 j) (s28_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C6_0 : sp s28_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C6_1 : sp s28_chk6 3 8 := span_ok (by decide +kernel)
theorem s28_C6 : sp s28_chk6 11 0 := (range_split s28_C6_0 s28_C6_1)
theorem s28_I6 : LevelNF true s28_T 6 11 s28_st6 := levelStepF s28_B s28_W s28_I5 s28_C6
noncomputable def s28_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x4003002010007,53253),(0x300f002001007,0xd005004),(0x400300200101a,53253),(0x400300200101b,53253),(0x400201100101c,53253),(0x300201d001014,53253),(0x300201d00101c,0xd005004),(0x300201d00101e,0xd005004)]) (
  TL [(0x300f002001014,53253),(0x4003021002001,53253),(0x302200200100b,53252),(0x300200101e00b,53252),(0x5004003002001,53269),(0x23004003002001,13),(0x4003002001024,13),(0x4003002001025,53253)])) (TN (
  TL [(0x3002011001010,0xd005004),(0x3002011001014,0xd005004),(0x300f002001010,53253),(0x4003002001010,0xd01f005),(0x300200101001e,0xd005004),(0x400201100101e,53253),(0x4003002001020,53253),(0x3002001017014,0xd005004)]) (
  TL [(0x4003002001026,5),(0x4003027002001,53253),(0x5004027002001,13),(0x5003002001028,13),(0x300200102901e,53252),(0x400300200102a,53253)]))
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x4002007001008,0xfa2e1803e8803,0xfc203c3a988cb,4124690],[0,0xea6680803e8802,0xfc242803e9402,4133134],[0x1009005002004001,0xc00b00a,0xfaa00803e8800,0xfa202003eaac7],[0x1005003004001002,0xf00e00d009,0xfa200803ea800,0xfae03c03eb808],[0x1002014013001003,18,0xfaa30c03eab82,0xfba01003edbc3,4106950],[0x1001002015008004,94230,0xfaef3003e88cc],[0,0xea6a80403e8801,4107009],[65545]]) (
  TL [[0x1010003019016004,94209,0xfa202c03eb9c2,0xea82a303a9d88c],[0x100101b009002010,0x301e00501d,0xfbaa1003ea801,0xfa403c03e900c,4100754],[0x1001003020016005,110601,4123275],[0x10005003001009,0xfba03c03e93c4],[0x1016003004010009,0x1b002001,0xfac0103a9e882,0xfa80243a9f086],[0x17005004003,4134912],[0x17010009004003,4098053],[0x101b016001010005,67145730,0xfbca3403e8801]])) (TN (
  TL [[16387,0xea6e80403e8801,0xfaa40c03eac01,0xfa243c3a98908,61458710],[16789508,0xfab00403eda01,0xfa2c1c03eac03,0xea7645803e890f],[0x101000301a001004,90137,0xfc201803eb803,0xfa202c03ebac7,0xea78a303a9c88c,0xfaeb403a9e9d0],[16387,0xfce01403eb402,0xea7e45c03e8c05],[0x5003004010009,0xfad02403eb904,4156185],[0x1b003002005010,0xfb600c03ea800,0xfbaa2403ee807,0xfe0a4803ec80d],[0x1005002001012003,110601,4098051],[16387,0xfab00c03e9200,0xea8245803e8c0a]]) (
  TL [[0x1b016010005,4106245],[0x1001017003010004,0x9025002,0xfd000803ea801,0xfba01803f4003,61472903],[0x25017009010004,0xfd000403ef000,0xea88114138f082,61485637],[0x17010004003,4098053],[0x1010005004003009,22,0xfe003c03f680d],[0x1016001002005003,27,4098049]]))
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF true s28_T s28_t 6 11 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C7_0 : sp s28_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C7_1 : sp s28_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C7_2 : sp s28_chk7 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C7_3 : sp s28_chk7 6 24 := span_ok (by decide +kernel)
theorem s28_C7 : sp s28_chk7 30 0 := (range_split s28_C7_0 (range_split s28_C7_1 (range_split s28_C7_2 s28_C7_3)))
theorem s28_I7 : LevelNF true s28_T 7 30 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
noncomputable def s28_stT8 : BTree (Nat × Nat) := TN (
  TL [(0x4003002001007,53253),(0x400300200101c,53253),(0x400300200102b,53253),(0x4003002001010,53253),(0x4003002001014,53253),(0x400300200102c,53253),(0x400300200100b,53253),(0x400300f002001,53253)]) (
  TL [(0x2d004003002001,53253),(0x400300200102e,53253),(0x4003022002001,53253),(0x5004003002001,53279),(0x400300200101e,53253),(0x400300200102f,53253)])
noncomputable def s28_st8 (i : Nat) : List Nat := getW swAt (s28_stT8.get (0,0) i)
noncomputable def s28_hT8 : BTree (List Nat) := TN (
  TL [[0x1004003006002001,5,0x4e2230803e8802,0x4e24f0803ea802,0x4e2630c03e8803,0xfa2010138a3c3,0x4e2a71003ee004,0xea62320138b2c4,0xea6613c3a990cb,0xfc893c03f180f,0xfbc04803ee810],[0x1012003011010001,16386,0x4e2230403ea801,0xfaa00c3a9b3c1,0xfae00c138b8c3,0xfac0103a9c3c3,0x4e32b10138c1c4,0xea7222c03ea80b,0xea7a1303a9e28b,0xfba93403f424c,0xfd054803eb80f,61473362],[0x1001017016002004,24579,0x4e36f08138d3c0,0x4e3822003f4007],[0x1008004016018001,0x7017003002,0x4e2630403e8801,0xfae008138a3c1,0xfa6010138b802,0xea623181389804,0xea8892c3aa084b,0xea7423003e880c,0xfbc934138e28c,0xea8a23c03eb80f,0xea8e540138ea8f,0x4e3c7483aa4a50,61498066],[0x1002017016001004,0xb006003,0x4e24f083aa73c1,0xea9e92c3aa184b,0xeaa223c3a9d88c],[0x101b016010001005,0x6004003002,0x4e40a34138fbc1],[0x101c01f005001009,0x1b016010,0xfb8d04138b001,0xfacd08138c802,0xfa6d0c13898c3,0xfba02c3aaa3c3,0x4e4223403ef00c,0xfea03c138aa8d,0xeaaea403aaa890],[0x1019004023022010,0x101701b016003,0xfae0043a99840,0x4e24a04138b881,0xfae00c03eb802,0xeaa2a0c3aa2883,0xfae01803faa44,0xfb6918138a006,0xea8c21c03ed807,0xfb60203aa9287,0xfa403403faa49,0x4e44b343aac9cd]]) (
  TL [[0x1001017010004003,20482,0x4e3420c03f1800,0xeab64481391888,61532946],[0x1003017016010004,0xf006023002001,0x4e46f04138d3c0,0xfae01c03f2006,0xfb602c138e888],[0x100301b010016005,0x6004002001,0x4e34a0403ee800,0xeac0a183aaaa84,61543438],[0x101601b009005003,0x10004002001024,0xea8e10803ee800,0x4e48218138c084,0x4e4a22403fd007,0xeacc4403ab2090,61553680],[0x100301b005009010,0x1027004002001016,40,0x4e22304138c8c0,0xfba01813910c3,0xeaaea243aa4848,0xea7e1303aa588b,61557394],[0x1001017010005004,0x6003002,0xead8f04138d3c0,4124678]])
noncomputable def s28_h8 (i : Nat) : List Nat := s28_hT8.get [] i
noncomputable def s28_chk8 (j : Nat) : Bool := stOKF true s28_T s28_t 7 30 s28_st7 (s28_st8 j) (s28_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_0 : sp s28_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_1 : sp s28_chk8 6 8 := span_ok (by decide +kernel)
theorem s28_C8 : sp s28_chk8 14 0 := (range_split s28_C8_0 s28_C8_1)
theorem s28_I8 : LevelNF true s28_T 8 14 s28_st8 := levelStepF s28_B s28_W s28_I7 s28_C8
noncomputable def s28_stT9 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s28_st9 (i : Nat) : List Nat := getW swAt (s28_stT9.get (0,0) i)
noncomputable def s28_hT9 : BTree (List Nat) := 
  TL [[33558561,0xea661043a98840,0xea6e1083a9b241,0xea7610c3a9ca42,0xea701143a9ea43,0xea681183a9d245,0xea7811c3a9aa46,0xea7e1243a9f247,0xea869243aa0949,0xea8a1283aa2349,0xea929283aa394a,0xea8c1303aa634a,0xea949303aa414c,61496140]]
noncomputable def s28_h9 (i : Nat) : List Nat := s28_hT9.get [] i
noncomputable def s28_chk9 (j : Nat) : Bool := stOKF true s28_T s28_t 8 14 s28_st8 (s28_st9 j) (s28_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9 : sp s28_chk9 1 0 := span_ok (by decide +kernel)
theorem s28_I9 : LevelNF true s28_T 9 1 s28_st9 := levelStepF s28_B s28_W s28_I8 s28_C9
theorem s28_L : LowN true s28_R s28_T 10 := lowSearchF s28_B s28_I9 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfaaafaa8f8a8a8a8 0xfaaac888f8888888
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,14,46),(6,5,69)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0x3333333333333333,10,[0, 2, 3, 5, 4, 6]) := mkSlice (w:=0) s0_B s28_B s28_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,10,[0,2,3,5,4,6])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 1, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s0_kcAt (_ : Nat) : List Nat := []
def s0_permAt (_ : Nat) : List Nat := []
noncomputable def s0_t : FTabs := ⟨1, s0_cutAt, [(28,0x10000000),(3,8),(46,0x400000000000),(69,mk128 32 0),(49,0x2000000000000),(7,128),(11,2048),(19,524288),(29,0x20000000),(30,0x40000000),(35,0x800000000),(67,mk128 8 0),(105,mk128 0x20000000000 0),(92,mk128 0x10000000 0),(77,mk128 8192 0),(85,mk128 2097152 0),(101,mk128 0x2000000000 0),(108,mk128 0x100000000000 0)], 0, s0_kwAt, 0, s0_kcAt, 0, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s0_st9 (_ : Nat) : List Nat := []
theorem s0_I9 : LevelNF true s0_T 9 0 s0_st9 := by intro j hj; omega
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,196621)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 0 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s90_T : Nat := dup64 0xeac8e888eac00000
def s90_R : List Nat := [0, 1, 2, 3, 4, 5]
def s90_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22),(5,3,35)]
theorem s90_B : baseOK s90_T s90_R s90_E = true := by decide +kernel
theorem s90_L : LowN false s90_R s90_T 10 := lower_down s28_L

def s80_T : Nat := dup64 0xeee0eac0eee0eac0
def s80_R : List Nat := [0, 1, 2, 3, 4]
def s80_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s80_B : baseOK s80_T s80_R s80_E = true := by decide +kernel
theorem s80_L : LowN false s80_R s80_T 7 := lower_down s18_L

def s48_T : Nat := dup64 0xeeeaece8eeeaec00
def s48_R : List Nat := [0, 1, 2, 3, 4, 5]
def s48_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17),(5,3,35)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_S0 : SliceN true s48_R s48_T (dup64 0xffffffff,7,[0, 1, 3, 4, 2]) := mkSlice (w:=0) s48_B s18_B s18_L (by decide +kernel)
def s48_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,7,[0,1,3,4,2])
  | _ => (0,0,[])
theorem s48_Y : ∀ i < 1, SliceN true s48_R s48_T (s48_zAt i) := by
  intro i hi; interval_cases i
  · exact s48_S0
noncomputable def s48_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s48_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s48_cT.get (0,[]) i
noncomputable def s48_cutAt (i : Nat) : CutV := mkCutF true s48_zAt (s48_cAt i)
noncomputable def s48_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s48_kcAt (_ : Nat) : List Nat := []
def s48_permAt (_ : Nat) : List Nat := []
noncomputable def s48_t : FTabs := ⟨1, s48_cutAt, [(10,1024),(13,8192),(17,131072),(35,0x800000000),(22,4194304),(11,2048),(37,0x2000000000),(19,524288),(14,16384),(21,2097152),(25,33554432),(26,67108864),(38,0x4000000000),(42,0x40000000000),(49,0x2000000000000)], 0, s48_kwAt, 0, s48_kcAt, 0, s48_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_W : FTabsP true s48_R s48_T s48_t :=
  ⟨cutsGoodF s48_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s48_T (s48_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s48_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s48_T (s48_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s48_st6 (_ : Nat) : List Nat := []
theorem s48_I6 : LevelNF true s48_T 6 0 s48_st6 := by intro j hj; omega
noncomputable def s48_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s48_st7 (i : Nat) : List Nat := getW swAt (s48_stT7.get (0,0) i)
noncomputable def s48_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s48_h7 (i : Nat) : List Nat := s48_hT7.get [] i
noncomputable def s48_chk7 (j : Nat) : Bool := stOKF true s48_T s48_t 6 0 s48_st6 (s48_st7 j) (s48_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_C7 : sp s48_chk7 1 0 := span_ok (by decide +kernel)
theorem s48_I7 : LevelNF true s48_T 7 1 s48_st7 := levelStepF s48_B s48_W s48_I6 s48_C7
theorem s48_L : LowN true s48_R s48_T 8 := lowSearchF s48_B s48_I7 (by omega) (by decide +kernel)

def s101_T : Nat := dup64 0xeeeaece8eeeaec00
def s101_R : List Nat := [0, 1, 2, 3, 4, 5]
def s101_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17),(5,3,35)]
theorem s101_B : baseOK s101_T s101_R s101_E = true := by decide +kernel
theorem s101_L : LowN false s101_R s101_T 8 := lower_down s48_L

def s102_T : Nat := dup64 0xeac8eac0eac8eac0
def s102_R : List Nat := [0, 1, 2, 3, 4]
def s102_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s102_B : baseOK s102_T s102_R s102_E = true := by decide +kernel
theorem s102_L : LowN false s102_R s102_T 5 := lower_down s36_L

def s17_T : Nat := dup64 0xfefefeaafeeefaaa
def s17_R : List Nat := [0, 1, 2, 3, 4, 5]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (dup64 0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s17_B s18_B s18_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,7,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 1, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s17_kcAt (_ : Nat) : List Nat := []
def s17_permAt (_ : Nat) : List Nat := []
noncomputable def s17_t : FTabs := ⟨1, s17_cutAt, [(12,4096),(18,262144),(1,2),(42,0x40000000000),(52,0x10000000000000),(14,16384),(22,4194304),(26,67108864),(28,0x10000000),(3,8),(5,32),(9,512),(17,131072),(33,0x200000000),(44,0x100000000000),(50,0x4000000000000)], 0, s17_kwAt, 0, s17_kcAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s17_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st6 (_ : Nat) : List Nat := []
theorem s17_I6 : LevelNF true s17_T 6 0 s17_st6 := by intro j hj; omega
noncomputable def s17_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s17_st7 (i : Nat) : List Nat := getW swAt (s17_stT7.get (0,0) i)
noncomputable def s17_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s17_h7 (i : Nat) : List Nat := s17_hT7.get [] i
noncomputable def s17_chk7 (j : Nat) : Bool := stOKF true s17_T s17_t 6 0 s17_st6 (s17_st7 j) (s17_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C7 : sp s17_chk7 1 0 := span_ok (by decide +kernel)
theorem s17_I7 : LevelNF true s17_T 7 1 s17_st7 := levelStepF s17_B s17_W s17_I6 s17_C7
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchF s17_B s17_I7 (by omega) (by decide +kernel)

def s79_T : Nat := dup64 0xfefefeaafeeefaaa
def s79_R : List Nat := [0, 1, 2, 3, 4, 5]
def s79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s79_B : baseOK s79_T s79_R s79_E = true := by decide +kernel
theorem s79_L : LowN false s79_R s79_T 8 := lower_down s17_L

def s42_T : Nat := dup64 0xeeeaeeeaeeeae0c0
def s42_R : List Nat := [0, 1, 2, 3, 4, 5]
def s42_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,1,17),(5,1,33)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_S0 : SliceN true s42_R s42_T (dup64 0xffff0000ffff,7,[0, 1, 2, 5, 3]) := mkSlice (w:=0) s42_B s18_B s18_L (by decide +kernel)
def s42_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff,7,[0,1,2,5,3])
  | _ => (0,0,[])
theorem s42_Y : ∀ i < 1, SliceN true s42_R s42_T (s42_zAt i) := by
  intro i hi; interval_cases i
  · exact s42_S0
noncomputable def s42_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s42_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s42_cT.get (0,[]) i
noncomputable def s42_cutAt (i : Nat) : CutV := mkCutF true s42_zAt (s42_cAt i)
noncomputable def s42_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s42_kcAt (_ : Nat) : List Nat := []
def s42_permAt (_ : Nat) : List Nat := []
noncomputable def s42_t : FTabs := ⟨1, s42_cutAt, [(6,64),(13,8192),(17,131072),(33,0x200000000),(26,67108864),(7,128),(19,524288),(22,4194304),(38,0x4000000000),(42,0x40000000000),(14,16384),(21,2097152),(25,33554432),(35,0x800000000),(37,0x2000000000),(41,0x20000000000)], 0, s42_kwAt, 0, s42_kcAt, 0, s42_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s42_W : FTabsP true s42_R s42_T s42_t :=
  ⟨cutsGoodF s42_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s42_T (s42_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s42_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s42_T (s42_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s42_st6 (_ : Nat) : List Nat := []
theorem s42_I6 : LevelNF true s42_T 6 0 s42_st6 := by intro j hj; omega
noncomputable def s42_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s42_st7 (i : Nat) : List Nat := getW swAt (s42_stT7.get (0,0) i)
noncomputable def s42_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s42_h7 (i : Nat) : List Nat := s42_hT7.get [] i
noncomputable def s42_chk7 (j : Nat) : Bool := stOKF true s42_T s42_t 6 0 s42_st6 (s42_st7 j) (s42_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s42_C7 : sp s42_chk7 1 0 := span_ok (by decide +kernel)
theorem s42_I7 : LevelNF true s42_T 7 1 s42_st7 := levelStepF s42_B s42_W s42_I6 s42_C7
theorem s42_L : LowN true s42_R s42_T 8 := lowSearchF s42_B s42_I7 (by omega) (by decide +kernel)

def s94_T : Nat := dup64 0xeeeaeeeaeeeae0c0
def s94_R : List Nat := [0, 1, 2, 3, 4, 5]
def s94_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,1,17),(5,1,33)]
theorem s94_B : baseOK s94_T s94_R s94_E = true := by decide +kernel
theorem s94_L : LowN false s94_R s94_T 8 := lower_down s42_L

def s53_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_S0 : SliceN true s53_R s53_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s53_B s37_B s37_L (by decide +kernel)
def s53_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2,4])
  | _ => (0,0,[])
theorem s53_Y : ∀ i < 1, SliceN true s53_R s53_T (s53_zAt i) := by
  intro i hi; interval_cases i
  · exact s53_S0
noncomputable def s53_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s53_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s53_cT.get (0,[]) i
noncomputable def s53_cutAt (i : Nat) : CutV := mkCutF true s53_zAt (s53_cAt i)
noncomputable def s53_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s53_kcAt (_ : Nat) : List Nat := []
def s53_permAt (_ : Nat) : List Nat := []
noncomputable def s53_t : FTabs := ⟨1, s53_cutAt, [(3,8),(6,64),(9,512),(17,131072)], 0, s53_kwAt, 0, s53_kcAt, 0, s53_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_W : FTabsP true s53_R s53_T s53_t :=
  ⟨cutsGoodF s53_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s53_T (s53_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s53_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s53_T (s53_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s53_st3 (_ : Nat) : List Nat := []
theorem s53_I3 : LevelNF true s53_T 3 0 s53_st3 := by intro j hj; omega
noncomputable def s53_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s53_st4 (i : Nat) : List Nat := getW swAt (s53_stT4.get (0,0) i)
noncomputable def s53_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s53_h4 (i : Nat) : List Nat := s53_hT4.get [] i
noncomputable def s53_chk4 (j : Nat) : Bool := stOKF true s53_T s53_t 3 0 s53_st3 (s53_st4 j) (s53_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_C4 : sp s53_chk4 1 0 := span_ok (by decide +kernel)
theorem s53_I4 : LevelNF true s53_T 4 1 s53_st4 := levelStepF s53_B s53_W s53_I3 s53_C4
theorem s53_L : LowN true s53_R s53_T 5 := lowSearchF s53_B s53_I4 (by omega) (by decide +kernel)

def s114_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s114_R : List Nat := [0, 1, 2, 3, 4]
def s114_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s114_B : baseOK s114_T s114_R s114_E = true := by decide +kernel
theorem s114_L : LowN false s114_R s114_T 5 := lower_down s53_L

def s61_T : Nat := dup64 0xeaeaeaaaeac8e888
def s61_R : List Nat := [0, 1, 2, 3, 4, 5]
def s61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22),(5,1,33)]
theorem s61_B : baseOK s61_T s61_R s61_E = true := by decide +kernel
theorem s61_S0 : SliceN true s61_R s61_T (dup64 0xffffffff,8,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s61_B s38_B s38_L (by decide +kernel)
def s61_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,8,[0,1,2,3,4])
  | _ => (0,0,[])
theorem s61_Y : ∀ i < 1, SliceN true s61_R s61_T (s61_zAt i) := by
  intro i hi; interval_cases i
  · exact s61_S0
noncomputable def s61_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s61_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s61_cT.get (0,[]) i
noncomputable def s61_cutAt (i : Nat) : CutV := mkCutF true s61_zAt (s61_cAt i)
noncomputable def s61_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s61_kcAt (_ : Nat) : List Nat := []
def s61_permAt (_ : Nat) : List Nat := []
noncomputable def s61_t : FTabs := ⟨1, s61_cutAt, [(3,8),(13,8192),(22,4194304),(33,0x200000000),(14,16384),(25,33554432),(7,128),(11,2048),(19,524288),(46,0x400000000000),(37,0x2000000000),(41,0x20000000000),(49,0x2000000000000),(54,0x40000000000000)], 0, s61_kwAt, 0, s61_kcAt, 0, s61_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s61_W : FTabsP true s61_R s61_T s61_t :=
  ⟨cutsGoodF s61_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s61_T (s61_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s61_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s61_T (s61_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s61_st7 (_ : Nat) : List Nat := []
theorem s61_I7 : LevelNF true s61_T 7 0 s61_st7 := by intro j hj; omega
noncomputable def s61_stT8 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s61_st8 (i : Nat) : List Nat := getW swAt (s61_stT8.get (0,0) i)
noncomputable def s61_hT8 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s61_h8 (i : Nat) : List Nat := s61_hT8.get [] i
noncomputable def s61_chk8 (j : Nat) : Bool := stOKF true s61_T s61_t 7 0 s61_st7 (s61_st8 j) (s61_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s61_C8 : sp s61_chk8 1 0 := span_ok (by decide +kernel)
theorem s61_I8 : LevelNF true s61_T 8 1 s61_st8 := levelStepF s61_B s61_W s61_I7 s61_C8
theorem s61_L : LowN true s61_R s61_T 9 := lowSearchF s61_B s61_I8 (by omega) (by decide +kernel)

def s122_T : Nat := dup64 0xeaeaeaaaeac8e888
def s122_R : List Nat := [0, 1, 2, 3, 4, 5]
def s122_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22),(5,1,33)]
theorem s122_B : baseOK s122_T s122_R s122_E = true := by decide +kernel
theorem s122_L : LowN false s122_R s122_T 9 := lower_down s61_L

def s57_T : Nat := dup64 0xeaeaeae8eaeaea00
def s57_R : List Nat := [0, 1, 2, 3, 4, 5]
def s57_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17),(5,3,35)]
theorem s57_B : baseOK s57_T s57_R s57_E = true := by decide +kernel
theorem s57_S0 : SliceN true s57_R s57_T (dup64 0xff00ff00ff00ff,6,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s57_B s30_B s30_L (by decide +kernel)
def s57_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,6,[0,1,2,4,5])
  | _ => (0,0,[])
theorem s57_Y : ∀ i < 1, SliceN true s57_R s57_T (s57_zAt i) := by
  intro i hi; interval_cases i
  · exact s57_S0
noncomputable def s57_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s57_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s57_cT.get (0,[]) i
noncomputable def s57_cutAt (i : Nat) : CutV := mkCutF true s57_zAt (s57_cAt i)
noncomputable def s57_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s57_kcAt (_ : Nat) : List Nat := []
def s57_permAt (_ : Nat) : List Nat := []
noncomputable def s57_t : FTabs := ⟨1, s57_cutAt, [(9,512),(14,16384),(35,0x800000000),(17,131072),(22,4194304),(37,0x2000000000),(11,2048),(13,8192),(19,524288),(21,2097152),(38,0x4000000000),(41,0x20000000000),(49,0x2000000000000)], 0, s57_kwAt, 0, s57_kcAt, 0, s57_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s57_W : FTabsP true s57_R s57_T s57_t :=
  ⟨cutsGoodF s57_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s57_T (s57_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s57_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s57_T (s57_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s57_st5 (_ : Nat) : List Nat := []
theorem s57_I5 : LevelNF true s57_T 5 0 s57_st5 := by intro j hj; omega
noncomputable def s57_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s57_st6 (i : Nat) : List Nat := getW swAt (s57_stT6.get (0,0) i)
noncomputable def s57_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s57_h6 (i : Nat) : List Nat := s57_hT6.get [] i
noncomputable def s57_chk6 (j : Nat) : Bool := stOKF true s57_T s57_t 5 0 s57_st5 (s57_st6 j) (s57_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s57_C6 : sp s57_chk6 1 0 := span_ok (by decide +kernel)
theorem s57_I6 : LevelNF true s57_T 6 1 s57_st6 := levelStepF s57_B s57_W s57_I5 s57_C6
theorem s57_L : LowN true s57_R s57_T 7 := lowSearchF s57_B s57_I6 (by omega) (by decide +kernel)

def s118_T : Nat := dup64 0xeaeaeae8eaeaea00
def s118_R : List Nat := [0, 1, 2, 3, 4, 5]
def s118_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17),(5,3,35)]
theorem s118_B : baseOK s118_T s118_R s118_E = true := by decide +kernel
theorem s118_L : LowN false s118_R s118_T 7 := lower_down s57_L

def s104_T : Nat := dup64 0xeae8ea00eae8ea00
def s104_R : List Nat := [0, 1, 2, 3, 4]
def s104_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s104_B : baseOK s104_T s104_R s104_E = true := by decide +kernel
theorem s104_L : LowN false s104_R s104_T 6 := lower_down s30_L

def s59_T : Nat := dup64 0xeaeaea00eaaac000
def s59_R : List Nat := [0, 1, 2, 3, 4, 5]
def s59_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,9,41)]
theorem s59_B : baseOK s59_T s59_R s59_E = true := by decide +kernel
theorem s59_S0 : SliceN true s59_R s59_T (dup64 0xcccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) s59_B s18_B s18_L (by decide +kernel)
def s59_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,7,[0,2,3,4,5])
  | _ => (0,0,[])
theorem s59_Y : ∀ i < 1, SliceN true s59_R s59_T (s59_zAt i) := by
  intro i hi; interval_cases i
  · exact s59_S0
noncomputable def s59_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s59_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s59_cT.get (0,[]) i
noncomputable def s59_cutAt (i : Nat) : CutV := mkCutF true s59_zAt (s59_cAt i)
noncomputable def s59_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s59_kcAt (_ : Nat) : List Nat := []
def s59_permAt (_ : Nat) : List Nat := []
noncomputable def s59_t : FTabs := ⟨1, s59_cutAt, [(14,16384),(17,131072),(41,0x20000000000),(54,0x40000000000000),(15,32768),(30,0x40000000),(19,524288),(21,2097152),(25,33554432),(46,0x400000000000),(43,0x80000000000),(45,0x200000000000),(49,0x2000000000000)], 0, s59_kwAt, 0, s59_kcAt, 0, s59_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s59_W : FTabsP true s59_R s59_T s59_t :=
  ⟨cutsGoodF s59_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s59_T (s59_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s59_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s59_T (s59_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s59_st6 (_ : Nat) : List Nat := []
theorem s59_I6 : LevelNF true s59_T 6 0 s59_st6 := by intro j hj; omega
noncomputable def s59_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,13)]
noncomputable def s59_st7 (i : Nat) : List Nat := getW swAt (s59_stT7.get (0,0) i)
noncomputable def s59_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s59_h7 (i : Nat) : List Nat := s59_hT7.get [] i
noncomputable def s59_chk7 (j : Nat) : Bool := stOKF true s59_T s59_t 6 0 s59_st6 (s59_st7 j) (s59_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s59_C7 : sp s59_chk7 1 0 := span_ok (by decide +kernel)
theorem s59_I7 : LevelNF true s59_T 7 1 s59_st7 := levelStepF s59_B s59_W s59_I6 s59_C7
theorem s59_L : LowN true s59_R s59_T 8 := lowSearchF s59_B s59_I7 (by omega) (by decide +kernel)

def s120_T : Nat := dup64 0xeaeaea00eaaac000
def s120_R : List Nat := [0, 1, 2, 3, 4, 5]
def s120_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,9,41)]
theorem s120_B : baseOK s120_T s120_R s120_E = true := by decide +kernel
theorem s120_L : LowN false s120_R s120_T 8 := lower_down s59_L

def s58_T : Nat := dup64 0xeaeaeae8eaeaeae8
def s58_R : List Nat := [0, 1, 2, 3, 4]
def s58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s58_B : baseOK s58_T s58_R s58_E = true := by decide +kernel
theorem s58_S0 : SliceN true s58_R s58_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s58_B s33_B s33_L (by decide +kernel)
def s58_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s58_Y : ∀ i < 1, SliceN true s58_R s58_T (s58_zAt i) := by
  intro i hi; interval_cases i
  · exact s58_S0
noncomputable def s58_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s58_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s58_cT.get (0,[]) i
noncomputable def s58_cutAt (i : Nat) : CutV := mkCutF true s58_zAt (s58_cAt i)
noncomputable def s58_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s58_kcAt (_ : Nat) : List Nat := []
def s58_permAt (_ : Nat) : List Nat := []
noncomputable def s58_t : FTabs := ⟨1, s58_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(14,16384),(22,4194304)], 0, s58_kwAt, 0, s58_kcAt, 0, s58_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s58_W : FTabsP true s58_R s58_T s58_t :=
  ⟨cutsGoodF s58_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s58_T (s58_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s58_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s58_T (s58_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s58_st4 (_ : Nat) : List Nat := []
theorem s58_I4 : LevelNF true s58_T 4 0 s58_st4 := by intro j hj; omega
noncomputable def s58_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s58_st5 (i : Nat) : List Nat := getW swAt (s58_stT5.get (0,0) i)
noncomputable def s58_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s58_h5 (i : Nat) : List Nat := s58_hT5.get [] i
noncomputable def s58_chk5 (j : Nat) : Bool := stOKF true s58_T s58_t 4 0 s58_st4 (s58_st5 j) (s58_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s58_C5 : sp s58_chk5 1 0 := span_ok (by decide +kernel)
theorem s58_I5 : LevelNF true s58_T 5 1 s58_st5 := levelStepF s58_B s58_W s58_I4 s58_C5
theorem s58_L : LowN true s58_R s58_T 6 := lowSearchF s58_B s58_I5 (by omega) (by decide +kernel)

def s119_T : Nat := dup64 0xeaeaeae8eaeaeae8
def s119_R : List Nat := [0, 1, 2, 3, 4]
def s119_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s119_B : baseOK s119_T s119_R s119_E = true := by decide +kernel
theorem s119_L : LowN false s119_R s119_T 6 := lower_down s58_L

def s56_T : Nat := dup64 0xeaaac888eaaac888
def s56_R : List Nat := [0, 1, 2, 3, 4]
def s56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
theorem s56_S0 : SliceN true s56_R s56_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s56_B s37_B s37_L (by decide +kernel)
def s56_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s56_Y : ∀ i < 1, SliceN true s56_R s56_T (s56_zAt i) := by
  intro i hi; interval_cases i
  · exact s56_S0
noncomputable def s56_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s56_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s56_cT.get (0,[]) i
noncomputable def s56_cutAt (i : Nat) : CutV := mkCutF true s56_zAt (s56_cAt i)
noncomputable def s56_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s56_kcAt (_ : Nat) : List Nat := []
def s56_permAt (_ : Nat) : List Nat := []
noncomputable def s56_t : FTabs := ⟨1, s56_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s56_kwAt, 0, s56_kcAt, 0, s56_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s56_W : FTabsP true s56_R s56_T s56_t :=
  ⟨cutsGoodF s56_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s56_T (s56_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s56_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s56_T (s56_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s56_st3 (_ : Nat) : List Nat := []
theorem s56_I3 : LevelNF true s56_T 3 0 s56_st3 := by intro j hj; omega
noncomputable def s56_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s56_st4 (i : Nat) : List Nat := getW swAt (s56_stT4.get (0,0) i)
noncomputable def s56_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s56_h4 (i : Nat) : List Nat := s56_hT4.get [] i
noncomputable def s56_chk4 (j : Nat) : Bool := stOKF true s56_T s56_t 3 0 s56_st3 (s56_st4 j) (s56_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s56_C4 : sp s56_chk4 1 0 := span_ok (by decide +kernel)
theorem s56_I4 : LevelNF true s56_T 4 1 s56_st4 := levelStepF s56_B s56_W s56_I3 s56_C4
theorem s56_L : LowN true s56_R s56_T 5 := lowSearchF s56_B s56_I4 (by omega) (by decide +kernel)

def s117_T : Nat := dup64 0xeaaac888eaaac888
def s117_R : List Nat := [0, 1, 2, 3, 4]
def s117_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s117_B : baseOK s117_T s117_R s117_E = true := by decide +kernel
theorem s117_L : LowN false s117_R s117_T 5 := lower_down s56_L

def s110_T : Nat := dup64 0xa8808080a8808080
def s110_R : List Nat := [0, 1, 2, 3, 4]
def s110_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27)]
theorem s110_B : baseOK s110_T s110_R s110_E = true := by decide +kernel
theorem s110_L : LowN false s110_R s110_T 6 := lower_down s34_L

def s51_T : Nat := dup64 0xeaaae888eaaae888
def s51_R : List Nat := [0, 1, 2, 3, 4]
def s51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_S0 : SliceN true s51_R s51_T (dup64 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s51_B s33_B s33_L (by decide +kernel)
def s51_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | _ => (0,0,[])
theorem s51_Y : ∀ i < 1, SliceN true s51_R s51_T (s51_zAt i) := by
  intro i hi; interval_cases i
  · exact s51_S0
noncomputable def s51_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s51_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s51_cT.get (0,[]) i
noncomputable def s51_cutAt (i : Nat) : CutV := mkCutF true s51_zAt (s51_cAt i)
noncomputable def s51_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s51_kcAt (_ : Nat) : List Nat := []
def s51_permAt (_ : Nat) : List Nat := []
noncomputable def s51_t : FTabs := ⟨1, s51_cutAt, [(3,8),(13,8192),(17,131072),(14,16384),(7,128),(11,2048),(30,0x40000000),(21,2097152),(25,33554432)], 0, s51_kwAt, 0, s51_kcAt, 0, s51_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s51_W : FTabsP true s51_R s51_T s51_t :=
  ⟨cutsGoodF s51_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s51_T (s51_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s51_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s51_T (s51_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s51_st4 (_ : Nat) : List Nat := []
theorem s51_I4 : LevelNF true s51_T 4 0 s51_st4 := by intro j hj; omega
noncomputable def s51_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s51_st5 (i : Nat) : List Nat := getW swAt (s51_stT5.get (0,0) i)
noncomputable def s51_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s51_h5 (i : Nat) : List Nat := s51_hT5.get [] i
noncomputable def s51_chk5 (j : Nat) : Bool := stOKF true s51_T s51_t 4 0 s51_st4 (s51_st5 j) (s51_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s51_C5 : sp s51_chk5 1 0 := span_ok (by decide +kernel)
theorem s51_I5 : LevelNF true s51_T 5 1 s51_st5 := levelStepF s51_B s51_W s51_I4 s51_C5
theorem s51_L : LowN true s51_R s51_T 6 := lowSearchF s51_B s51_I5 (by omega) (by decide +kernel)

def s112_T : Nat := dup64 0xeaaae888eaaae888
def s112_R : List Nat := [0, 1, 2, 3, 4]
def s112_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem s112_B : baseOK s112_T s112_R s112_E = true := by decide +kernel
theorem s112_L : LowN false s112_R s112_T 6 := lower_down s51_L

def s105_T : Nat := dup64 0xa880a880a880a880
def s105_R : List Nat := [0, 1, 2, 3]
def s105_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s105_B : baseOK s105_T s105_R s105_E = true := by decide +kernel
theorem s105_L : LowN false s105_R s105_T 5 := lower_down s31_L

def s107_T : Nat := dup64 0xeae8eae8eae8eae8
def s107_R : List Nat := [0, 1, 2, 3]
def s107_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s107_B : baseOK s107_T s107_R s107_E = true := by decide +kernel
theorem s107_L : LowN false s107_R s107_T 5 := lower_down s33_L

def s123_T : Nat := dup64 0xeac8e888eac8e888
def s123_R : List Nat := [0, 1, 2, 3, 4]
def s123_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22)]
theorem s123_B : baseOK s123_T s123_R s123_E = true := by decide +kernel
theorem s123_L : LowN false s123_R s123_T 8 := lower_down s38_L

def s111_T : Nat := dup64 0xe888e888e888e888
def s111_R : List Nat := [0, 1, 2, 3]
def s111_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s111_B : baseOK s111_T s111_R s111_E = true := by decide +kernel
theorem s111_L : LowN false s111_R s111_T 5 := lower_down s35_L

def s103_T : Nat := dup64 0xeac8eac8eac8eac8
def s103_R : List Nat := [0, 1, 2, 3]
def s103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s103_B : baseOK s103_T s103_R s103_E = true := by decide +kernel
theorem s103_L : LowN false s103_R s103_T 4 := lower_down s37_L

def s106_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s106_R : List Nat := [0, 1, 2]
def s106_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s106_B : baseOK s106_T s106_R s106_E = true := by decide +kernel
theorem s106_L : LowN false s106_R s106_T 4 := lower_down s32_L

def s62_T : Nat := mk128 0xfaaafaa8f8a8a8a8 0xfaaac888f8888888
def s62_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,14,46),(6,5,69)]
theorem s62_B : baseOK s62_T s62_R s62_E = true := by decide +kernel
theorem s62_S0 : SliceN false s62_R s62_T (dup64 0x3333333333333333,10,[0, 2, 3, 5, 4, 6]) := mkSlice (w:=0) s62_B s90_B s90_L (by decide +kernel)
theorem s62_S1 : SliceN false s62_R s62_T (dup64 0x2222222222222222,7,[2, 5, 4, 6, 3]) := mkSlice (w:=1) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S2 : SliceN false s62_R s62_T (dup64 0xff00ff00ff00ff00,8,[0, 2, 5, 4, 1, 6]) := mkSlice (w:=8) s62_B s101_B s101_L (by decide +kernel)
theorem s62_S3 : SliceN false s62_R s62_T (dup64 0x3333000033330000,5,[0, 2, 3, 5, 6]) := mkSlice (w:=16) s62_B s102_B s102_L (by decide +kernel)
theorem s62_S4 : SliceN false s62_R s62_T (dup64 0xaaaaaaaaaaaaaaaa,8,[1, 2, 5, 4, 6, 3]) := mkSlice (w:=1) s62_B s79_B s79_L (by decide +kernel)
theorem s62_S5 : SliceN false s62_R s62_T (dup64 0xf0f0f0f0f0f0f0f0,8,[0, 3, 4, 5, 1, 6]) := mkSlice (w:=4) s62_B s94_B s94_L (by decide +kernel)
theorem s62_S6 : SliceN false s62_R s62_T (dup64 0xffff0000,5,[0, 2, 3, 1, 6]) := mkSlice (w:=16) s62_B s102_B s102_L (by decide +kernel)
theorem s62_S7 : SliceN false s62_R s62_T (0xf0f0f0f0f0f0f0f0,7,[0, 3, 4, 1, 5]) := mkSlice (w:=4) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S8 : SliceN false s62_R s62_T (mk128 0xffff0000ffff0000 0,5,[0, 2, 3, 1, 5]) := mkSlice (w:=80) s62_B s114_B s114_L (by decide +kernel)
theorem s62_S9 : SliceN false s62_R s62_T (mk128 0xffffffffffffffff 0,9,[0, 2, 3, 5, 4, 1]) := mkSlice (w:=64) s62_B s122_B s122_L (by decide +kernel)
theorem s62_S10 : SliceN false s62_R s62_T (dup64 0xffffffff00000000,7,[0, 2, 3, 1, 4, 6]) := mkSlice (w:=32) s62_B s118_B s118_L (by decide +kernel)
theorem s62_S11 : SliceN false s62_R s62_T (dup64 0xff00ff00,5,[0, 2, 4, 1, 6]) := mkSlice (w:=8) s62_B s102_B s102_L (by decide +kernel)
theorem s62_S12 : SliceN false s62_R s62_T (dup64 0xffff00000000,6,[0, 2, 3, 1, 6]) := mkSlice (w:=32) s62_B s104_B s104_L (by decide +kernel)
theorem s62_S13 : SliceN false s62_R s62_T (0xffffffffffffffff,8,[0, 2, 3, 4, 1, 5]) := mkSlice (w:=0) s62_B s120_B s120_L (by decide +kernel)
theorem s62_S14 : SliceN false s62_R s62_T (mk128 0xffffffff00000000 0,6,[0, 2, 3, 1, 4]) := mkSlice (w:=96) s62_B s119_B s119_L (by decide +kernel)
theorem s62_S15 : SliceN false s62_R s62_T (dup64 0x3030303030303030,7,[0, 3, 4, 6, 5]) := mkSlice (w:=4) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S16 : SliceN false s62_R s62_T (0xff00ff00ff00ff00,7,[0, 2, 4, 1, 5]) := mkSlice (w:=8) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S17 : SliceN false s62_R s62_T (dup64 0xff000000ff00,6,[0, 2, 5, 1, 6]) := mkSlice (w:=8) s62_B s104_B s104_L (by decide +kernel)
theorem s62_S18 : SliceN false s62_R s62_T (mk128 0xffffffff 0,5,[0, 2, 3, 4, 1]) := mkSlice (w:=64) s62_B s117_B s117_L (by decide +kernel)
theorem s62_S19 : SliceN false s62_R s62_T (dup64 0x333300003333,6,[6, 0, 2, 3, 5]) := mkSlice (w:=0) s62_B s110_B s110_L (by decide +kernel)
theorem s62_S20 : SliceN false s62_R s62_T (mk128 0xffff0000ffff 0,6,[0, 2, 3, 5, 1]) := mkSlice (w:=64) s62_B s112_B s112_L (by decide +kernel)
theorem s62_S21 : SliceN false s62_R s62_T (dup64 0x330000003300,5,[6, 0, 2, 5]) := mkSlice (w:=8) s62_B s105_B s105_L (by decide +kernel)
theorem s62_S22 : SliceN false s62_R s62_T (mk128 0xff000000ff00 0,5,[0, 2, 5, 1]) := mkSlice (w:=72) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S23 : SliceN false s62_R s62_T (mk128 0xffff00000000 0,5,[0, 2, 3, 1]) := mkSlice (w:=96) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S24 : SliceN false s62_R s62_T (mk128 0x3333333333333333 0,8,[0, 2, 3, 5, 4]) := mkSlice (w:=64) s62_B s123_B s123_L (by decide +kernel)
theorem s62_S25 : SliceN false s62_R s62_T (mk128 0x333300003333 0,5,[0, 2, 3, 5]) := mkSlice (w:=64) s62_B s111_B s111_L (by decide +kernel)
theorem s62_S26 : SliceN false s62_R s62_T (mk128 0xff00ff00 0,4,[0, 2, 4, 1]) := mkSlice (w:=72) s62_B s103_B s103_L (by decide +kernel)
theorem s62_S27 : SliceN false s62_R s62_T (mk128 0x3333333300000000 0,5,[0, 2, 3, 4]) := mkSlice (w:=96) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S28 : SliceN false s62_R s62_T (dup64 0x333300000000,5,[6, 0, 2, 3]) := mkSlice (w:=32) s62_B s105_B s105_L (by decide +kernel)
theorem s62_S29 : SliceN false s62_R s62_T (mk128 0x3300330033003300 0,5,[2, 0, 5, 4]) := mkSlice (w:=72) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S30 : SliceN false s62_R s62_T (mk128 0x333300000000 0,4,[0, 2, 3]) := mkSlice (w:=96) s62_B s106_B s106_L (by decide +kernel)
def s62_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,10,[0,2,3,5,4,6])
  | 1 => (dup64 0x2222222222222222,7,[2,5,4,6,3])
  | 2 => (dup64 0xff00ff00ff00ff00,8,[0,2,5,4,1,6])
  | 3 => (dup64 0x3333000033330000,5,[0,2,3,5,6])
  | 4 => (dup64 0xaaaaaaaaaaaaaaaa,8,[1,2,5,4,6,3])
  | 5 => (dup64 0xf0f0f0f0f0f0f0f0,8,[0,3,4,5,1,6])
  | 6 => (dup64 0xffff0000,5,[0,2,3,1,6])
  | 7 => (0xf0f0f0f0f0f0f0f0,7,[0,3,4,1,5])
  | 8 => (mk128 0xffff0000ffff0000 0,5,[0,2,3,1,5])
  | 9 => (mk128 0xffffffffffffffff 0,9,[0,2,3,5,4,1])
  | 10 => (dup64 0xffffffff00000000,7,[0,2,3,1,4,6])
  | 11 => (dup64 0xff00ff00,5,[0,2,4,1,6])
  | 12 => (dup64 0xffff00000000,6,[0,2,3,1,6])
  | 13 => (0xffffffffffffffff,8,[0,2,3,4,1,5])
  | 14 => (mk128 0xffffffff00000000 0,6,[0,2,3,1,4])
  | 15 => (dup64 0x3030303030303030,7,[0,3,4,6,5])
  | 16 => (0xff00ff00ff00ff00,7,[0,2,4,1,5])
  | 17 => (dup64 0xff000000ff00,6,[0,2,5,1,6])
  | 18 => (mk128 0xffffffff 0,5,[0,2,3,4,1])
  | 19 => (dup64 0x333300003333,6,[6,0,2,3,5])
  | 20 => (mk128 0xffff0000ffff 0,6,[0,2,3,5,1])
  | 21 => (dup64 0x330000003300,5,[6,0,2,5])
  | 22 => (mk128 0xff000000ff00 0,5,[0,2,5,1])
  | 23 => (mk128 0xffff00000000 0,5,[0,2,3,1])
  | 24 => (mk128 0x3333333333333333 0,8,[0,2,3,5,4])
  | 25 => (mk128 0x333300003333 0,5,[0,2,3,5])
  | 26 => (mk128 0xff00ff00 0,4,[0,2,4,1])
  | 27 => (mk128 0x3333333300000000 0,5,[0,2,3,4])
  | 28 => (dup64 0x333300000000,5,[6,0,2,3])
  | 29 => (mk128 0x3300330033003300 0,5,[2,0,5,4])
  | 30 => (mk128 0x333300000000 0,4,[0,2,3])
  | _ => (0,0,[])
theorem s62_Y : ∀ i < 31, SliceN false s62_R s62_T (s62_zAt i) := by
  intro i hi; interval_cases i
  · exact s62_S0
  · exact s62_S1
  · exact s62_S2
  · exact s62_S3
  · exact s62_S4
  · exact s62_S5
  · exact s62_S6
  · exact s62_S7
  · exact s62_S8
  · exact s62_S9
  · exact s62_S10
  · exact s62_S11
  · exact s62_S12
  · exact s62_S13
  · exact s62_S14
  · exact s62_S15
  · exact s62_S16
  · exact s62_S17
  · exact s62_S18
  · exact s62_S19
  · exact s62_S20
  · exact s62_S21
  · exact s62_S22
  · exact s62_S23
  · exact s62_S24
  · exact s62_S25
  · exact s62_S26
  · exact s62_S27
  · exact s62_S28
  · exact s62_S29
  · exact s62_S30
noncomputable def s62_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(3,[]),(4,[(1,1,3)]),(0,[(0,0,1),(1,4,6)]),(5,[])]) (
  TL [(16,[(1,0,4),(0,5,3)]),(28,[]),(24,[]),(0,[(0,1,2)]),(5,[(1,1,3)]),(7,[(1,1,4)]),(7,[(1,0,1)]),(9,[(0,1,2),(1,6,0)])])) (TN (
  TL [(0,[(1,3,4),(0,0,2)]),(5,[(1,2,3)]),(13,[(1,3,5)]),(0,[(0,0,2),(1,3,4),(0,7,2)]),(5,[(1,2,3),(0,6,1)]),(16,[(1,2,4)]),(0,[(0,0,4)]),(20,[])]) (
  TL [(0,[(1,2,3)]),(0,[(1,2,3),(0,6,0)]),(0,[(1,2,3),(0,6,1)]),(0,[(1,2,3),(0,6,4)]),(29,[]),(30,[]),(7,[(0,2,4),(1,5,3)]),(7,[(0,2,4)])]))) (TN (TN (
  TL [(5,[(0,1,2)]),(1,[(0,2,4)]),(9,[(1,0,1),(0,6,2)]),(4,[(0,2,5)]),(5,[(0,1,3)]),(1,[(0,1,4)]),(4,[(0,2,3)]),(5,[(0,2,3)])]) (
  TL [(15,[(0,1,4)]),(9,[(0,1,2),(0,2,3),(1,7,4)]),(0,[(1,3,4),(0,1,2)]),(0,[(0,1,2),(1,4,3),(0,6,7)]),(16,[(1,2,4),(0,5,1)]),(7,[(1,2,4),(0,5,1)]),(7,[(1,2,4)]),(0,[(0,1,4)])])) (
  TL [(7,[(0,0,4),(1,5,1)]),(0,[(0,1,2),(0,0,2),(0,7,3)]),(0,[(0,1,2),(0,2,3),(0,0,3)]),(4,[(1,1,5)]),(4,[(1,1,5),(0,6,4)]),(0,[(0,1,3),(0,0,3)]),(4,[(0,1,2)]),(24,[(0,0,3)])]))) (TN (TN (TN (
  TL [(11,[]),(12,[]),(13,[(0,0,5)]),(14,[]),(2,[(0,0,1)]),(15,[]),(0,[(0,1,2),(0,0,1)]),(9,[(0,1,2),(0,0,1)])]) (
  TL [(9,[(0,1,2),(0,2,3)]),(7,[(0,1,4),(1,5,0)]),(16,[(0,1,4),(1,5,0)]),(0,[(0,1,2),(0,3,6)]),(7,[(0,1,4)]),(16,[(0,1,4)]),(0,[(0,1,2),(0,0,6),(1,7,3)]),(0,[(0,1,2),(1,3,6)])])) (
  TL [(15,[(0,0,4)]),(4,[(1,1,2)]),(7,[(0,0,4)]),(4,[(1,1,2),(0,6,5)]),(5,[(0,0,3),(1,6,1)]),(16,[(0,0,4)]),(0,[(0,0,3),(0,2,6)]),(4,[(0,2,5),(1,6,1)])])) (TN (TN (
  TL [(13,[(0,3,5)]),(2,[(1,0,1)]),(0,[(0,0,2)]),(4,[(1,3,5)]),(0,[(0,0,2),(1,4,6)]),(16,[(1,0,2)]),(9,[(0,0,2),(1,6,4)]),(4,[(1,3,5),(0,6,2)])]) (
  TL [(24,[(1,1,4)]),(0,[(0,2,4)]),(0,[(1,3,4),(0,6,2)]),(9,[(0,2,3)]),(16,[(0,2,4),(1,5,3)]),(16,[(0,2,4)]),(0,[(1,2,4)]),(0,[(1,2,4),(0,6,0)])])) (
  TL [(0,[(0,2,3),(0,0,3)]),(2,[(1,1,2)]),(0,[(0,0,3),(0,2,3),(1,7,4)]),(0,[(0,0,3),(1,3,4),(0,7,2)]),(26,[]),(4,[(0,4,5)]),(0,[(1,3,4),(0,0,3)]),(4,[(1,2,3)])])))) (TN (TN (TN (TN (
  TL [(6,[]),(7,[(1,0,2)]),(8,[]),(9,[(0,0,1),(1,6,4)]),(10,[]),(7,[]),(9,[(0,0,1)]),(0,[(0,0,1),(0,3,6)])]) (
  TL [(16,[(1,0,1)]),(5,[(1,0,1),(0,6,2)]),(5,[(1,0,1),(0,6,3)]),(7,[(1,0,1),(0,5,4)]),(16,[(1,0,1),(0,5,4)]),(9,[(0,1,2)]),(5,[(0,1,2),(1,6,0)]),(5,[(0,1,2),(1,6,3)])])) (TN (
  TL [(21,[]),(22,[]),(5,[(0,0,2)]),(23,[]),(0,[(0,1,2),(0,0,2),(1,7,4)]),(9,[(1,0,4),(0,6,1)]),(9,[(1,0,4)]),(0,[(0,0,3)])]) (
  TL [(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(1,4,3),(0,2,6),(0,0,7)]),(0,[(1,4,3),(0,2,6),(0,1,7)]),(15,[(1,2,4),(0,5,1)])]))) (TN (TN (
  TL [(1,[(0,1,2)]),(15,[(0,2,4)]),(17,[]),(18,[]),(9,[(1,0,1),(0,6,3)]),(19,[]),(9,[(1,0,1)]),(13,[(0,3,5),(1,6,4)])]) (
  TL [(0,[(1,3,4),(0,6,1)]),(0,[(0,1,3),(1,6,4)]),(0,[(0,1,3)]),(9,[(0,1,3)]),(0,[(0,1,3),(1,6,4),(0,2,7)]),(9,[(0,1,3),(1,6,4)]),(0,[(1,2,4),(0,1,3)]),(0,[(0,1,3),(1,2,4),(0,7,3)])])) (
  TL [(4,[(0,1,4)]),(25,[]),(1,[(0,0,3)]),(0,[(1,2,4),(0,0,3)]),(5,[(1,1,2)]),(0,[(0,0,3),(1,2,4),(0,6,7)]),(0,[(0,0,3),(1,2,4),(0,7,3)]),(5,[(1,1,2),(0,6,3)])]))) (TN (TN (TN (
  TL [(4,[(0,1,5)]),(0,[(0,1,2),(0,2,3),(0,0,1)]),(0,[(0,0,1),(0,1,2),(0,2,3),(1,6,8)]),(5,[(1,0,1)]),(16,[]),(0,[(0,2,3),(0,0,1)]),(0,[(0,0,1),(0,2,3),(1,6,7)]),(4,[(0,3,5)])]) (
  TL [(16,[(1,1,4)]),(0,[(0,1,2),(0,2,3),(1,3,6)]),(4,[(0,1,3)]),(0,[(0,1,2),(1,3,4),(0,7,2)]),(0,[(0,1,2),(1,2,4)]),(0,[(0,1,2),(1,2,4),(0,7,3)]),(0,[(0,1,2),(0,2,3),(1,7,4)]),(0,[(0,2,3),(0,1,2)])])) (
  TL [(0,[(0,0,3),(1,2,6)]),(4,[(1,2,5)]),(9,[(0,0,3)]),(0,[(0,1,2),(0,0,3)]),(4,[(0,1,5),(1,6,2)]),(0,[(0,0,3),(0,1,2),(1,6,7)]),(16,[(0,0,4),(1,5,1)]),(0,[(0,0,3),(0,1,2),(1,6,7),(0,2,3)])])) (TN (TN (
  TL [(0,[(0,0,2),(1,6,4),(0,7,3)]),(9,[(0,0,2)]),(0,[(0,0,2),(0,3,6)]),(5,[(0,0,3)]),(5,[(0,0,1)]),(1,[(0,0,4)]),(0,[(0,1,2),(0,0,2)]),(9,[(0,1,2),(0,0,2)])]) (
  TL [(0,[(0,2,3),(1,6,4)]),(0,[(1,2,4),(0,6,3)]),(0,[(1,2,4),(0,6,3),(0,0,7)]),(1,[(1,2,4),(0,5,1)]),(0,[(1,2,4),(0,6,3),(0,1,7)]),(0,[(0,2,3)]),(9,[(0,2,3),(1,6,0)]),(9,[(0,2,3),(1,6,4)])])) (
  TL [(4,[(1,2,3),(0,6,5)]),(13,[(1,0,5)]),(5,[(1,0,3)]),(7,[(1,0,4)]),(16,[(1,0,4)]),(1,[(1,0,4)]),(15,[(1,0,4)]),(27,[])]))))
noncomputable def s62_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s62_cT.get (0,[]) i
noncomputable def s62_cutAt (i : Nat) : CutV := mkCutF false s62_zAt (s62_cAt i)
noncomputable def s62_kwT : BTree KwD := TN (TN (TN (TN (TN (
  TL [(105,22,104,3,97,28),(28,97,20,105,12,49),(49,14,33,28,48,3),(69,26,68,3,65,28),(49,14,48,3,33,28),(28,97,24,69,20,105),(28,97,24,69,12,49),(49,14,33,28,17,46)]) (
  TL [(46,17,44,3,14,49),(46,25,14,49,42,28),(46,73,44,3,14,105),(46,89,14,105,42,28),(69,26,68,3,89,28),(46,25,44,3,26,28),(69,26,68,3,25,28),(49,14,21,46,52,3)])) (
  TL [(49,14,56,3,33,28),(28,97,56,69,20,105),(105,21,97,28,73,49),(105,21,73,49,41,69),(105,14,104,3,73,46),(46,21,44,3,42,28),(69,58,84,3,65,46),(46,25,44,3,58,28)])) (TN (
  TL [(49,14,25,46,48,3),(46,97,44,3,38,105),(28,97,25,69,20,105),(28,97,20,105,44,49),(28,97,44,49,25,69),(69,42,68,3,65,46),(49,14,52,3,17,46),(28,97,25,69,12,49)]) (
  TL [(69,26,100,3,65,28),(28,97,26,69,22,105),(28,97,26,69,14,49),(28,97,22,105,14,49),(49,14,48,3,45,28),(49,14,45,28,17,46),(46,21,54,28,14,49),(69,56,65,28,68,49)]))) (TN (TN (TN (
  TL [(46,21,38,28,13,3),(46,25,44,3,42,28),(49,14,48,3,41,28),(49,14,41,28,17,46),(46,25,42,28,14,49),(46,17,14,49,44,3),(105,38,104,3,97,46),(28,97,52,105,12,49)]) (
  TL [(105,52,97,28,120,3),(46,73,14,105,42,69),(69,26,70,3,65,28),(105,22,97,28,106,3),(46,89,56,28,14,105),(69,56,52,49,65,28),(105,52,97,28,56,49),(28,97,25,69,21,105)])) (
  TL [(46,65,44,3,42,69),(46,97,42,69,14,105),(46,97,14,105,44,3),(46,97,38,105,44,3),(105,21,73,49,97,28),(105,21,97,28,41,69),(105,21,41,69,73,49),(28,97,12,49,24,69)])) (TN (
  TL [(49,14,52,3,33,28),(49,14,25,46,52,3),(46,21,44,3,38,28),(49,14,48,3,17,46),(46,73,42,69,14,105),(69,26,68,3,81,28),(69,42,68,3,97,46),(28,97,56,69,12,49)]) (
  TL [(49,14,13,28,48,3),(105,52,97,28,104,49),(69,26,84,3,73,28),(46,21,22,28,44,3),(46,21,6,28,44,3),(46,89,58,28,14,105),(69,26,84,3,81,28),(46,81,42,69,14,49)])))) (TN (TN (TN (TN (
  TL [(49,14,17,46,48,3),(46,21,38,28,14,49),(46,97,42,69,38,105),(105,38,97,46,104,3),(105,22,97,28,104,3),(69,26,100,3,97,28),(105,14,73,46,104,3),(46,25,13,3,42,28)]) (
  TL [(69,26,116,3,65,28),(69,26,52,3,25,28),(105,38,56,3,97,46),(49,76,48,69,97,28),(28,97,24,69,76,49),(28,97,52,105,76,49),(69,56,116,49,65,28),(69,56,116,3,65,28)])) (
  TL [(69,26,84,3,65,28),(46,21,44,3,54,28),(69,56,84,49,97,28),(105,54,97,46,120,3),(28,97,24,69,52,105),(105,52,97,28,120,49),(105,22,120,3,97,28),(46,97,44,3,14,105)])) (TN (
  TL [(49,14,33,28,52,3),(105,22,97,28,120,3),(28,97,44,49,24,69),(49,14,17,46,41,28),(49,14,41,28,52,3),(46,21,38,28,44,3),(49,14,52,3,41,28),(49,14,17,46,52,3)]) (
  TL [(105,52,76,49,97,28),(28,97,52,105,56,69),(69,56,68,49,65,28),(28,97,56,69,52,105),(105,52,97,28,76,49),(105,38,97,46,76,3),(49,14,41,28,21,46),(49,14,21,46,48,3)]))) (TN (TN (
  TL [(46,89,42,28,14,105),(46,73,14,105,44,3),(105,21,97,28,89,49),(105,21,89,49,41,69),(105,21,41,69,97,28),(46,25,58,28,14,49),(28,97,25,69,52,105),(49,14,33,28,25,46)]) (
  TL [(46,97,44,3,42,69),(69,26,68,3,97,28),(49,14,33,28,116,3),(46,97,42,69,6,105),(46,97,6,105,44,3),(105,21,89,49,97,28),(105,21,41,69,89,49),(69,56,100,49,65,28)])) (TN (
  TL [(69,26,76,3,81,28),(69,26,76,3,65,28),(69,42,76,3,97,46),(28,97,24,69,21,105),(28,97,21,105,44,49),(49,14,17,46,56,3),(49,14,33,28,56,3),(49,14,56,3,17,46)]) (
  TL [(69,42,76,3,65,46),(69,56,84,49,65,28),(49,14,48,3,21,46),(69,26,84,3,97,28),(46,21,14,49,38,28),(105,22,106,3,97,28),(49,14,33,28,50,3),(46,25,42,28,44,3)]))))
noncomputable def s62_kwAt (i : Nat) : KwD := s62_kwT.get (0,0,0,0,0,0) i
noncomputable def s62_kcT : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0,1,2],[3,0,4,5,6,1],[4,7,8],[0,9,8],[3,10,11],[3,5,12],[13,0,4,5,6,1],[0,9,14]]) (
  TL [[17,10,83],[3,78,51,5,20,9],[84,85,86],[71,5,45],[5,1,87],[88,65,45],[89,6,90],[17,91,92]])) (TN (
  TL [[37,52,8],[53,29,8],[54,55,2],[17,52,25],[56,29,8],[57,6,2],[58,55,2],[59,60,42]]) (
  TL [[118,5,41],[37,4,51,55,119,7],[120,55,62],[121,65,41],[80,65,45],[37,119,8],[37,0,122,65,52,9],[123,5,41]]))) (TN (TN (
  TL [[4,31,32],[34,35,36],[37,0,38,34,20,9],[37,39,40],[3,5,41],[3,6,40],[5,35,42],[38,43,44]]) (
  TL [[3,0,51,5,29,102],[103,104,105],[106,107,108],[37,22,4,107,55,23],[106,107,109],[18,110,111],[37,55,112],[37,55,2]])) (TN (
  TL [[57,5,12],[66,67,28],[37,0,68,10,52,9],[53,29,14],[37,10,11],[70,10,41],[71,29,21],[72,5,12]]) (
  TL [[0,4,51,1,102,7],[46,110,135],[136,76,77],[132,29,32],[137,138,139,76,140,141],[142,5,77],[143,5,144],[127,130,145]])))) (TN (TN (TN (
  TL [[15,5,16],[18,19,8],[17,20,21],[22,23,2],[17,24,25],[26,27,28],[3,29,8],[3,6,2]]) (
  TL [[17,76,83],[93,85,94],[95,5,11],[3,0,51,5,20,9],[72,78,51,5,20,9],[96,0,4,5,6,1],[3,0,4,97,98,99],[100,101,8]])) (TN (
  TL [[56,29,61],[57,6,62],[58,55,62],[3,22,63,59,20,9],[53,29,61],[3,59,11],[3,0,64,5,6,1],[54,65,12]]) (
  TL [[1,7,124],[125,1,126],[127,128,129],[127,130,131],[89,0,4,5,6,1],[132,29,8],[133,76,83],[134,29,8]]))) (TN (TN (
  TL [[17,5,45],[46,19,47],[48,31,49],[5,45,17],[3,20,8],[50,9,21],[37,10,12],[3,4,51,6,20,7]]) (
  TL [[106,107,113],[114,20,8],[80,65,115],[80,65,116],[3,4,51,6,29,7],[53,29,32],[53,117,14],[3,76,11]])) (TN (
  TL [[72,5,41],[74,65,41],[72,10,75],[72,76,77],[3,78,4,5,6,1],[80,10,45],[3,6,62],[17,81,82]]) (
  TL [[146,5,147],[53,148,14],[149,5,150],[17,50,128,5,20,9],[151,60,36]]))))
noncomputable def s62_kcAt (i : Nat) : List Nat := s62_kcT.get [] i
def s62_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s62_t : FTabs := ⟨205, s62_cutAt, [(3,8),(28,0x10000000),(69,mk128 32 0),(49,0x2000000000000),(46,0x400000000000),(105,mk128 0x20000000000 0),(108,mk128 0x100000000000 0)], 152, s62_kwAt, 125, s62_kcAt, 1, s62_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_W : FTabsP false s62_R s62_T s62_t :=
  ⟨cutsGoodF s62_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s62_T (s62_kwAt j)) 152 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s62_kcAt j).all (fun e => Nat.blt e 152)) 125 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s62_T (s62_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s62_st5 (_ : Nat) : List Nat := []
theorem s62_I5 : LevelNF false s62_T 5 0 s62_st5 := by intro j hj; omega
noncomputable def s62_stT6 : BTree (Nat × Nat) := 
  TL [(0x33032031003001,196660)]
noncomputable def s62_st6 (i : Nat) : List Nat := getW swAt (s62_stT6.get (0,0) i)
noncomputable def s62_hT6 : BTree (List Nat) := 
  TL [[741394]]
noncomputable def s62_h6 (i : Nat) : List Nat := s62_hT6.get [] i
noncomputable def s62_chk6 (j : Nat) : Bool := stOKF false s62_T s62_t 5 0 s62_st5 (s62_st6 j) (s62_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C6 : sp s62_chk6 1 0 := span_ok (by decide +kernel)
theorem s62_I6 : LevelNF false s62_T 6 1 s62_st6 := levelStepF s62_B s62_W s62_I5 s62_C6
noncomputable def s62_stT7 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x503500f002001,196621),(0x34005036003001,196621),(0x5004037003001,196660),(0x4038037003001,196613),(0x4039003002001,0x3000d005),(0x3b00300200103a,0x30005032),(0x3903b003002001,0x3000d005),(0x3c00300200103a,0x3000503b)]) (
  TL [(0x33004032003001,0x30034005),(0x4c046003002001,196621),(0x4d005004003001,196621),(0x4e005004003001,323597),(0x50046003002001,53253),(0x51046003002001,196621)])) (
  TL [(0x3c00300f002001,0x3000503e),(0x3204100300f002,0x3000d005),(0x3200300f002001,0x30042005),(0x4300300f002001,0x3000d005),(0x4300300f002001,0x30042005),(0x3200300f002001,196676),(0x32003045002001,0x3000d005),(0x503200300f001,0x3000d034)])) (TN (
  TL [(0x3903d003002001,0x3000d004),(0x3903e003002001,0x30005004),(0x32039003002001,0x30005004),(0x32039003002001,0x3000d005),(0x32039003002001,196613),(0x500403f003001,196621),(0x4000300f002001,0x3000d032),(0x3e00300f002001,0x30005032)]) (
  TL [(0x503200300f001,196660),(0x47046003002001,53253),(0x43003045002001,0x3000d005),(0x5004049048001,196621),(0x5046049003001,196621),(0x32031003002001,0x3004a033),(0x34032031003001,48),(0x5046003002001,196683)]))
noncomputable def s62_st7 (i : Nat) : List Nat := getW swAt (s62_stT7.get (0,0) i)
noncomputable def s62_hT7 : BTree (List Nat) := TN (TN (TN (
  TL [[0xa01c00801b,0xfa663403f0084,0xfbe24803e9811],[42,0xfd423403f508b,4155795],[0x2c01100902a],[0x1102c00902a],[33628168,4260119],[84,4260355],[344149,0xfe44580410114],[84,4260356]]) (
  TL [[741394,0xea6244c040b108],[0xa6009046005],[0x10110c70300c6009,180229],[0xc704902e06a,4147331],[0x460450cd,4132997],[0xa6009046005]])) (
  TL [[569428,4260367],[585746],[0x2b09000d],[53256],[0x2b09000d],[0x4a01200d04902b,0xfa620803f5181,4102607],[282637],[172050]])) (TN (
  TL [[0,0xfd445c03f9116,4260121],[344157,0xfd445c0410113],[18],[73813],[0x1205f060,0x102c73003f1081,0x1040040041000f,4153810],[0x8108006b,4100492],[565266],[0x8b054060]]) (
  TL [[0x4a01204902b,0x102c72c03ef881],[0x46045049,4132997],[282637,4155905],[675968,0xfa263003f1084],[524358,0xfc431c03f1084,4098444],[745490,61442571],[0x4a049009012,0xfd450003ee040,0xea6251803f1142],[36869,4153483]]))
noncomputable def s62_h7 (i : Nat) : List Nat := s62_hT7.get [] i
noncomputable def s62_chk7 (j : Nat) : Bool := stOKF false s62_T s62_t 6 1 s62_st6 (s62_st7 j) (s62_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C7_0 : sp s62_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C7_1 : sp s62_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C7_2 : sp s62_chk7 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C7_3 : sp s62_chk7 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C7_4 : sp s62_chk7 6 32 := span_ok (by decide +kernel)
theorem s62_C7 : sp s62_chk7 38 0 := (range_split s62_C7_0 (range_split s62_C7_1 (range_split s62_C7_2 (range_split s62_C7_3 s62_C7_4))))
theorem s62_I7 : LevelNF false s62_T 7 38 s62_st7 := levelStepF s62_B s62_W s62_I6 s62_C7
noncomputable def s62_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x3200f00200101c,0x3000d005),(0x35004003002001,0x3000d005),(0x31036003002001,0x3000d005),(0x32036003002001,0x3000d005),(0x36052003002001,0x3000d005),(0x3603c003002001,0x3000d005),(0x4a036003002001,0x3000d005),(0x4037003002001,0x3000504a)]) (
  TL [(0x400300f002001,0x3000d044),(0x400300f002001,0x3006c00d005),(0x302200f002001,0x3000d005032),(0x400300f002001,0x3006d00d005),(0x3100300f002001,0x3000d005032),(0x500300f002001,0x3000d04b),(0x500300f002001,196683),(0x3200300f002001,0x3000d00506e)])) (TN (
  TL [(0x300f00200103a,0x30005032),(0x400300200103a,0x3000505e),(0x400300200103a,0xd005047),(0x404900300103a,0x3000d005),(0x400300200105f,0x3000d005),(0x400300200103a,0x3004b005),(0x3200300200103a,0x30005033004),(0x400300200103a,0x30060005)]) (
  TL [(0x32031003002001,0x3000d005033),(0x46032003002001,0x3000d005),(0x32031003002001,196682),(0x34004031003001,196621),(0x5046003002001,0x3000d078),(0x5004003002001,0x3006f04b),(0x400300200105f,0x3004b005),(0x5004003002001,0x3007904b)]))) (TN (TN (
  TL [(0x405800f002001,0x3000d005),(0x5900300f002001,0x3000d005),(0x3200300f002001,0x3000d00a005),(0x32003058002001,0x3000d005004),(0x32059003002001,0x3000d005),(0x405a003002001,0x3000d00505b),(0x3b00300200103a,0x3000d005004),(0x3b00300200103a,0x3000d005)]) (
  TL [(0x4600300f002001,0x3000d005),(0x5004003002001,0x3000d070),(0x47004003002001,0x6f00d005),(0x2d046003002001,0x3000d005),(0x71004003002001,0x3000d005),(0x4043003002001,0x3000d005),(0x5043003002001,196621),(0x72004003002001,0x3000d005)])) (TN (
  TL [(0x5004003002001,0x3006204b),(0x5004003002001,0x3000d065),(0x5004003002001,0x3000d066),(0x4067003002001,0x3006800d005),(0x4000300f002001,0x3000d004),(0x3e00300f002001,0x3000d005004),(0x3e00300f002001,0x30005004),(0x6700300f002001,0x3000d005032)]) (
  TL [(0x32003048002001,0x3000d005004),(0x4c004003002001,0x3006f00d),(0x5004003002001,0x3000d07c),(0x7d046003002001,0x3000d005),(0x34005004003001,0x3000d07e),(0x34005004003001,520205),(0x34005004003001,0x3000d04e),(0x34005004003001,323597)])))) (TN (TN (TN (
  TL [(0x37053003002001,0x30005004),(0x31037003002001,0x30005004),(0x5004054003001,0x3000d034),(0x5004003002001,0x3000d055),(0x46003002001010,0x3000d005),(0x5004003056001,196621),(0x300f00200102c,0x3000d005032),(0x57004003002001,0x3000d005)]) (
  TL [(0x3303200f002001,0x3000d005),(0x3200300f002001,0x3000d060005),(0x500300f002001,0x3000d060),(0x3200300f002001,0x3000d00504a),(0x3200300f002001,0x3000504a),(0x3200300f002001,0x3006f00d005),(0x500400300f001,0x3000d034),(0x4003045002001,0x3000d005)])) (TN (
  TL [(0x4600300200103a,0x30005004),(0x4600300200103a,196613),(0x406100f002001,0x3000d005),(0x3200300f002001,0x3006200d005),(0x6300300f002001,0x3000d005),(0x64004003002001,0x3000d005),(0x47004003002001,0x6200d005),(0x5004049003001,0x3006200d)]) (
  TL [(0x400307a002001,0x3004b005),(0x5004003002001,0x3006004b),(0x6e004003002001,0x3000d005033),(0x4032003002001,0x3000504a033),(0x3200307b002001,0x3000d005004),(0x5046003002001,0x3000d060),(0x5004032003001,0x3000d034),(0x5004032003001,196660)]))) (TN (TN (
  TL [(0x5a00300200103a,0x30005004032),(0x405c00200103a,0x3000d005),(0x305d00200103a,0x3000d005004),(0x3900300200103a,0x3000d005004),(0x3900300f002001,0x3000d005004),(0x4039003002001,0x3000d005),(0x300f00200103a,0x30005004032),(0x300f00200103a,0x3000d005032)]) (
  TL [(0x34004003022001,196621),(0x4032003002001,0x30073005),(0x4074003002001,0x3000d005),(0x4003075002001,0x3004b005),(0x5004049003001,0x3006f00d),(0x4076048002001,0x3000d005),(0x46003076002001,0x3000d005),(0x4003077002001,0x3000d005)])) (TN (
  TL [(0x404100300f002,0x3000d005),(0x400300f002001,0x3004200d005),(0x400300f002001,0x30042005),(0x300f069002001,0x3000d005032),(0x5004003002001,196674),(0x406a00300f002,0x3000d005),(0x300f00200106b,0x3000d005004),(0x3200300f002001,0x30068005)]) (
  TL [(0x5004003002001,0x7f00d07e),(0x46003002001080,0x3000d005),(0x46003045002001,0x3000d005),(0x81046003002001,0x3000d005),(0x46082003002001,0x3000d005)]))))
noncomputable def s62_st8 (i : Nat) : List Nat := getW swAt (s62_stT8.get (0,0) i)
noncomputable def s62_hT8 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0xa00801d00401a,0xea6280c03e9803,0xfc422c03e9889,0xfc475803e9994,4126873],[0x100400d00200801f,0xa005012001,0xfa603403f0085,0xfb834c3a9890d,0xfbe26403e9818],[0x1009002021022020,143370,0xfde75c03e90d7,0xfd436403ec818],[0x1004002025026024,0x2300a012,0xfd875803e90d6,4149401],[0x100a002021020022,35,0xfde75003e90d4,0xfe435c03ec815,4149465],[0x100a002024026025,35,0xfd874c03e90d3,0xfd426403f90d6],[0x100a002027029028,35,0xea6482403f51c9,0xfc664803e9092,0xfd425003f5093,4149272],[0x1008011029002009,0x2d02c028,61446666]]) (
  TL [[0x1202e04a04902b,0xfd460403e9881,0xfa620c03e9882,0xfa635c03e9810,61485335],[32781,0xea8847003f6113],[0x2b012008,4248086],[67747853,4153619],[0x109109c021009012,43],[0x109f00804901d09e,41003,0xffc21003f1082,0xfc663c040d005,0xfc674c03f1810,0xfd865c03f1814],[0x7002b09e04901d,0xfc850403ec841,0x4e3420803ec842,0x103401003f3143,0xfc603403ec94c,0x4ecc74003f1810,4153682],[0x1d00405401a,0xfa6458040b215]])) (TN (
  TL [[0x5601202b004063,0xea7a8080410002,0xfec74c03f1089,0xfd8764040b1d6],[0x102c004051002009,60],[0x100a004008051011,0x3c065013,0xfc466c03ec9c5],[0x106a068053056013,107,0xfa470803e88c2,0xfa432003ec9c4,0xfc466403e9094],[0x100400806e001009,0x2c03800b,4190354],[0x107006f005002009,0x2c00b004,4247698],[352370,0xfec478040b116],[0x74002073009,0xfd625003f6092]]) (
  TL [[0x1d012045,61501729],[0x100d080005079009,0x400b045014,61487246],[0x4a049012009,0xfd450403ee041,0xea9e82403f1143,61501772],[0x4802e02b011012,0xfd450003ee040,61503760],[0xb009005,0xfd823403ea084,0xeaa046403e888f],[0xb02b009005,0xfd823403ea085,0xeaa045003f6010],[0x10040700bb005009,0x2c03800b,0x103424813c1202],[0x107d0490050bc038,118802,0xfc604003f608d]]))) (TN (TN (
  TL [[0x101900800a00203e,36868,0xfb275803ec992,4239575],[0x100401900800203e,0xa04d036009,4102359],[10,0x102c45c03ed912,0xfa648403e991b],[9,0xfb6444040d210,4239638],[0x4026002009,4118669],[0x5201d02b004011,0xea6a45803f8115,0xfe4478041011c],[9,0xfa64103a9aa03,0xea6c47c03f8204],[0x100a01605305103c,84,0xea6e70c03e98c3,0xfa422003f6804,0xfda6643a9c097]]) (
  TL [[0x107904600800509c,0x109f00b00d009012,40964,0xfc420803e8881,0xfd821403e9883,0xfd864003f600e],[0x100100900200d005,0xa004042,4104324],[0x1016065043042049,41003,0xfb021803f1085,0xea9445403f10d5],[0x101204502b005049,0x4600d009,0xfc421403f1003,61493528],[0x100100200400d049,0xb00a005008042,0xfa821403e9883,4104210],[0x101402b01200d049,0x10040080a4001002,45066,0xfec20c03e9882,0xea8823803fb085],[0x108004901400d012,69,0xfec10803e8841,0x4ed821003f6942,61495371],[0x100200d008012049,0xb00a004005001,0xfec21403e9883,0xfa2238040d08d]])) (TN (
  TL [[0x1049005082038012,0x1d07d04c,0xfc604003f608d],[0x1082001034004002,0x107d00500804c012,45066,0xfa223c03f188d],[0x1001009002004005,10,0xfa223c03f608d],[0x101208507208005d,0x1c08600205e,0x104046c03f4117,4149535],[0x101204a03e02b019,2,0xea7e36403f58d0],[0x2505e019009,0xea8047c03f4213],[0x100900208c03e019,0x8d08b02c,0xfcc0403a9d1ce,0xfc87643aa0896],[0x1d02500401a01c,0xea7e46c0410213,61473052]]) (
  TL [[0x4202b009,61487377],[0x10460090a7043005,10,61509908],[0x104c002005031009,0x104a0c802c0c5001,0xb00a004011008,0x188683aa9a0a],[0x108000504a014046,0xd0090120450a6,0xeaa485803ea085],[0x102902e02a02b012,196617,4098180],[0x4802e02b009012,0xfd450003e8840],[0x106a01202e04902a,196617,0xeaa886003f4804],[0x4c04904802c02e,0xfda50003e8840,61514120]])))) (TN (TN (TN (
  TL [[0x1008011029002009,0x2d02c028,61448712],[0x1021002009020022,0x2d00a011,0xfa806003ea192],[0x100902e01202a029,48,0xea6443403f50cd,0x4e584443a99910,0xfd425003f5092,4155802],[0x1039001038002009,0xb00500400802c,4135053],[0x1012002045005044,0xb04600d009,0xfa800c03e88c2,0xfd824803ea08b],[0x104802e02b009012,41,4098113],[0x4b02b012,4153860],[0x1008001012049002,0x100a02b00500400d,11,0xfa821403ea083,0xfa223803f608d]]) (
  TL [[0x109500a0160250a1,29,0x102c60803e9882,0x102c21403e9883,0xfa634c03e9990,0x102c264040b1d3],[16402,0x102c8543aa3912],[0x10040a204600809f,10,0xfb421003f1082,0xfd803c03f6085,0xfd826403f6190],[0x100402502801200d,145,61489675],[0x404a01204902b,0xea9282803ef882,0x102c74803ef98f],[270349,61487379],[0x102e02904a04902b,0x2a02c030012009,0xfbe20403e8880,0xea9035003f5082,61491476],[0x10050120010020a4,0x104500b00a00d009,680101,0xfd870403e8881,0xfd820c03f1082,0xfd864003f6085,0xea8e35c03f61d6]])) (TN (
  TL [[0x12079002009074,0xfa861003ea183,0xfd824803ea08a,0xfa806803f6013],[0x79014012074009,0xfa850c03f6942,0xfa812003f1047,0xfd803c03eb00a,0xfa804c03f1051],[0x100200400801903e,0x7c00a012,0xfa664803e9990,0xfa635c03f19d6],[0x1d07b00d01a,4102424],[0x100200800401903e,0xa07d012,0xfd875803e9990],[0x100106407e002004,0x100d00501200807b,124],[0x107d01607b07f065,176138],[0x107c07a08007d06b,41066,0xea7c44003e9010]]) (
  TL [[0x102c0050380bd009,45060,4135058],[0xb02b009005,0xfd823403ea085,0xeaa045003f6010],[0x100201f054016058,0x7d00a072,4239631],[0xb6070012,0x102c4403aa8a0c,61501724],[73737,0x10348543aa3911],[0xb009005,0xfd823403ea084,0xeaa046403e888f],[0x102901102c012009,299050,61489288],[0x104a04901202b009,44,0xfd450003ef840,0xeaa251803f1141,0xea9e43c3aa4887]]))) (TN (TN (
  TL [[0x56009052,0xea6c46c0410205,4174108],[0x100805103c02c009,360465,20609539],[9,0xfa64103a9aa02,4260127],[33628220,0x104047c03ff104],[0x1902b008,0x104047c03f6113],[0x100800400200d05e,0x101205f05500105d,0x6100b00a005,0xffc20c03f1081,0xea6e24803f6090,0xea742503a9c893,0xea7625c040d1d6,0xea7a45c3a9e0d7,4153753],[36868,61463042],[0x3c00d062,61465090]]) (
  TL [[0x2a04802e02b012,4098113],[0x102502c0080a1009,4],[0x10010020090050ad,0x100d0040450080a4,0xa600b00a,0xfa820c03e8882,4104325],[0x10050380040b0009,45100,4135058],[0xa706b046043080,0xfa421403f1084,0xfa26383aa610b,0xea9a45003e8810],[0xc00d0800140a5,0xea9882003f1085],[0x1079080005014046,36882,0xea9a81c03f1085,0x4e3c83c03f11ce,4133074],[0x100100201400d080,0x100a0080120040a4,11,0xfb820803e8881,4153477]])) (TN (
  TL [[0x101204a01902b03e,2,0xea8435c03f58cb],[176141,0xfd844c03f6112,0xea884703aa191b],[0x101202e04a04902b,13,0xfcc60403ec881,0xfb220c03ec882,0xea8a35c03f60d0],[0x2b021091012,0xfa68203aa1201,0xea8684c3aa2211],[0x102b02e01401200d,144,4114497],[0x100900209203e019,602156,0xfa602c03f600a,0xfc675813b120b,4102359],[0x9703d05e015,0x104047c03e9118],[0x2b09901200d09a,0xfa62080410181,0xfa67480410085,0xfa636403f61d6,61485337]]) (
  TL [[0x100902e0c802b012,72,4098180],[0x10090120450050cb,0xb04600d,0xfa822c03e88c2,4153490],[0x10090120790050cc,0xa604500b04600d,0xfd870403e8881,0xfc420813c6a01,0xfd821403f6083,0xfc435403f6190,0xea8e35c03f61d6],[0x10090120050cd045,286733,0xfc421403f1003,61516056],[0x1079014080005046,0xd0090120a6045,0xeaac84c03ea085]]))))
noncomputable def s62_h8 (i : Nat) : List Nat := s62_hT8.get [] i
noncomputable def s62_chk8 (j : Nat) : Bool := stOKF false s62_T s62_t 7 38 s62_st7 (s62_st8 j) (s62_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_0 : sp s62_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_1 : sp s62_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_2 : sp s62_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_3 : sp s62_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_4 : sp s62_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_5 : sp s62_chk8 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_6 : sp s62_chk8 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_7 : sp s62_chk8 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_8 : sp s62_chk8 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_9 : sp s62_chk8 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_10 : sp s62_chk8 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_11 : sp s62_chk8 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_12 : sp s62_chk8 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_13 : sp s62_chk8 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_14 : sp s62_chk8 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C8_15 : sp s62_chk8 5 120 := span_ok (by decide +kernel)
theorem s62_C8 : sp s62_chk8 125 0 := (range_split s62_C8_0 (range_split s62_C8_1 (range_split s62_C8_2 (range_split s62_C8_3 (range_split s62_C8_4 (range_split s62_C8_5 (range_split s62_C8_6 (range_split s62_C8_7 (range_split s62_C8_8 (range_split s62_C8_9 (range_split s62_C8_10 (range_split s62_C8_11 (range_split s62_C8_12 (range_split s62_C8_13 (range_split s62_C8_14 s62_C8_15)))))))))))))))
theorem s62_I8 : LevelNF false s62_T 8 125 s62_st8 := levelStepF s62_B s62_W s62_I7 s62_C8
noncomputable def s62_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5004003002001,0x3000d083),(0x300200103a01c,0x3000d005004),(0x400f00200101c,0x3000d005),(0x3200300200101c,0x3000d005004),(0x4036003002001,0x3000d005),(0x5036003002001,196621),(0x4084003002001,196621),(0x4037003002001,0x3000d005)]) (
  TL [(0x400300f002001,0x3006f00d005),(0x400300200108f,0x3000d005),(0x5e004003002001,0x3000d005),(0x47004003002001,53253),(0x2d004003002001,0x3006f00d005),(0x5004003002001,0x3006c00d),(0x32003022002001,0x3000d005004),(0x4003022002001,0x3000d04a)])) (TN (
  TL [(0x400300200103a,0x3000d00505b),(0x300f00200103a,0x3000d005004),(0x400300200103a,0x3000d00502d),(0x400300200103a,0x3000d01f005),(0x307500200103a,0x30005004),(0x307600200103a,0x3000d005004),(0x400300200103a,0x3000d078005),(0x3200300200103a,0x3000d005004)]) (
  TL [(0x4032003002001,0x3000d060005),(0x5004003002001,0x3000d060),(0x4032003002001,0x3000d00504a),(0x4032003002001,0x3000504a),(0x4032003002001,0x3006f00d005),(0x4003002001099,0x3000d005),(0x400309a002001,0x3000d005),(0x9b004003002001,0x3000d005)]))) (TN (TN (
  TL [(0x4003002001010,0x3006f00d005),(0x4003087002001,0x3000d005),(0x5004087002001,196621),(0x88004003002001,196621),(0x89004003002001,196613),(0x8a004003002001,53253),(0x400300200108b,0x3000d005),(0x300f00200102c,0x3000d005004)]) (
  TL [(0x94004003002001,196621),(0x5004003002001,610317),(0x5004049003001,196621),(0x5004003002001,0x3000d096),(0x4003076002001,0x3006f00d005),(0x5004003002001,0x3006d00d),(0x4031003002001,0x9700d005),(0x32031003002001,0x3000d005004)])) (TN (
  TL [(0x4032003002001,0x3006200d005),(0x4063003002001,0x3000d005),(0x407d003002001,0x3006200d005),(0x5004003002001,577549),(0x6700300f002001,0x3000d005004),(0x300f069002001,0x3000d005004),(0x4003069002001,0x3000d005),(0x300f08e002001,0x3000d005004)]) (
  TL [(0x4046003002001,0x3006f00d005),(0x4046003002001,0x3000d005),(0x5046003002001,0x3006f00d),(0x5046003002001,196621)])))) (TN (TN (TN (
  TL [(0x4037003002001,196613),(0x4085003002001,53253),(0x31054003002001,0x3000d005004),(0x32054003002001,0x3000d005004),(0x4054003002001,0x3000d00504a),(0x5004003002001,0x3000d086),(0x300200103a010,0x3000d005004),(0x300f002001010,0x3000d005)]) (
  TL [(0x4003002001090,0x3000d005),(0x4032003002001,0x3000d01f005),(0x5004003002001,0x3000d073),(0x5004003002001,0x3000d091),(0x31003075002001,0x3000d005004),(0x4003075002001,0x3000d078005),(0x4003002001092,0x3000d005),(0x5093003002001,196621)])) (TN (
  TL [(0x3200300200103a,0x30005004),(0x7d00300200103a,0x3000d005004),(0x400300200103a,0x3006f005),(0x400300f002001,0x3006200d005),(0x2d004003002001,0x3006200d005),(0x4003061002001,0x3000d005),(0x4003076002001,0x3006200d005),(0x5004003002001,0x3006200d078)]) (
  TL [(0x9b004003002001,196621),(0x5004003002001,0x3000d04c),(0x407d003002001,0x3006f00d005),(0x504a004003001,0x3000d034),(0x34005004003001,196621),(0x4a004003002001,0x3000d07e005),(0x4a004003002001,0x7f00d005),(0x4003048002001,0x3000d005)]))) (TN (TN (
  TL [(0x3100300200102c,0x3000d004),(0x3200300200102c,0x3000d005004),(0x400300f002001,0x3000d00a005),(0x4003058002001,0x3000d005),(0x4059003002001,0x3000d005),(0x4032003002001,0x3000d00a005),(0x5a00300200103a,0x3000d005004),(0x300200103a08c,0x3000d005004)]) (
  TL [(0x32031003002001,0x3000d005),(0x4031003002001,0x3000d04a),(0x4003002001098,0x3000d005),(0x5004003002001,0x3006f00d078),(0x5004003002001,0x3000d04b),(0x5004003002001,196683),(0x4032003002001,0x3000d00506e),(0x4032003002001,0x3000d005033)])) (
  TL [(0x400300f002001,0x3006800d005),(0x302200f002001,0x3000d005004),(0x307500f002001,0x3000d005004),(0x3100300f002001,0x3000d005004),(0x500300f002001,0x3000d078),(0x3200300f002001,0x3000d005004),(0x3200300f002001,0x3000d005),(0x400300f002001,0x3000d00504a)])))
noncomputable def s62_st9 (i : Nat) : List Nat := getW swAt (s62_stT9.get (0,0) i)
noncomputable def s62_hT9 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x100600a009007005,0x100100c00b002008,53252,0xfa210c03ec842,0xfb203403e8844,0xfa203c03e880e,0xfb204c03ec812,0xfb8550138a893,20492505],[0x1011008010009002,0x100a015014013012,12,0xfa431003e91c0,0x4e3281803e9006,0xfa632c03e900a,0xfb273003e88cc,0xfa427003f10da,0xfc468403f109f],[0x101501801600e017,67117081,0xfa600c03e9802,0xfa61101389983,0xfa601403ec944,0xfa612403e9848,0xfbe1281389889,0xfb204c03f100b,0xfb205803e9814,0xfa605c138d1d6,0xfbe1643a988d7,4133209],[0x101201a00200901e,0x100a00801401d00d,12,0x4e2c40c03e8883,0xea6480c03e9803,0xfa622803e9804,0xfa225403f108d,0xea6245803e9816,0xfc476c03e88db,0xfbe28403ee0de],[0x101200e00a008002,13,0x4e3e74c03ec813,0x4e4035003e9814,0xea6635803ec816,0xfa605c138d1d6,0x4e4275c3a9a0d7,0xfd856403f5059],[0xe00a008002,0x4e3453c3a9a84f,0x4e425403a9b050,0x4e445483a9b852],[0x100e00a012008002,43,20521042],[0x100e00a008009002,0x12004011,0x4e4a74c13900d2,0x4e4c05c03ea016,0x4e4e6643a9c099]]) (
  TL [[0x101907800d0050a3,0x100b043009012016,0x1800a0a7046042,0xfc420803e8881,0xfd821403f6083,0xfd864803ec086,0xeb0044c03f6013,0xfd876803f6018,0xfd80703abf0db,61606172],[0x100e00a016004008,0x6400d02b,0x4ed471003ec944,0x4e4031403e9805,0xfc456403f100b],[0x100a016004008009,0x1200100202b00e,0xfae50c1390083,0xfae5143aa9085,61608406],[0x100e00a016004008,43,0xeaa6114138d944,0xeb065503aaf945],[0x106404200504902b,0x104300d009012016,286730,0xfc421403f1003,0xfc436003ec086,0xfa83703ac2118,0xeb064743ac291c],[0x102b02e01401200d,0x10080a9001042080,10,0xfec10803e8841,0x4e5221413b5884,0xeb0c2503ab904d,61618452],[0x101609b024049012,0x100801400d009004,0x2b04800a,0xfec21803ec883,0xeb1084003fb1d0,0xeae625803e8895],[0x104802e02a02b012,32808,0xeb1282803e8842]])) (TN (
  TL [[0x104a009059002011,0x1301205605a,0x4e9e40c3aa31c2,0xfa822803ea1c5,0xea9625803e908b,0x4ea247813a811c,4104609],[0x100801600200905c,0x101901800a02b004,0x3c01401300d012,0x4e2c40803e98c2,0xea9a7083aa6182,0xfa630c3aa7202,0xfa631003ff084,0xfb27141389904,0xfc422803e9089,0xfd826003ff08b,0xfd827013a9918,0x1034778002b0dd,0xeaa037c3aa789f,0xa63803aa891f,4153761],[0x1008009004051011,0x103c00206404a00a,77842,0xfb27141390104,0xeaa447c03f100b,0xfc46843aa9920],[0x1005002008051009,0x1300600b02b,0xfc4230138b105,0x4ea848403ea09b],[0x102c066051011009,0x6703c008002053,0xfa812803e9009,0x4ea634c03ea04b,0xfd805813a99d4,0xfa806403f5817],[0x1053068056009013,0x104800a01605b002,0xd012011069,0x4eae80803e9002,0xeaa883c03ec9c5,4133281],[0x100500200406c009,0x1303400b06d,0xfa82303aaa905,0xfa425c040d095,61518113],[0x102c014002071009,0x103c02400403b025,17,0x100e6603aa8096]]) (
  TL [[0x100b01a0050b9009,118788,0xfa821403f1182,0xeaf4240040d18f,0xfa806c3ace892,61640987],[0x100b0090b9012005,0x100100200402b046,0xa00d0c00b3008,0xfd850403f1041,0xfa811003ea042,0xeab0214138d884,0xeaf623403f600d,0x4e8423c03f600f,0xeb3c34c03ea013,0x187683acd099],[0x1014004049012009,0x102802c024027011,737317,0xeaf82403acfa0b],[0x104a01204902b009,0x1102c004,0xfd450403ef841,0xeb4082803f1142,0xeafa2383ace14d,61643031],[0x1080005078014009,0xb04201a00d,0xeafc24003ea086,0xfa80703ad0893,61640988],[0x10c201d049012004,0x200801405a00d,0x4e2c30803e9002,0x4e4a71003ea144,0xfa402003e9005,0xfd454c03e900b,4100116],[0x101d0c3049012004,0x800201400d085,0x4e2c20403e9841,0xfa610803ec141,0xfcc510138e082,0xfb253c03f4005,0xfa6040138b1cf,4102164],[0x100201d02e004012,0x1400f00c008,0xfd450403ee041,0x4edc63c13a6184]]))) (TN (TN (
  TL [[0x104200200d005041,0x101d00b043009012,55,0xfa621803e88c2,0x4e4041803ea006,0xfa823403ea08c,0xfd806003f6095,0xea7a47003ea01c],[0x100d02b01d004002,28,0x4e6a73c03ec94f,0x4e2c34003e9810,0xfa6050139a9d3,0x4e6e750139b0d4,4151641],[0x2b01d004002,0x4e6c134139a94c,0x4e70548139b94d],[0x1d012004002,0x4e7c134139e94c],[0x2b01d004002,0x4e80530138b04c,0x4e2c548139e94d],[0x2b00a00e004002,20580692],[0x102e02b029009012,0x100a004008001048,0x2c01102700f00c,0xfa21203a9f201],[0x100201204a04902b,0x1800a004008016,0x4e8480803ef9c2,0xfa222403e99c6,0xfb422c03ef88a,0xea7e37c03e88d8]]) (
  TL [[0x100e01200a016008,176141,0x4ee850c13b4042,0x4ed014013ba844],[0x100e01200a016008,53277,0x4e5211013bc143],[0x8301d00a00e,0x4ef450413bc841,0x4ef650c138c043,0xeac05103aaa044,0x4e28530138884c,0x4ef8148138880d,61630802],[0x101d00e00900a005,0x100204804c00b0b1,0xc00d001,0xfa2110138d983,0x4e3c75c138c084,20492505],[0x100a080005043014,0x101202b016078046,684041,0xfa421803f1085,0x4e3c8443ac6a08,0xeb1e4703ac7118],[0x108002e01401200d,0xa0040b300102b,0xfde50403ee041,0x4efe21003ea042,0xeae81341394885,61636752],[0x4802b02e012,0xfcc50403ec841,0x4f0063413a8982],[0x102401d004049012,0x10b3021025022020,0x2b0b401400d009,0xfa821003ea083,0xfa824003ea086,0xfa87543aba891]])) (TN (
  TL [[0x100202401400d012,0x1d07b01e01a026,0xeab824003e908f,0xfa607003e9813],[0x100801407d012002,53252,0x4e2c23403e980d,0xeaba23803e980e,0xfa604003f614f,0xeac674c03ea153,0xfa605c03e9814],[0x100a07c07a076014,0x107b068049080002,0x2b07d04c012],[0x101d01200a00e002,13],[0x101600208703e019,0x100808901c004088,0xe00a02b,0xfd634c03f3012,0xeaca46c3ab21d3,0xeace4703ab30dc,0xead037c03f21de],[0x101601904a04902b,0x101208e01800a02e,33,0xfb22083ab4a01,0xfb220c03f3182,0x4e2682003ec884,0xead684c3ab51d3,0xead837c03f60d8],[0x100204802b02e012,0xf00c021,0x4ebe81c03ec842,61565456],[0x102b016019095094,0x9602502c01800a,0xeadc80403e9801,0xfd660803e8882,0xfa621003e9883,0xfd874803f6086,0xfa606003f6017,0xfc677813b1a18,4102367]]) (
  TL [[0x101200508001400d,0x44078009,0xfa820c03ea082,0xfa821403f1183,0xfd803c03ea086,0xfd804c03f6010],[0x100d0440140120b3,0x100804900202b046,16569,0xfd850403f1041,0x4e4020803ea042,0xfa810c03f1142,0x4e7060c3a9e883,0xfa811403f1144,0xfd80343aac885,0xfd80383ac008d,0xeb086383ac088e,0xfa814003f614f,0xfa805003ea153,0xfa805c3aca9d6,0xeb483603ac90d7],[0x108001400900d005,0x4401200b,0xfd650403e8841,0xfc450803ea042,0x4e5221413ad084,0x4e3c24003f600d],[0x100d0440140120b3,130,0x4e44504138f041,0x4e705083ad5042,0x4e5211013a4943,0x4e521143aad084,0xeb5852c3ad584b,0x4e2c134138f14c,0xeb3c53c3ac784e,0xeb5a1443ac9050]])))) (TN (TN (TN (
  TL [[0xe00a008002,0xea72140139300f,0xea741481393950,20529490],[0x1d00e00a008002,20531220],[0x102e012021022020,0x2f00a01d002,0xea6645803ec8d6,0xea7446003ea0d8,0xfde77003e90dc,0xfe437c03f301d,4149473],[0x101a009026025024,0x100a01d01200201e,35,0xfa63581390115,0x4e4845c3a9a116,0xfa436c1393118,0xfe437803f61db,4149409],[0x1012009029028027,0x100a03203100202e,47,0xea7682c03f51cb,0xea6e45403f50d5,0x4e524643a9c118,0xfd426c03e909a,0xfd408003f509c],[0x100b00902b035005,0x1001002004036034,0xc00a00d037008,0xfa811003ec841,0x4e5c23403ec80d,0x4e5e23c03ec80f,0xfa804c03ed150,61464793],[0x103c00403b009002,0x102b03d014013012,225309,0xfa430c03e91c0,0x4e3281803ea006,0xfa802c03e98ca,0xffc26803ea1cc,0xfa827c03ea09c,4104609],[0x101904003f03e01d,33804296,0xfa600c03e9802,0xfb251003e9844,0xfa601413971c4,0xfa612013898c5,0x4e2622403e9849,0xffc02c03ed00a,0xfa605003ec813,0xfa605c03ec816,0xfd856403f5059]]) (
  TL [[0x100600e00a016008,0xd007002004,0x4e2c30c03e8843,0xfa201003ef943,0x4e2c31403e8805,0xfa212803ed049,0xfb815803f100b,0xfc405c03ef956,4098073],[0x10050060080a1009,0x1d00b02501a,0x4e2c45c03f1085,0x4e4046c03e989b,61624609],[0x101600a012008009,0x100400100201100e,170,0x4e2c21003ea042,0x4ea821403eb144,0xeb14250138b093],[0x100b0090aa012005,0x10010020080420a7,0xa00d0ae0040a9,0xfa810803e8841,0xfa211003f5942,0x4ea6214138b084,0xfa203c03f600d,0xeb1624c03ea013,25050],[0x1067020009082012,0x100804801d04c022,0x110ac01400a00d,0xfa821803ea081,0x4ee084003ea190,4104209],[0x10050340040af009,0xa00800b075016,0x4e2c44803ea085,0xfa225c03f1895,61628705],[0x100e01200a016008,0x5200200400d,0x4e4030c03eb803,0x4ee271003eb144,0xfae02403e9005,0xfc455803e900b,4110359],[0x100e01200a016008,13,0x4ee650813b4042,0x4eea11013ba143,0x4ed014013bb14f]])) (TN (
  TL [[0x102c011071026009,0x2b004002024056,0x4ea06103aa4942,0xfa812803f1048,0x4ea624803ea04b,0xea9e14c3aab952,0xfec1503aa8893,0xfa80643aac1d7,20627673],[0x100a068009053013,0x104a075049002056,0x3c05b07600c02b,0x2436c03ea1c5,0xfa868400069dc],[0x1014012074077009,8312,0xfa850c03f6942,0xfa812403f1048,0xfac03003ea04b,0xfd605003f6012,0xfc415413a9894,0xeab225c03ea017,0xeab445c13ad0d7,4104216],[0x101201600203e019,0x107d07b01407a00d,0xe00a02b07c,0xfa434803eb1d1,0xfa604c03f6192,0xfa6060138b113,0xfd87683aad918,0xfa60703aae0db,61532444],[0x101600207e07b064,0xa02b07a01207d,0xeabc47003eb81b,61536541],[0x100407c014012002,0x7b00d008,0x4e2c33803e884e,0xfa253c03e994e,0xfa204013a11cf,0xeab634803e9812,0xfc655803e8814,4102167],[0x100a07d07a069014,0x104c01201606b002,295036,61538824],[0x100204c03407d012,0x1d07b049005,0xfa424403f608f,0xeac247803f1813,61542687]]) (
  TL [[0x100d0c402e012004,81949,0x4e56504138e041,0x4eb211013c1943,0x4ee013413c214c,20720019],[0x101d00900e00a005,0x102b0c504c00b04a,0xc00d001,0x4e36210138d983,0xeb463643ad11d7],[0x10a700504a043014,0x101204204908000a,0xc04600d009,0xfa821803ea085,0xeb484703ad1216],[0x4802e02b009012,0xfd450003e8840,0xeb4a62013c3982,61682197],[0x104a04802b02e012,76,0xea7650013be040,0x4e9250813c4041,0x4e5811013c4943,0xeafe1181396045,0x4f1451c3ac4887,0x4e2c1243ad3948,0xeb2822c13be04a,0xeb402343acf84d,61686163],[0x102702a02802b012,0x100d00904800a029,81969,0xfa221403ed183,0xeb528743ad2a0a],[0x4802e02b009012,0xfd450403e8841,0xeb4c82413c5983,61688206],[0x10a70140800120a9,0x100408200200d042,32938,0x4e2c20403e8841,0xfa210803f5941,0xfd800c13a1082,0xfda01403f5944,0xfd803813a9885,0xfa253c3ac00ce,0xfd804803e8810,0xeb1c35403e8814,0xeb4215c03f6156]]))) (TN (TN (
  TL [[0x104802e02b022012,131074,4120648],[0x1004025002049012,0x4a04b01402b,0xea8080c03ea1c3,0xfa823403ea08a,0xea7e25803e8895],[0x100201200a03e019,0x103600b009005016,24,0x4e8a44803ec812,0xea8245c03ec817,0xfb206c03f31da,0xea863703aa111b,4102369],[0x100800404e00a002,53255,0x4e8a33803ec80e,0xfa204003e880f,0xfb2048138b0d0,0xfa204c3aa08d2,0x4e9035003e8814,0xea8815c03ec816,0xfa206403ee157],[0x100804a03602b002,53301,0x4e8a23403ec80d,0xea8423803ec80e,0xfa814003ec94f,0xfa854c0403950,0x4e4035003ea014,0xea8a35c03ea017,4104537],[0x100a01a026002009,118795,0xea882483aa1890,0xfa826c1390117,0x4e404843aa291b],[0x101600205305103c,0x101200901105200a,19,0xea8c71003ed0c4,0xfa422403f6805,0xea8e36803e900a,0x4e9c46c3aa411a,0xea9227c139491d,4155809],[0x103c00202c057009,0x24011014,0xfb47283aa5203,0xffc26813a7a0b]]) (
  TL [[0x101d04a082009012,0xb304c049,0xfe450403ee041,0x4eb021403f1143,0xeb247483ac894e,61643033],[0x104802e02b011012,4,0xfd450403ee041,0xeb2645c3aca20a],[0x10b802b04901d004,0xd035008034,0x4e2c30803ea042,0xfa851003ed142,0xeaaa31403ea005,0xfa812c03ed008,0xfb454c1397092,0xfb455003ea054,4104537],[0x10b902b00b009005,4,0xfa821803ea084,0xfa224403f608f,0xeb2a46003f6013,61649182],[0x101d0ba004012009,0x10b9008001002049,41003,0xffa50403f1041,0xfc45103aaa884,0xeac26143aab085,0x4e2c23c3abb08d,0xeb1824003f194f,0xeb2c65c13b3190],[0x2b0ba04901d004,0x4e54504138d041,0xeb2e110138d943,0xeaee22c3acc144,0xeb32134139914c,0xeb3454813b314d],[0x101a002004026024,0x10090120bf07d01e,29,0xeb3663c03e908f,0xfa62443abc090,0xfc475c03e90d7,0xfc436c03e989a,4133025],[0x101a0160240a1025,0x100400901209500a,118797,0xeb3660803e9882,0xeaae21803e9884,0xeaf244003e98d0,0x103475c03e98d7,0x4ed046803e981a,0xeb382843ac88db]])) (
  TL [[0x1080019008086098,0x1004085014012016,0x1800a02b099,0xeac860403e9881,0xfa620c03e9882,0xeade21803f6185,0xfa6048040b9d1,0xfa625c13b1912,0xfa606c03f19da,0xfa60703ab811b,0xfa607c03f619e,61573407],[0x100800e00a01602b,0x1909b012004,0xfb220c03e8881,0xfa234c03ec884,0xeae637c3ab91d8],[0x100800e00a009016,0x1012019067004094,43,0xfa620803e8881,0xfa621003e9883,0xfa673c03f6086,0x4eca84c03e9813,0xfd875c03e9816,0xfa637c03f19de],[0x100801d00404902b,0x1016022019020012,0x8e01800a,0xfb220803ea081,0xfa834c03ec884,0xeaea37c3aba1dc],[0x100402b09d04901d,41069,0xfc850403ec841,0x4e3420803ec842,0x4e5c21003f3143,0xfb2538040d005,0xfc605003f1810,0xeaec36403f6157,61585689],[0x101a01d0090a0004,0x101902402b008094,0x1800a012016,0xfa620803e9881,0xfa621003e9883,0xfa67403aa7886,0x4ece84c03e9813,0xfd876c03e99d5,61581534],[0x102509101d0a001a,73736,0xead050403e9841,0xea6220803e9842,0x4e2620c03e9843,0xea7e1103abc143,0xeaa01143aa1944,0xeab85143aa8885,0x4ed073803e980e,0x106a53c3ab604f,0xeae064003e9810,0xeaf274803e9812,0xfa60503ab9853,0xeaf455803e9856,0xeaf81643abd9d6,0xeafc5643abe899],[0x101902704a04902b,0x103100d009016029,0xa004008028014,0xfbe20803e8881,0xeafe82c03f5083,0x4ed284403ef991,0xeafa4703abe0dc,0x11c880000c1e0]])))
noncomputable def s62_h9 (i : Nat) : List Nat := s62_hT9.get [] i
noncomputable def s62_chk9 (j : Nat) : Bool := stOKF false s62_T s62_t 8 125 s62_st8 (s62_st9 j) (s62_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_0 : sp s62_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_1 : sp s62_chk9 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_2 : sp s62_chk9 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_3 : sp s62_chk9 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_4 : sp s62_chk9 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_5 : sp s62_chk9 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_6 : sp s62_chk9 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_7 : sp s62_chk9 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_8 : sp s62_chk9 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_9 : sp s62_chk9 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_10 : sp s62_chk9 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_11 : sp s62_chk9 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_12 : sp s62_chk9 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_13 : sp s62_chk9 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C9_14 : sp s62_chk9 4 112 := span_ok (by decide +kernel)
theorem s62_C9 : sp s62_chk9 116 0 := (range_split s62_C9_0 (range_split s62_C9_1 (range_split s62_C9_2 (range_split s62_C9_3 (range_split s62_C9_4 (range_split s62_C9_5 (range_split s62_C9_6 (range_split s62_C9_7 (range_split s62_C9_8 (range_split s62_C9_9 (range_split s62_C9_10 (range_split s62_C9_11 (range_split s62_C9_12 (range_split s62_C9_13 s62_C9_14))))))))))))))
theorem s62_I9 : LevelNF false s62_T 9 116 s62_st9 := levelStepF s62_B s62_W s62_I8 s62_C9
noncomputable def s62_stT10 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400300200101c,0x3000d005),(0x4054003002001,0x3000d005),(0x4003002001010,0x3000d005),(0x9c004003002001,0x3000d005),(0x400300200102c,0x3000d005),(0x5004003002001,0x3000d00a),(0x400300200103a,0x3000d005),(0x5004003002001,0x3006200d)]) (
  TL [(0x4031003002001,0x3000d005),(0x5004003002001,0x3000d078),(0x4032003002001,0x3000d005),(0x5004003002001,0x3009f00d),(0x407d003002001,0x3000d005),(0x4a004003002001,0x3000d005),(0x5004003002001,0x3006f00d),(0xa0004003002001,0x3000d005)])) (TN (
  TL [(0x400300200109d,0x3000d005),(0x400300f002001,0x3000d005),(0x2d004003002001,0x3000d005),(0x4003022002001,0x3000d005),(0x5004003002001,0x3000d01f),(0x4003075002001,0x3000d005),(0x5004003002001,0x3009e00d),(0x4003076002001,0x3000d005)]) (
  TL [(0x5004003002001,0x3000d0a1)]))
noncomputable def s62_st10 (i : Nat) : List Nat := getW swAt (s62_stT10.get (0,0) i)
noncomputable def s62_hT10 : BTree (List Nat) := TN (TN (
  TL [[0x100800f00e003002,4,0x4e2430c1388843,0x4e221101389943,0x4e2851013890c4,0x4e220143a989c4,0x4e2e71413890c5,0x4e301281389849,0x4e261483a9904b,0x4e2814c3a998d2,0x4e361581388854,0xea6815c138d156,0x4e3a164138e157,20509017],[0x100a00e008002,0xea6c4483a9a8d2,0xea6e44c13918d3,0xea724503a9c0d4,0xea761583a9d115,0xea7815c1395156,0xea7a1641395957,20517209],[0x100403a03301d002,8,0x4e243081390042,0x4e401101389942,0x4e5a51013890c4,0x4e400143a9f1c4,0x4e2471413980c5,0x4e361281389848,0x4e261483a9f84b,0x4e6214c3aa0092,0x4e401501399153,0x4e5a1581399954,0x4e681641390057,61475161],[0x100102b01d004002,14,0xea864383aa108e,0x4e74140139c94f,0x4e78358139d950,0x4e7e35c3aa2116,0xea8c4603aa2917,20562265],[0x104804702b012002,0x100f00e00400802e,311370,0x4e3050813890c2,0xea8e31413890c3,0x4e3012013891c5,0x4e5212c138d849,0xea90148139484c,0x4e8854c13a1893,0x4e30154138b054,0xea9415c3aa4896],[0xe04f002,0x4e365343aa584d,0x4e8e53813a304e,0x4e921403aa608f,0x4e3614413a5150,0x4e3654813a5852,0xea9c1503aa6893,0x4e3615413a6154,0x4e9216013a4817,0x4e9216c13a68d9],[0x100400805b050002,14,0x4e243081394842,0xeaa010c3aa7942,0xeaa250c13980c3,0xea8e3101394804,0x4e5211813a91c4,0xea7e1243a99048,0x4e52130139484a,0xeaa65483aa9052,0xeaa854c13a7053,0xeaaa25013aa854,0xeaac15413ab154,0xeaae55813a8856,0xeab225c3aac057,0xeab416013ac957,0xeab66641394819,0x4e5216c139485a],[0x100100d014012002,14,0xeaba5343aae04d,0x4eb613c13a114e,0xeabe1443aaf090,0xeac214c3ab0152,0xeac61543ab1094,0xeac846c13ae097]]) (
  TL [[0x101d0040b202e012,0x100e008001002048,536591,0xea76504138d841,0x4ea25081389082,0xea922101396843,0x4ea211413a5944,0x4efc5343ab388d,0x4e6453c3ab604e,0x4e243503abe850,0xeb0e6543ac31d4,0xeb1235c3ac4057,61624537],[0x102b0b704901d004,57345,0x4e54504138d041,0xeb16210138d943,0xeac05143aab845,0x4e645383ab688d,0xeafc14013c088f,0xeb1855c13b3150,0xeb1c4643ac68d9],[0x10040b40be01e01d,32770,0xea785043a9a041,0x4e602081390042,0x4e4010c3ac7942,0xea9c5103aa5044,0xeab22143aac045,0x4e401343ab0945,0xeb20534138908d,0xeade2383ab704e,0xeaf453c3abb84f,0x4e665401390050,0x4e2434c1390053,0xeb2474c3ac8953,0xeb123583ac4056,0xeb282643ac9859,61647193],[0x100d0c1049012004,0xe00101401d,0x4e56504138e041,0x4eb211013a6143,0x4edc5383acb085,0xeb2e24013b804f,0xeb3245c3acc097],[0x104a01d08300a00e,0x4001002068,0xeab4114138d944,0xeb3474c3ab1945,0xeb3656413891d4],[0x10c904802b02e012,0x104a004008001002,0x4c08300f00e,0xea7a504138e841,0xea8e20c139a042,0x4e9251013c3143,0x4e521181394845,0xeb3a8243ace1c9,0x4e242383ab804d,0xeaf023c3acf14e,0x4e2c14013b794f,0x4e24248138e851,0xeb261503ac5093,0xeb3e6603aca094],[0x10120410140ca00d,0x100e004008082002,15,0x4e44504138f041,0x4e705083aa0842,0x4e5211013a4943,0x4e521143aad884,0x4e5211813c6085,0xeaea5343ab884d,0x4e2c13c138f14e,0xeb40240138f050,0xeb185483ac2851,0xeb421503aca853,0xeb463503ad1094,0xeb361543ad2114],[0x102e01d01200a00e,0x4001002083,0x4e5211413a4944,20484567]])) (TN (
  TL [[0x101d08300a00200e,4,0x4ebc71413ae9c4,0x4e5212c139484a,20531225],[0x100800401600e084,0x1d00208e,0x4e242041389841,0x4e261083ab2941,0x4e2610c3a99882,0xea901103aa0083,0xeaa41143aa5944,0xeacc13c3aae145,0x4ec053c3ab38cf,0xead014013b09cf,0xead254013890d0,0xead414c13b21d0,0xead81583ab5854,0xeadc15c3ab69d6,0xeae01643ab78d7,61573465],[0x100a01600e008004,4139,0x4e365103ab9083,0xeaba5143aa9845,0xeae635c13ae0d6,0xeaea5643aba118],[0x10a801602b00e012,0x100100202e048008,61444,0x4e9c5041389081,0x4e6210c138a042,0x4e8c51013a1884,0xeace33813a7045,0xeaec74013890d0,0x4e841503ab5052,0xeaf03643abb857],[0x100a01600e008,0x4e725081399042,0x4e8e50c13a2043,0xeaa81143abc884,0x4e6404813a1145,0xeaf415013b6893,0x4ede15c13b7154,0xeaf6364138f157],[0x10080ac0ab01600e,16386,0x4e24204138b041,0x4e2210813aa941,0x4e7450c1390043,0x4e92510138b044,0xeaaa21413aa845,0x4e2c13813ad945,0x4e4053813890ce,0x4e2433c138b00f,0xead61483abe1cf,0xeafa15813a1053,0x4e4015c3abf156,0x4e2c06413b8157],[0x101200e00a016008,4109,0x4e765081399842,0x4eac11013a5143,0x4ecc5483abf885,0x4ee42501399853,0x4eee25c3ac0114,0xeb0446c3ac0917],[0x101601d08300a00e,0x8004001002,0x4e36510138c044,0xeabe5143aab045,0xeb0873c3ac1a07,0x4e3a16413be9d0,61614425]]) (
  TL [[0x104c01d08300a00e,0x4001002014068,0x4e5211413a4943,20636054]]))
noncomputable def s62_h10 (i : Nat) : List Nat := s62_hT10.get [] i
noncomputable def s62_chk10 (j : Nat) : Bool := stOKF false s62_T s62_t 9 116 s62_st9 (s62_st10 j) (s62_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C10_0 : sp s62_chk10 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C10_1 : sp s62_chk10 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C10_2 : sp s62_chk10 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C10_3 : sp s62_chk10 1 24 := span_ok (by decide +kernel)
theorem s62_C10 : sp s62_chk10 25 0 := (range_split s62_C10_0 (range_split s62_C10_1 (range_split s62_C10_2 s62_C10_3)))
theorem s62_I10 : LevelNF false s62_T 10 25 s62_st10 := levelStepF s62_B s62_W s62_I9 s62_C10
noncomputable def s62_stT11 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,196621)]
noncomputable def s62_st11 (i : Nat) : List Nat := getW swAt (s62_stT11.get (0,0) i)
noncomputable def s62_hT11 : BTree (List Nat) := 
  TL [[536577,0xea645043a98841,0xea685083a99842,0xea6c50c3a9a843,0xea705103a9b844,0xea7412c3a9c845,0xea781303a9d94b,0xea7c1343a9e94c,0xea801383a9f94d,0xea8453c3aa084f,0xea885403aa1850,0xea8c1483aa2851,0xea9014c3aa3952,61491284]]
noncomputable def s62_h11 (i : Nat) : List Nat := s62_hT11.get [] i
noncomputable def s62_chk11 (j : Nat) : Bool := stOKF false s62_T s62_t 10 25 s62_st10 (s62_st11 j) (s62_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_C11 : sp s62_chk11 1 0 := span_ok (by decide +kernel)
theorem s62_I11 : LevelNF false s62_T 11 1 s62_st11 := levelStepF s62_B s62_W s62_I10 s62_C11
theorem s62_L : LowN false s62_R s62_T 12 := lowSearchF s62_B s62_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 11 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 384219214553503575 384274327575951223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out; rw [nrm_neg] at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 12 := s62_L
theorem hmon_step (r1 r2 : Row) (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hnm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) :
    ∀ a ∈ execute gs w, bit r1 a = true → bit r2 a = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun x hx => hleg x (by simp [hx])) (fun x hx => hnm x (by simp [hx]))
    intro a ha h1; rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha h1
    · rw [List.mem_singleton.mp ha] at h1 ⊢
      have hgl := hleg g (by simp); have hgn := hnm g (by simp)
      have hgd : ∀ i, bit r1 (w.getD i zero) = true → bit r2 (w.getD i zero) = true := by
        intro i hi; rw [List.getD_eq_getElem?_getD] at hi ⊢; cases hx : w[i]? with
        | none => rw [hx] at hi; simp [bit_zero] at hi
        | some v => rw [hx] at hi; exact hw v (List.mem_of_getElem? hx) hi
      obtain ⟨op, ins⟩ := g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgl
      rcases hgl.1 with rfl | rfl | rfl
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_one]
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact ⟨hgd i h1.1, hgd j h1.2⟩
        · have := hgl.2; simp at this
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_zero] at h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl (hgd i h1); exact Or.inr (hgd j h1)
        · have := hgl.2; simp at this
      · simp [isNot] at hgn
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs1 ih => exact ih (w ++ [gv w g])
theorem split_one_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ q ∈ pre, isNot q = false) ∧ (∀ q ∈ post, isNot q = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases hg : isNot g
    · rw [List.countP_cons, hg] at h; simp at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hg; exact hpre q hq
    · rw [List.countP_cons, hg] at h; simp at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      exact h
theorem getD_mon {w : List Sig} {r1 r2 : Row} {i : Nat}
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) (h1 : bit r1 (w.getD i zero) = true) :
    bit r2 (w.getD i zero) = true := by
  rw [List.getD_eq_getElem?_getD] at h1 ⊢; cases hx : w[i]? with
  | none => rw [hx] at h1; simp [bit_zero] at h1
  | some v => rw [hx] at h1; exact hw v (List.mem_of_getElem? hx) h1
theorem in_0_false : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = false := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_127_true : ∀ a ∈ theInputs, bit ⟨127,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_127 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨127,by omega⟩ a = true := fun a ha _ => in_127_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit127 : bit ⟨127,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 11 := by
        have := congrArg List.length hgs; simp at this; omega
      have hleg_pre : ∀ q ∈ pre, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_post : ∀ q ∈ post, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_g : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := legal g (hgs ▸ by simp)
      have hg_op : g.op = GateOp.not := by cases ho : g.op <;> simp [isNot, ho] at hgn ⊢
      have hex : execute C.gates theInputs = execute post (execute pre theInputs ++ [gv (execute pre theInputs) g]) := by
        rw [hgs, execute_append]; rfl
      obtain ⟨op, ins⟩ := g; simp only [] at hg_op; subst hg_op
      cases ins with
      | nil =>
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨127,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨127,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_le_127 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨127,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨127,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · exfalso
              have ha0 : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero) = false := by
                cases h0a : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero)
                · rfl
                · have := getD_mon h0r h0a; rw [har] at this; exact Bool.noConfusion this
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit ⟨0,by omega⟩ v = true → bit r v = true := by
                intro v hv h0v; rcases List.mem_append.mp hv with hv | hv
                · exact h0r v hv h0v
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har]; rfl
              have hout := hmon_step ⟨0,by omega⟩ r post _ hleg_post hpost hstep
              have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, g_bit0]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, hgr] at hb2; exact Bool.noConfusion hb2
            · rfl
        have b := baseOK_ok stopB
        have out := get_rep (u:=false) (execute pre theInputs) i
        rw [heq_a] at out; unfold Repr at out; simp only [nrm_false] at out
        obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) pre theInputs hleg_pre (fun _ => hpre) graph_proper (out.resolve_right (fun h => h graph_proper))
        have ns : theInputs.all plainWord = true := b.plainR
        rw [nrm_map ns] at sub
        have eq : S = theInputs.toFinset := by
          ext a; constructor
          · exact fun h => List.mem_toFinset.mpr (sub a h)
          · intro ha; obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
        have le := List.countP_le_length (p := fun g => !isNot g) (l := pre)
        exact excludes (u:=false) (L:=12) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_96720__k13_aux

theorem PEqualNP.Outside.V_meta_96720__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087593519070180778484524482678978423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087593519070180778484524482678978423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96720__k13_aux.upper, PEqualNP.Outside.V_meta_96720__k13_aux.lower⟩
