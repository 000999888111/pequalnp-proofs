import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79862__k13_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt pm.1 64 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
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
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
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
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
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
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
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
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 64 := by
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
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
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
        have hlt_m : m2 < 2 ^ 64 := by
          have hb0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 64 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 64 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 64 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 64 := by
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    ∃ (hp : p < 64) (hn : n < 64), W a ∈ (l.map W).toFinset ∧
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
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^64)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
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
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^64)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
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
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^64) (p n : Nat) : findWU l p n < 2^64 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 64
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^64) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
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
    ∃ (hp : p < 64) (hn : n < 64),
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
    (lt : ∀ x ∈ l, x < 2^64)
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
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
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
  | 0 => 0x2222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f0
  | 3 => 0x0000ff000000ff00
  | _ => 0x00000000ffff0000
def loM : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x3030303030303030
  | 2 => 0x0f000f000f000f00
  | 3 => 0x00ff000000ff0000
  | _ => 0x0000ffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff
  | _ => 0xffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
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
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 5) = true) :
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
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xeeeeeeeeeeeeeeee]) (
  TL [0xeeeaeeeaeeeaeeea,0xffffccc0ffffccc0,0xaaaaaaaaaaaa0000,0xccccccccc0c0c0c0,0xeeeeeeeeecececec,0xeeeeeeeeeaeaeaea,0xfaf0faf0faf0faf0,0xffffffffe0e0e0e0])) (
  TL [0xeeeeeeee,0xeee0eee0eee0eee0,0xffffffff00000000,0xf5c4f5c4f5c4f5c4,0xfee0fee0fee0f000,0xffffeee8ffffeee8,0xfffffffffff08880,0xfaaaf888faaaf888])) (TN (TN (
  TL [0xfafa0000fafa,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x88aa88aa88aa88aa,0xa2a2a2a2a2a2a2a2,0xc0c0c0c0c0c0c0c,0xffff3030ffff3030,0xfffff000fffff000]) (
  TL [0xff00ff00f000f000,0xffffaaaaffffa0a0,0xfafafafafaaafaaa,0xfcfcfcfcfcccfccc,0xffffffff88888888,0xfefefefefefefefe,0xffffeeeeffffeeee,0xffffffffeeeeeeee])) (
  TL [0xffffffffff00ff00,0xffff8888f0f08080,0xfffffffff0f0f0f0,0xfef0fef0fef0fef0,0xeeeeeeeeee00ee00,0xeeeeeeee00000000,0xeeeeeeeee000e000,0xeeeeeeeeeee0eee0]))) (TN (TN (TN (
  TL [0x3300330033003300,0xffffa0a0ffffa0a0,0xaaaa8800aaaa8800,0x3333202033332020,0xeca0eca0eca0eca0,0xfac8fac8fac8fac8,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee]) (
  TL [0xff00aa00ff00aa00,0xffffaaaaf0f0a0a0,0xffffccccaaaa8888,0xffffc0c0ffffc0c0,0xaaaaa0a0aaaaa0a0,0xfaf8faf8faf8faf8,0xa8a8a8a8a8a8a8a8,0xfc00fc00fc00fc00])) (
  TL [0xffffffffffff8888,0xfff0fff0fff08880,0xf888f888f888f888,0xfffff888fffff888,0xffffeee0ffffeee0,0xfff0aaa0fff0aaa0,0xffffaaaaffffaaaa,0xfff0fff0fff0aaa0])) (TN (TN (
  TL [0xffffff00ffffff00,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0xfffff0f0fffff0f0,0xf8f8f8f8f8f8f8f8,0xf8f80000f8f8,0x7770777077707770,0x222222aa222222aa]) (
  TL [0xfffcfffcfffcfffc,0xfffffcfcfffffcfc,0xfffffffffcfcfcfc,0xffffffffffffcccc,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xfffffffffffff0f0])) (
  TL [0xfcfca8a8fcfca8a8,0xfff0fcf0fff0fcf0,0xffffffffffffaaaa,0xf0f0a0a0f0f0a0a0,0xfff0faf0fff0faf0,0xffffffffaaaaaaaa,0xeaeaeac0eaeaeac0,0xeaeaeaeaeac0eac0])))) (TN (TN (TN (TN (
  TL [0xff00ff00ff00ff00,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xffff0000ffff0000,0xcc00cc00cc00cc,0xaa00aa00aa00aa,0xffffcc00ffffcc00]) (
  TL [0xee00ee00ee00ee00,0xfffffffffff0fff0,0xf0f0f0f0f000f000,0xffffffffa0a0a0a0,0xeac0eac0eac0eac0,0xff00cc00ff00cc00,0xffffffccffffffcc,0xffffffffcccccccc])) (
  TL [0xaaaa8888aaaa8888,0xffffccccffffcccc,0xffffffffeee0eee0,0xffffffffffff0000,0xeee0eee0eee00000,0xfff0ccc0fff0ccc0,0xffffaaa0ffffaaa0,0xfff08880fff08880])) (TN (TN (
  TL [0xa0aaa0aaa0aaa0aa,0x2222222222222222,0xaa00aa00aa00aa00,0x3030303030303030,0xf000f000f000f000,0xf000f000f000f0,0xff88ff88ff88ff88,0xffff8888ffff8888]) (
  TL [0xecececececececec,0xf0a0f0a0f0a0f0a0,0xfffafffafffafffa,0xfffffafafffffafa,0xfffffffffafafafa,0xeaeaeaeaeaeaeaea,0xfcf0fcf0fcf0fcf0,0xffffffffc0c0c0c0])) (
  TL [0xeeeeeeeee0e0e0e0,0xfaf0eac0faf0eac0,0xfffffac8fffffac8,0xfafafac8fafafac8,0xfafac8c8fafac8c8,0xfffaffc8fffaffc8,0xfffffffffafac8c8,0xfafafafafa00fa00]))) (TN (TN (TN (
  TL [0xeeee0000eeee,0x22aa22aa22aa22aa,0xcc00cc00cc00cc00,0xaa88aa88aa88aa88,0x3232323232323232,0xfafafafafafafafa,0xf0c0f0c0f0c0f0c0,0xfa00fa00fa00fa]) (
  TL [0xffffa8a8ffffa8a8,0xfcfcfcfcfc00fc00,0xffffffffaaaa8888,0xfffffffff0f0c0c0,0xffffaaaaffff8888,0xaaaaaaaaa000a000,0xccccccccc000c000,0xaaaaaaaaaaa0aaa0])) (
  TL [0xeeeceeeceeeceeec,0xfaaafaaaf888f888,0xfaaafaaafaaaf000,0xfffffffff000f000,0xfff0f8f0fff0f8f0,0xfffffffff0f08080,0xf0f08080f0f08080,0xfffff8f8fffff8f8])) (TN (
  TL [0xaaaaaaa0aaaaaaa0,0x888800008888,0xf0f0fafaf0f0fafa,0xaa000000aa,0xaaaa0000aaaa,0xcccc0000cccc,0xfffffff0fffffff0,0xfff00000fff0]) (
  TL [0xeaeaeaeaeaeac0c0,0xfafaf8f8fafaf8f8,0xffaaff88ffaaff88,0xf0f0c0c0f0f0c0c0,0xaaaaaaaaa0a0a0a0,0xffffccccf0f0c0c0,0xaaaaaaaa88888888,0xffffccccffffc000]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s7_T : Nat := 0xe8e8e8e8e8e8e8e8
def s7_R : List Nat := [0, 1, 2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s7_Y : ∀ i < 0, SliceN true s7_R s7_T (s7_zAt i) := by omega
noncomputable def s7_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s7_cutAt (i : Nat) : CutV := mkCutF true s7_zAt (s7_cAt i)
noncomputable def s7_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s7_kcAt (_ : Nat) : List Nat := []
def s7_permAt (_ : Nat) : List Nat := []
noncomputable def s7_t : FTabs := ⟨0, s7_cutAt, [(3,8),(5,32),(6,64)], 0, s7_kwAt, 0, s7_kcAt, 0, s7_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_W : FTabsP true s7_R s7_T s7_t :=
  ⟨cutsGoodF s7_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s7_T (s7_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s7_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s7_T (s7_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s7_st2 (_ : Nat) : List Nat := []
theorem s7_I2 : LevelNF true s7_T 2 0 s7_st2 := by intro j hj; omega
noncomputable def s7_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s7_st3 (i : Nat) : List Nat := getW swAt (s7_stT3.get (0,0) i)
noncomputable def s7_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s7_h3 (i : Nat) : List Nat := s7_hT3.get [] i
noncomputable def s7_chk3 (j : Nat) : Bool := stOKF true s7_T s7_t 2 0 s7_st2 (s7_st3 j) (s7_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C3 : sp s7_chk3 1 0 := span_ok (by decide +kernel)
theorem s7_I3 : LevelNF true s7_T 3 1 s7_st3 := levelStepF s7_B s7_W s7_I2 s7_C3
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchF s7_B s7_I3 (by omega) (by decide +kernel)

def s17_T : Nat := 0xfee8fee8fee8fee8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_S1 : SliceN true s17_R s17_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_S2 : SliceN true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_S3 : SliceN true s17_R s17_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 4, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
  · exact s17_S1
  · exact s17_S2
  · exact s17_S3
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwT : BTree KwD := 
  TL [(3,4,2,5,1,6),(3,8,2,9,1,10)]
noncomputable def s17_kwAt (i : Nat) : KwD := s17_kwT.get (0,0,0,0,0,0) i
noncomputable def s17_kcAt (_ : Nat) : List Nat := []
def s17_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | 2 => [2,1]
  | 3 => [1,2]
  | 4 => [1,2,1]
  | 5 => [1,0]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | 9 => [0,1,2]
  | 10 => [0,1,2,1]
  | _ => []
noncomputable def s17_t : FTabs := ⟨4, s17_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 2, s17_kwAt, 0, s17_kcAt, 11, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s17_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s17_st2 (_ : Nat) : List Nat := []
theorem s17_I2 : LevelNF true s17_T 2 0 s17_st2 := by intro j hj; omega
noncomputable def s17_stT3 : BTree (Nat × Nat) := 
  TL [(0x6005004001,0)]
noncomputable def s17_st3 (i : Nat) : List Nat := getW swAt (s17_stT3.get (0,0) i)
noncomputable def s17_hT3 : BTree (List Nat) := 
  TL [[12290]]
noncomputable def s17_h3 (i : Nat) : List Nat := s17_hT3.get [] i
noncomputable def s17_chk3 (j : Nat) : Bool := stOKF true s17_T s17_t 2 0 s17_st2 (s17_st3 j) (s17_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C3 : sp s17_chk3 1 0 := span_ok (by decide +kernel)
theorem s17_I3 : LevelNF true s17_T 3 1 s17_st3 := levelStepF s17_B s17_W s17_I2 s17_C3
noncomputable def s17_stT4 : BTree (Nat × Nat) := 
  TL [(0x5007003002001,0)]
noncomputable def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stT4.get (0,0) i)
noncomputable def s17_hT4 : BTree (List Nat) := 
  TL [[8193,61452800]]
noncomputable def s17_h4 (i : Nat) : List Nat := s17_hT4.get [] i
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 1 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C4 : sp s17_chk4 1 0 := span_ok (by decide +kernel)
theorem s17_I4 : LevelNF true s17_T 4 1 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
noncomputable def s17_stT5 : BTree (Nat × Nat) := 
  TL [(0x9003008002001,0)]
noncomputable def s17_st5 (i : Nat) : List Nat := getW swAt (s17_stT5.get (0,0) i)
noncomputable def s17_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xea7670c3a9d1c2,0xea6a7183a9a1c5,0xfa402003e8807]]
noncomputable def s17_h5 (i : Nat) : List Nat := s17_hT5.get [] i
noncomputable def s17_chk5 (j : Nat) : Bool := stOKF true s17_T s17_t 4 1 s17_st4 (s17_st5 j) (s17_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C5 : sp s17_chk5 1 0 := span_ok (by decide +kernel)
theorem s17_I5 : LevelNF true s17_T 5 1 s17_st5 := levelStepF s17_B s17_W s17_I4 s17_C5
noncomputable def s17_stT6 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s17_st6 (i : Nat) : List Nat := getW swAt (s17_stT6.get (0,0) i)
noncomputable def s17_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea645043a98940,0xea6e50c3a99942,0xea725143a9c144]]
noncomputable def s17_h6 (i : Nat) : List Nat := s17_hT6.get [] i
noncomputable def s17_chk6 (j : Nat) : Bool := stOKF true s17_T s17_t 5 1 s17_st5 (s17_st6 j) (s17_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C6 : sp s17_chk6 1 0 := span_ok (by decide +kernel)
theorem s17_I6 : LevelNF true s17_T 6 1 s17_st6 := levelStepF s17_B s17_W s17_I5 s17_C6
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchF s17_B s17_I6 (by omega) (by decide +kernel)

def s12_T : Nat := 0xa880a880a880a880
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s12_B s7_B s7_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
  intro i hi; interval_cases i
  · exact s12_S0
noncomputable def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
noncomputable def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
noncomputable def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s12_kcAt (_ : Nat) : List Nat := []
def s12_permAt (_ : Nat) : List Nat := []
noncomputable def s12_t : FTabs := ⟨1, s12_cutAt, [(7,128),(11,2048),(13,8192)], 0, s12_kwAt, 0, s12_kcAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s12_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_stT4 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stT4.get (0,0) i)
noncomputable def s12_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hT4.get [] i
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s10_T : Nat := 0xeae8eae8eae8eae8
def s10_R : List Nat := [0, 1, 2, 3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s10_B s7_B s7_L (by decide +kernel)
def s10_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 1, SliceN true s10_R s10_T (s10_zAt i) := by
  intro i hi; interval_cases i
  · exact s10_S0
noncomputable def s10_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s10_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s10_cT.get (0,[]) i
noncomputable def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
noncomputable def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s10_kcAt (_ : Nat) : List Nat := []
def s10_permAt (_ : Nat) : List Nat := []
noncomputable def s10_t : FTabs := ⟨1, s10_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s10_kwAt, 0, s10_kcAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s10_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st3 (_ : Nat) : List Nat := []
theorem s10_I3 : LevelNF true s10_T 3 0 s10_st3 := by intro j hj; omega
noncomputable def s10_stT4 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s10_st4 (i : Nat) : List Nat := getW swAt (s10_stT4.get (0,0) i)
noncomputable def s10_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s10_h4 (i : Nat) : List Nat := s10_hT4.get [] i
noncomputable def s10_chk4 (j : Nat) : Bool := stOKF true s10_T s10_t 3 0 s10_st3 (s10_st4 j) (s10_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C4 : sp s10_chk4 1 0 := span_ok (by decide +kernel)
theorem s10_I4 : LevelNF true s10_T 4 1 s10_st4 := levelStepF s10_B s10_W s10_I3 s10_C4
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchF s10_B s10_I4 (by omega) (by decide +kernel)

def s19_T : Nat := 0xeaa8eaa8eaa8eaa8
def s19_R : List Nat := [0, 1, 2, 3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 0, SliceN true s19_R s19_T (s19_zAt i) := by omega
noncomputable def s19_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
noncomputable def s19_kwT : BTree KwD := 
  TL [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
noncomputable def s19_kwAt (i : Nat) : KwD := s19_kwT.get (0,0,0,0,0,0) i
noncomputable def s19_kcAt (_ : Nat) : List Nat := []
def s19_permAt (_ : Nat) : List Nat := []
noncomputable def s19_t : FTabs := ⟨0, s19_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s19_kwAt, 0, s19_kcAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st4 (_ : Nat) : List Nat := []
theorem s19_I4 : LevelNF true s19_T 4 0 s19_st4 := by intro j hj; omega
noncomputable def s19_stT5 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s19_st5 (i : Nat) : List Nat := getW swAt (s19_stT5.get (0,0) i)
noncomputable def s19_hT5 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
noncomputable def s19_h5 (i : Nat) : List Nat := s19_hT5.get [] i
noncomputable def s19_chk5 (j : Nat) : Bool := stOKF true s19_T s19_t 4 0 s19_st4 (s19_st5 j) (s19_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_C5 : sp s19_chk5 1 0 := span_ok (by decide +kernel)
theorem s19_I5 : LevelNF true s19_T 5 1 s19_st5 := levelStepF s19_B s19_W s19_I4 s19_C5
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchF s19_B s19_I5 (by omega) (by decide +kernel)

def s13_T : Nat := 0xe880e880e880e880
def s13_R : List Nat := [0, 1, 2, 3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s13_B s7_B s7_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 4, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
  · exact s13_S1
  · exact s13_S2
  · exact s13_S3
noncomputable def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
noncomputable def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
noncomputable def s13_kwT : BTree KwD := 
  TL [(11,12,10,13,9,14),(7,12,6,13,5,14)]
noncomputable def s13_kwAt (i : Nat) : KwD := s13_kwT.get (0,0,0,0,0,0) i
noncomputable def s13_kcAt (_ : Nat) : List Nat := []
def s13_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | _ => []
noncomputable def s13_t : FTabs := ⟨4, s13_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 2, s13_kwAt, 0, s13_kcAt, 9, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s13_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 9 0 = true) i (Nat.zero_le i) hi⟩
def s13_st2 (_ : Nat) : List Nat := []
theorem s13_I2 : LevelNF true s13_T 2 0 s13_st2 := by intro j hj; omega
noncomputable def s13_stT3 : BTree (Nat × Nat) := 
  TL [(0x900c00b00a,0)]
noncomputable def s13_st3 (i : Nat) : List Nat := getW swAt (s13_stT3.get (0,0) i)
noncomputable def s13_hT3 : BTree (List Nat) := 
  TL [[8193]]
noncomputable def s13_h3 (i : Nat) : List Nat := s13_hT3.get [] i
noncomputable def s13_chk3 (j : Nat) : Bool := stOKF true s13_T s13_t 2 0 s13_st2 (s13_st3 j) (s13_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C3 : sp s13_chk3 1 0 := span_ok (by decide +kernel)
theorem s13_I3 : LevelNF true s13_T 3 1 s13_st3 := levelStepF s13_B s13_W s13_I2 s13_C3
noncomputable def s13_stT4 : BTree (Nat × Nat) := 
  TL [(0x900300200b00a,0)]
noncomputable def s13_st4 (i : Nat) : List Nat := getW swAt (s13_stT4.get (0,0) i)
noncomputable def s13_hT4 : BTree (List Nat) := 
  TL [[12289,61442311]]
noncomputable def s13_h4 (i : Nat) : List Nat := s13_hT4.get [] i
noncomputable def s13_chk4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 1 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C4 : sp s13_chk4 1 0 := span_ok (by decide +kernel)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
noncomputable def s13_stT5 : BTree (Nat × Nat) := 
  TL [(0x900300200100a,0)]
noncomputable def s13_st5 (i : Nat) : List Nat := getW swAt (s13_stT5.get (0,0) i)
noncomputable def s13_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xfa400c03e8802,0xea643183a988c5,0xea6c3203a9a8c7]]
noncomputable def s13_h5 (i : Nat) : List Nat := s13_hT5.get [] i
noncomputable def s13_chk5 (j : Nat) : Bool := stOKF true s13_T s13_t 4 1 s13_st4 (s13_st5 j) (s13_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C5 : sp s13_chk5 1 0 := span_ok (by decide +kernel)
theorem s13_I5 : LevelNF true s13_T 5 1 s13_st5 := levelStepF s13_B s13_W s13_I4 s13_C5
noncomputable def s13_stT6 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s13_st6 (i : Nat) : List Nat := getW swAt (s13_stT6.get (0,0) i)
noncomputable def s13_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea661043a98840,0xea6e10c3a9a042,0xea721143a9c044]]
noncomputable def s13_h6 (i : Nat) : List Nat := s13_hT6.get [] i
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 1 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C6 : sp s13_chk6 1 0 := span_ok (by decide +kernel)
theorem s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s18_T : Nat := 0xeaa8e880eaa8e880
def s18_R : List Nat := [0, 1, 2, 3, 4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s18_B s17_B s17_L (by decide +kernel)
theorem s18_S1 : SliceN true s18_R s18_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S2 : SliceN true s18_R s18_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s18_B s7_B s7_L (by decide +kernel)
theorem s18_S3 : SliceN true s18_R s18_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S4 : SliceN true s18_R s18_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S5 : SliceN true s18_R s18_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S6 : SliceN true s18_R s18_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S7 : SliceN true s18_R s18_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s18_B s13_B s13_L (by decide +kernel)
theorem s18_S8 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S9 : SliceN true s18_R s18_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s18_B s7_B s7_L (by decide +kernel)
theorem s18_S10 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S11 : SliceN true s18_R s18_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s18_B s7_B s7_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,2,3,4])
  | 2 => (0x2222222222222222,4,[2,3,4])
  | 3 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 4 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 5 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 6 => (0xffff0000ffff0000,6,[0,1,2,3])
  | 7 => (0xffff0000ffff,7,[0,1,2,3])
  | 8 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 9 => (0xcccc0000cccc,4,[0,2,3])
  | 10 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 12, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
  · exact s18_S1
  · exact s18_S2
  · exact s18_S3
  · exact s18_S4
  · exact s18_S5
  · exact s18_S6
  · exact s18_S7
  · exact s18_S8
  · exact s18_S9
  · exact s18_S10
  · exact s18_S11
noncomputable def s18_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(8,[]),(9,[]),(7,[(0,1,2)]),(10,[]),(0,[(1,0,1)]),(11,[])])
noncomputable def s18_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s18_cT.get (0,[]) i
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s18_kcAt (_ : Nat) : List Nat := []
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s18_t : FTabs := ⟨14, s18_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(25,33554432),(21,2097152),(30,0x40000000)], 0, s18_kwAt, 0, s18_kcAt, 6, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s18_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s18_st5 (_ : Nat) : List Nat := []
theorem s18_I5 : LevelNF true s18_T 5 0 s18_st5 := by intro j hj; omega
noncomputable def s18_stT6 : BTree (Nat × Nat) := 
  TL [(0xd00900400c001,0)]
noncomputable def s18_st6 (i : Nat) : List Nat := getW swAt (s18_stT6.get (0,0) i)
noncomputable def s18_hT6 : BTree (List Nat) := 
  TL [[0xa004003002]]
noncomputable def s18_h6 (i : Nat) : List Nat := s18_hT6.get [] i
noncomputable def s18_chk6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 0 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_C6 : sp s18_chk6 1 0 := span_ok (by decide +kernel)
theorem s18_I6 : LevelNF true s18_T 6 1 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
noncomputable def s18_stT7 : BTree (Nat × Nat) := 
  TL [(0x900300200c001,13),(0x9004003002001,13),(0x900300200100e,13)]
noncomputable def s18_st7 (i : Nat) : List Nat := getW swAt (s18_stT7.get (0,0) i)
noncomputable def s18_hT7 : BTree (List Nat) := 
  TL [[0x1004001009003002,0x100a008007006005,11,61442569],[0x100a00d009002004,0x100800500600c003,7,61442309],[0x100c001005003002,0x100a008007004009,14]]
noncomputable def s18_h7 (i : Nat) : List Nat := s18_hT7.get [] i
noncomputable def s18_chk7 (j : Nat) : Bool := stOKF true s18_T s18_t 6 1 s18_st6 (s18_st7 j) (s18_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_C7 : sp s18_chk7 3 0 := span_ok (by decide +kernel)
theorem s18_I7 : LevelNF true s18_T 7 3 s18_st7 := levelStepF s18_B s18_W s18_I6 s18_C7
noncomputable def s18_stT8 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s18_st8 (i : Nat) : List Nat := getW swAt (s18_stT8.get (0,0) i)
noncomputable def s18_hT8 : BTree (List Nat) := 
  TL [[32769,0xea6e5103a98844,0xea82d103a9f244,0xea705143a99045,0xea84d143a9ea45,0xea7651c3a9a847,0xea80d1c3a9fa47]]
noncomputable def s18_h8 (i : Nat) : List Nat := s18_hT8.get [] i
noncomputable def s18_chk8 (j : Nat) : Bool := stOKF true s18_T s18_t 7 3 s18_st7 (s18_st8 j) (s18_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_C8 : sp s18_chk8 1 0 := span_ok (by decide +kernel)
theorem s18_I8 : LevelNF true s18_T 8 1 s18_st8 := levelStepF s18_B s18_W s18_I7 s18_C8
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchF s18_B s18_I8 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe8a8e880e8a8e880
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s1_B s13_B s13_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 1, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨1, s1_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(21,2097152),(30,0x40000000)], 0, s1_kwAt, 0, s1_kcAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st6 (_ : Nat) : List Nat := []
theorem s1_I6 : LevelNF true s1_T 6 0 s1_st6 := by intro j hj; omega
noncomputable def s1_stT7 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s1_st7 (i : Nat) : List Nat := getW swAt (s1_stT7.get (0,0) i)
noncomputable def s1_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s1_h7 (i : Nat) : List Nat := s1_hT7.get [] i
noncomputable def s1_chk7 (j : Nat) : Bool := stOKF true s1_T s1_t 6 0 s1_st6 (s1_st7 j) (s1_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C7 : sp s1_chk7 1 0 := span_ok (by decide +kernel)
theorem s1_I7 : LevelNF true s1_T 7 1 s1_st7 := levelStepF s1_B s1_W s1_I6 s1_C7
theorem s1_L : LowN true s1_R s1_T 8 := lowSearchF s1_B s1_I7 (by omega) (by decide +kernel)

def s15_T : Nat := 0xfefefee8fefefee8
def s15_R : List Nat := [0, 1, 2, 3, 4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s15_B s17_B s17_L (by decide +kernel)
def s15_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | _ => (0,0,[])
theorem s15_Y : ∀ i < 1, SliceN true s15_R s15_T (s15_zAt i) := by
  intro i hi; interval_cases i
  · exact s15_S0
noncomputable def s15_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s15_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s15_cT.get (0,[]) i
noncomputable def s15_cutAt (i : Nat) : CutV := mkCutF true s15_zAt (s15_cAt i)
noncomputable def s15_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s15_kcAt (_ : Nat) : List Nat := []
def s15_permAt (_ : Nat) : List Nat := []
noncomputable def s15_t : FTabs := ⟨1, s15_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(18,262144),(20,1048576)], 0, s15_kwAt, 0, s15_kcAt, 0, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s15_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s15_st6 (_ : Nat) : List Nat := []
theorem s15_I6 : LevelNF true s15_T 6 0 s15_st6 := by intro j hj; omega
noncomputable def s15_stT7 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s15_st7 (i : Nat) : List Nat := getW swAt (s15_stT7.get (0,0) i)
noncomputable def s15_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s15_h7 (i : Nat) : List Nat := s15_hT7.get [] i
noncomputable def s15_chk7 (j : Nat) : Bool := stOKF true s15_T s15_t 6 0 s15_st6 (s15_st7 j) (s15_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_C7 : sp s15_chk7 1 0 := span_ok (by decide +kernel)
theorem s15_I7 : LevelNF true s15_T 7 1 s15_st7 := levelStepF s15_B s15_W s15_I6 s15_C7
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchF s15_B s15_I7 (by omega) (by decide +kernel)

def s20_T : Nat := 0xfeeefee8feeefee8
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s20_B s17_B s17_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 1, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s20_kcAt (_ : Nat) : List Nat := []
def s20_permAt (_ : Nat) : List Nat := []
noncomputable def s20_t : FTabs := ⟨1, s20_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(18,262144),(28,0x10000000)], 0, s20_kwAt, 0, s20_kcAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s20_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st6 (_ : Nat) : List Nat := []
theorem s20_I6 : LevelNF true s20_T 6 0 s20_st6 := by intro j hj; omega
noncomputable def s20_stT7 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s20_st7 (i : Nat) : List Nat := getW swAt (s20_stT7.get (0,0) i)
noncomputable def s20_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s20_h7 (i : Nat) : List Nat := s20_hT7.get [] i
noncomputable def s20_chk7 (j : Nat) : Bool := stOKF true s20_T s20_t 6 0 s20_st6 (s20_st7 j) (s20_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_C7 : sp s20_chk7 1 0 := span_ok (by decide +kernel)
theorem s20_I7 : LevelNF true s20_T 7 1 s20_st7 := levelStepF s20_B s20_W s20_I6 s20_C7
theorem s20_L : LowN true s20_R s20_T 8 := lowSearchF s20_B s20_I7 (by omega) (by decide +kernel)

def s2_T : Nat := 0xeee8eee8eee8eee8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s2_B s7_B s7_L (by decide +kernel)
def s2_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 1, SliceN true s2_R s2_T (s2_zAt i) := by
  intro i hi; interval_cases i
  · exact s2_S0
noncomputable def s2_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s2_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s2_cT.get (0,[]) i
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s2_kcAt (_ : Nat) : List Nat := []
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨1, s2_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s2_kwAt, 0, s2_kcAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s2_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st3 (_ : Nat) : List Nat := []
theorem s2_I3 : LevelNF true s2_T 3 0 s2_st3 := by intro j hj; omega
noncomputable def s2_stT4 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s2_st4 (i : Nat) : List Nat := getW swAt (s2_stT4.get (0,0) i)
noncomputable def s2_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s2_h4 (i : Nat) : List Nat := s2_hT4.get [] i
noncomputable def s2_chk4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C4 : sp s2_chk4 1 0 := span_ok (by decide +kernel)
theorem s2_I4 : LevelNF true s2_T 4 1 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchF s2_B s2_I4 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeac8eac8eac8eac8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 0, SliceN true s23_R s23_T (s23_zAt i) := by omega
noncomputable def s23_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s23_kcAt (_ : Nat) : List Nat := []
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨0, s23_cutAt, [(3,8),(6,64),(9,512)], 0, s23_kwAt, 0, s23_kcAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s23_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st2 (_ : Nat) : List Nat := []
theorem s23_I2 : LevelNF true s23_T 2 0 s23_st2 := by intro j hj; omega
noncomputable def s23_stT3 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s23_st3 (i : Nat) : List Nat := getW swAt (s23_stT3.get (0,0) i)
noncomputable def s23_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s23_h3 (i : Nat) : List Nat := s23_hT3.get [] i
noncomputable def s23_chk3 (j : Nat) : Bool := stOKF true s23_T s23_t 2 0 s23_st2 (s23_st3 j) (s23_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_C3 : sp s23_chk3 1 0 := span_ok (by decide +kernel)
theorem s23_I3 : LevelNF true s23_T 3 1 s23_st3 := levelStepF s23_B s23_W s23_I2 s23_C3
theorem s23_L : LowN true s23_R s23_T 4 := lowSearchF s23_B s23_I3 (by omega) (by decide +kernel)

def s22_T : Nat := 0xeac8e880eac8e880
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s22_B s2_B s2_L (by decide +kernel)
theorem s22_S1 : SliceN true s22_R s22_T (0xaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]) := mkSlice (w:=1) s22_B s2_B s2_L (by decide +kernel)
theorem s22_S2 : SliceN true s22_R s22_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S3 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S4 : SliceN true s22_R s22_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S5 : SliceN true s22_R s22_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S6 : SliceN true s22_R s22_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S7 : SliceN true s22_R s22_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s22_B s13_B s13_L (by decide +kernel)
theorem s22_S8 : SliceN true s22_R s22_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S9 : SliceN true s22_R s22_T (0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s23_B s23_L (by decide +kernel)
theorem s22_S10 : SliceN true s22_R s22_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S11 : SliceN true s22_R s22_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s22_B s7_B s7_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 1 => (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4])
  | 2 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 4 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 5 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 6 => (0xaaaa0000aaaa,4,[1,2,3])
  | 7 => (0xffff0000ffff,7,[0,1,2,3])
  | 8 => (0xcccc0000cccc,4,[0,2,3])
  | 9 => (0xffff0000ffff0000,4,[0,1,2,3])
  | 10 => (0xf0f00000f0f0,4,[0,1,3])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 12, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
  · exact s22_S1
  · exact s22_S2
  · exact s22_S3
  · exact s22_S4
  · exact s22_S5
  · exact s22_S6
  · exact s22_S7
  · exact s22_S8
  · exact s22_S9
  · exact s22_S10
  · exact s22_S11
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(0,0,1)])]) (
  TL [(8,[]),(9,[]),(7,[(0,0,2)]),(10,[]),(11,[]),(7,[(0,0,3)]),(7,[]),(7,[(0,2,3)])])
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwT : BTree KwD := TN (TN (
  TL [(25,3,17,11,9,19),(22,3,18,7,6,19),(13,18,12,19,9,22),(13,3,9,7,5,11),(22,9,18,13,6,25),(25,6,17,14,9,22),(11,28,10,13,9,30),(7,28,6,25,5,14)]) (
  TL [(19,9,3,25,17,11),(19,6,3,22,18,7)])) (
  TL [(11,5,9,7,3,13),(22,9,20,11,6,25),(13,6,12,7,5,14),(25,6,9,22,24,7),(19,12,18,13,17,14),(14,3,10,7,6,11),(22,3,6,19,18,7),(14,9,12,11,10,13)])
noncomputable def s22_kwAt (i : Nat) : KwD := s22_kwT.get (0,0,0,0,0,0) i
noncomputable def s22_kcT : BTree (List Nat) := 
  TL [[10,0,11],[13,0,14],[15,4,16],[10,5,17]]
noncomputable def s22_kcAt (i : Nat) : List Nat := s22_kcT.get [] i
def s22_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
noncomputable def s22_t : FTabs := ⟨16, s22_cutAt, [(7,128),(11,2048),(13,8192),(19,524288),(14,16384),(22,4194304),(25,33554432),(30,0x40000000),(29,0x20000000),(27,0x8000000)], 18, s22_kwAt, 4, s22_kcAt, 2, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 18 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s22_kcAt j).all (fun e => Nat.blt e 18)) 4 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s22_st4 (_ : Nat) : List Nat := []
theorem s22_I4 : LevelNF true s22_T 4 0 s22_st4 := by intro j hj; omega
noncomputable def s22_stT5 : BTree (Nat × Nat) := 
  TL [(0x1000300200100f,0),(0x900300200100b,16),(0x9003002001011,18),(0x9003002001013,16),(0x9003002001014,18),(0x9003015002001,13),(0x9016003002001,13)]
noncomputable def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stT5.get (0,0) i)
noncomputable def s22_hT5 : BTree (List Nat) := 
  TL [[5],[10,4101124],[12300],[0,0xfa500803ec202],[12295],[28682],[0xa007002001]]
noncomputable def s22_h5 (i : Nat) : List Nat := s22_hT5.get [] i
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 0 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C5 : sp s22_chk5 7 0 := span_ok (by decide +kernel)
theorem s22_I5 : LevelNF true s22_T 5 7 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
noncomputable def s22_stT6 : BTree (Nat × Nat) := TN (TN (
  TL [(0x900300200100a,53254),(0xd009017002001,0),(0xd003002001018,0),(0x9003002001019,0),(0x900300200101a,13),(0x12009003002001,0),(0x300201b00100f,13),(0x300201b00100b,53257)]) (
  TL [(0xd00901f002001,0),(0xd003002001020,0),(0x9003002001021,0),(0x300200102200e,53257),(0x300200102300e,53257),(0x9003002001024,13),(0x3002001023011,53257),(0x9003002001025,13)])) (TN (
  TL [(0x900300200100b,53253),(0x300200100b00e,53257),(0x300200100b011,53257),(0xd00900300201c,0),(0xd00900300101d,0),(0x901e003002001,53253),(0x1e00300200100e,53257),(0x1e003002001011,53257)]) (
  TL [(0x300200102600f,53257),(0x27009003002001,0),(0x28009003002001,0),(0x9003002001029,13)]))
noncomputable def s22_st6 (i : Nat) : List Nat := getW swAt (s22_stT6.get (0,0) i)
noncomputable def s22_hT6 : BTree (List Nat) := TN (TN (
  TL [[0x1002005006003004,1,0xfa901003e9904,0xfac43403ea909],[0x5003002001],[0x5003002001],[0x5003002001],[0x1002001004003005,40967,4108294],[40963,0xea681143a99284,0xea6ad1403eb805,0xea72d183a9c046,4110345],[0x1003002001006005,13,61442571],[0x7009005003,0xea688143a9da01,61446670]]) (
  TL [[83890179],[0x7006003002],[0x7003002,4100104],[12292],[33579013],[0x1004003009005001,7],[8193,4123136],[0x1005001002004003,0xa007006,4098053]])) (TN (
  TL [[0x1009005006003001,0x7004002,0xfb301003e9c01,0xfb442403eba05,4098836],[0x9001006005003,0xfae82803e9c07],[0x1005006003004001,9,0xea6a82803e9800],[0x6009005001,4116481],[0x5003002001],[0x1005004003001002,0x7009006,0xfb841c03ed104,0xfa4c443a9e910,4098836],[0x9001002005006,0xfa4c4c03ee10c],[0x9006005002001,0xfb843003ee403,4100883]]) (
  TL [[0x5003006004,4123136],[83890179],[20483],[0x1007002005004003,10]]))
noncomputable def s22_h6 (i : Nat) : List Nat := s22_hT6.get [] i
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 7 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_0 : sp s22_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_1 : sp s22_chk6 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_2 : sp s22_chk6 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_3 : sp s22_chk6 4 24 := span_ok (by decide +kernel)
theorem s22_C6 : sp s22_chk6 28 0 := (range_split s22_C6_0 (range_split s22_C6_1 (range_split s22_C6_2 s22_C6_3)))
theorem s22_I6 : LevelNF true s22_T 6 28 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
noncomputable def s22_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x900300200100a,13),(0x9003008002001,13),(0x900300200102a,13),(0x900300200100b,13),(0x901e003002001,13),(0x900300200100e,13),(0x9003002001011,13),(0x900300200102b,13)]) (
  TL [(0x9004003002001,13),(0x900300200100f,13),(0x900300200102c,13),(0x900302d002001,13),(0x6009003002001,13),(0x900300200102e,13)])
noncomputable def s22_st7 (i : Nat) : List Nat := getW swAt (s22_stT7.get (0,0) i)
noncomputable def s22_hT7 : BTree (List Nat) := TN (
  TL [[0x1002008001005003,0x6004007,0xfa400c03e8802,0xfa292403e9247,61442380],[0x1007005003002001,8,0xea6cc243a99909,0xea6ac283a9a10a,61455115],[0x1008009005003001,0x7002004],[0x100100700200b003,20486,0xea768103a9d3c1,0xea7e1283a9f289,0xea869283aa094a,61483850],[0x1004001007003002,0x8006005,0xea904181388886,0xea8411c3aa4c06,0xea9a91c3aa5947,0xeaa44303aa7b47,0xeaaac343aa9b0c],[0x100300d009006005,4100,0xea9a5183aa1846,0xeab2d183aaba46],[0x1004002009005001,3,0xea8a1183aadbc0,0xeab49183aa7946,61532998],[0x100600200e003005,28676]]) (
  TL [[0x1009004005003001,28674,20484226],[0x100200d003006005,67112967,0xfa40143ab03c1,0xea7a2283ab0a49],[0x1009002005003001,8,61544964],[0x10004001005003,61549067],[0x100600c005004003,0x7001002,0x4e2620c3a98840,20488327],[0x100400100d005003,24588,61555649]])
noncomputable def s22_h7 (i : Nat) : List Nat := s22_hT7.get [] i
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 28 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C7_0 : sp s22_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C7_1 : sp s22_chk7 6 8 := span_ok (by decide +kernel)
theorem s22_C7 : sp s22_chk7 14 0 := (range_split s22_C7_0 s22_C7_1)
theorem s22_I7 : LevelNF true s22_T 7 14 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
noncomputable def s22_stT8 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s22_st8 (i : Nat) : List Nat := getW swAt (s22_stT8.get (0,0) i)
noncomputable def s22_hT8 : BTree (List Nat) := 
  TL [[61448,0xea665003a98840,0xea6cd003a9aa40,0xea725043a9b841,0xea7cd043a9e241,0xea845083a9f842,0xea8cd083aa1a42,0xea825103aa0044,0xea8ad103aa2244,0xea745143a9c045,0xea7ad143a9da45,0xea9251c3aa3847,0xea98d1c3aa5a47]]
noncomputable def s22_h8 (i : Nat) : List Nat := s22_hT8.get [] i
noncomputable def s22_chk8 (j : Nat) : Bool := stOKF true s22_T s22_t 7 14 s22_st7 (s22_st8 j) (s22_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C8 : sp s22_chk8 1 0 := span_ok (by decide +kernel)
theorem s22_I8 : LevelNF true s22_T 8 1 s22_st8 := levelStepF s22_B s22_W s22_I7 s22_C8
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchF s22_B s22_I8 (by omega) (by decide +kernel)

def s24_T : Nat := 0xeee8e880eee8e880
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s24_B s17_B s17_L (by decide +kernel)
theorem s24_S1 : SliceN true s24_R s24_T (0xcccccccccccccccc,7,[0, 2, 3, 4]) := mkSlice (w:=2) s24_B s17_B s17_L (by decide +kernel)
theorem s24_S2 : SliceN true s24_R s24_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s24_B s12_B s12_L (by decide +kernel)
theorem s24_S3 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4]) := mkSlice (w:=0) s24_B s13_B s13_L (by decide +kernel)
theorem s24_S4 : SliceN true s24_R s24_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s24_B s12_B s12_L (by decide +kernel)
theorem s24_S5 : SliceN true s24_R s24_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S6 : SliceN true s24_R s24_T (0xaa00aa00aa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S7 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s24_B s2_B s2_L (by decide +kernel)
theorem s24_S8 : SliceN true s24_R s24_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s24_B s2_B s2_L (by decide +kernel)
theorem s24_S9 : SliceN true s24_R s24_T (0xf000f000f000f0,4,[0, 1, 4]) := mkSlice (w:=4) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S10 : SliceN true s24_R s24_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S11 : SliceN true s24_R s24_T (0xf0f00000f0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S12 : SliceN true s24_R s24_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S13 : SliceN true s24_R s24_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s24_B s13_B s13_L (by decide +kernel)
theorem s24_S14 : SliceN true s24_R s24_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s24_B s13_B s13_L (by decide +kernel)
theorem s24_S15 : SliceN true s24_R s24_T (0xc0c0c0c0c0c0c0c,4,[0, 3, 4]) := mkSlice (w:=2) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S16 : SliceN true s24_R s24_T (0x4444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S17 : SliceN true s24_R s24_T (0xf000f000f000f00,4,[0, 1, 4]) := mkSlice (w:=8) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S18 : SliceN true s24_R s24_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S19 : SliceN true s24_R s24_T (0xff000000ff0000,4,[0, 1, 2]) := mkSlice (w:=16) s24_B s7_B s7_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0xcccccccccccccccc,7,[0,2,3,4])
  | 2 => (0x5555555555555555,5,[1,2,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4])
  | 4 => (0x3333333333333333,5,[0,2,3,4])
  | 5 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 6 => (0xaa00aa00aa00aa,4,[1,2,4])
  | 7 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 8 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 9 => (0xf000f000f000f0,4,[0,1,4])
  | 10 => (0xf0f00000f0f0,4,[0,1,3])
  | 11 => (0xf0f00000f0f0000,4,[0,1,3])
  | 12 => (0xaaaa0000aaaa,4,[1,2,3])
  | 13 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | 14 => (0xffff0000ffff,7,[0,1,2,3])
  | 15 => (0xc0c0c0c0c0c0c0c,4,[0,3,4])
  | 16 => (0x4444444444444444,4,[2,3,4])
  | 17 => (0xf000f000f000f00,4,[0,1,4])
  | 18 => (0x2222222222222222,4,[2,3,4])
  | 19 => (0xff000000ff0000,4,[0,1,2])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 20, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
  · exact s24_S1
  · exact s24_S2
  · exact s24_S3
  · exact s24_S4
  · exact s24_S5
  · exact s24_S6
  · exact s24_S7
  · exact s24_S8
  · exact s24_S9
  · exact s24_S10
  · exact s24_S11
  · exact s24_S12
  · exact s24_S13
  · exact s24_S14
  · exact s24_S15
  · exact s24_S16
  · exact s24_S17
  · exact s24_S18
  · exact s24_S19
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,2),(1,0,3),(1,2,3)])]) (
  TL [(18,[]),(19,[]),(13,[(0,1,3),(3,4,0)]),(3,[(0,0,2),(0,1,2)]),(3,[(0,0,2)]),(1,[(1,1,3),(1,2,3)]),(1,[(1,1,2),(1,1,3),(1,2,3)])])) (
  TL [(3,[(0,0,1)]),(0,[(1,0,1),(2,4,3)]),(12,[]),(13,[]),(13,[(0,0,1)]),(14,[]),(14,[(0,0,1)]),(15,[])])) (TN (
  TL [(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,0,1)]),(11,[]),(0,[(1,0,3),(1,1,3)])]) (
  TL [(0,[(1,1,2)]),(3,[(0,0,1),(0,0,2),(0,1,2)]),(16,[]),(3,[(0,0,1),(0,0,2)]),(1,[(1,1,2)]),(17,[]),(0,[(1,1,3),(1,2,3)]),(0,[(1,1,2),(1,1,3),(1,2,3)])]))
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwT : BTree KwD := 
  TL [(13,3,9,7,5,11),(21,3,17,7,5,19),(19,12,18,13,17,14),(7,12,6,13,5,14),(13,17,9,21,5,25)]
noncomputable def s24_kwAt (i : Nat) : KwD := s24_kwT.get (0,0,0,0,0,0) i
noncomputable def s24_kcAt (_ : Nat) : List Nat := []
def s24_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [2]
  | 3 => [3,2]
  | 4 => [2,3]
  | 5 => [2,3,2]
  | 6 => [0]
  | 7 => [0,3]
  | 8 => [0,3,2]
  | 9 => [0,2,3]
  | _ => []
noncomputable def s24_t : FTabs := ⟨39, s24_cutAt, [(7,128),(13,8192),(11,2048),(14,16384),(19,524288),(21,2097152),(25,33554432),(22,4194304),(26,67108864)], 5, s24_kwAt, 0, s24_kcAt, 10, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 5 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s24_kcAt j).all (fun e => Nat.blt e 5)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 10 0 = true) i (Nat.zero_le i) hi⟩
def s24_st4 (_ : Nat) : List Nat := []
theorem s24_I4 : LevelNF true s24_T 4 0 s24_st4 := by intro j hj; omega
noncomputable def s24_stT5 : BTree (Nat × Nat) := 
  TL [(0x3002f003002001,49),(0x900303303200a,13),(0x3400600200100a,49)]
noncomputable def s24_st5 (i : Nat) : List Nat := getW swAt (s24_stT5.get (0,0) i)
noncomputable def s24_hT5 : BTree (List Nat) := 
  TL [[0x9008003],[0x1a00a006],[0x902000f00600c,0xfa500c03e8c02,4105220]]
noncomputable def s24_h5 (i : Nat) : List Nat := s24_hT5.get [] i
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 0 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C5 : sp s24_chk5 3 0 := span_ok (by decide +kernel)
theorem s24_I5 : LevelNF true s24_T 5 3 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
noncomputable def s24_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x9035003002001,53295),(0x900300200100a,213040),(0x300200100a036,53257),(0x9003002001037,13),(0x900300203200a,53254),(0x900300200100a,200756),(0x9003002001025,200717),(0x9003002001038,200717)]) (
  TL [(0x3002033001032,53257),(0x31034006002001,0),(0xd009003002039,0)])
noncomputable def s24_st6 (i : Nat) : List Nat := getW swAt (s24_stT6.get (0,0) i)
noncomputable def s24_hT6 : BTree (List Nat) := TN (
  TL [[0xb00900700a006,61448716],[0x100501000d00f003,6,61446658],[0x1200d00f006003],[0x1004009003001002,61453,0xfa203803e880d],[0x101b00101800b00a,28,61462797],[0x101f01e00600f00c,9,0xfa901403e9404,61483535],[0x100a02100b006003,12],[0x23001002021003]]) (
  TL [[0x24005018006003,61462791],[0x102702000400f00c,20,61483072],[0xd00b00a003]])
noncomputable def s24_h6 (i : Nat) : List Nat := s24_hT6.get [] i
noncomputable def s24_chk6 (j : Nat) : Bool := stOKF true s24_T s24_t 5 3 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C6_0 : sp s24_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C6_1 : sp s24_chk6 3 8 := span_ok (by decide +kernel)
theorem s24_C6 : sp s24_chk6 11 0 := (range_split s24_C6_0 s24_C6_1)
theorem s24_I6 : LevelNF true s24_T 6 11 s24_st6 := levelStepF s24_B s24_W s24_I5 s24_C6
noncomputable def s24_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x3500300200100a,53257),(0x9035003002001,13),(0x900300200103a,13),(0x900300200100a,53254),(0x9003002001025,13),(0x903b003002001,13),(0x900300200103c,13),(0x300200100e03d,53257)]) (
  TL [(0x300200103e03d,9),(0x900300200103d,53254),(0x9003002001032,53254),(0x9003002001032,13),(0x34009003002001,49),(0xd009003002001,63),(0x9003002001040,13)])
noncomputable def s24_st7 (i : Nat) : List Nat := getW swAt (s24_stT7.get (0,0) i)
noncomputable def s24_hT7 : BTree (List Nat) := TN (
  TL [[0x1001002006005003,0x100900e00d00c011,19,0xea647143a989c4,0xea807443a9f9d0,0xea8cb4803e89d2,0xea8ab4c03e91d3],[0x100c00500a003006,0xb00900200d],[0x100400a00f005003,36875],[0x100a018009011006,0x100b004019003015,0x200500100f00d,0xea7860c3a9f982,0xfa201003e9804,0xeab23243aa7c04,0x3af343aaf8cd,0xeac874c3ab39d1,0xfaa0500009814],[0x100100600a005003,0x100b00200401800d,0xc00f009,61565262],[0x100d00c00a003006,0x100b009002005],[0x100200f00900b003,67149829],[0x102100500300901b,0x100c01800201300d,0xf00600100b]]) (
  TL [[0x100201600101b00f,19],[0x100300900600f00d,0x100b00a004018013,0x1b021001,61582273],[0x100400900d00600a,0x102501b01901800b,12,0xeafef0403e98c1,0xeb022343aac8c6],[0x100600b00d00a003,0x1004005002009001,0x1b01900f],[0x102601f00400f00c,53268,0xeb168243ab1840],[0x100100300d00b00a,8197,0xeb2a41003ea800,61659400],[0x100300f00b00c00d,0xa002005001,4106245]])
noncomputable def s24_h7 (i : Nat) : List Nat := s24_hT7.get [] i
noncomputable def s24_chk7 (j : Nat) : Bool := stOKF true s24_T s24_t 6 11 s24_st6 (s24_st7 j) (s24_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C7_0 : sp s24_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C7_1 : sp s24_chk7 7 8 := span_ok (by decide +kernel)
theorem s24_C7 : sp s24_chk7 15 0 := (range_split s24_C7_0 s24_C7_1)
theorem s24_I7 : LevelNF true s24_T 7 15 s24_st7 := levelStepF s24_B s24_W s24_I6 s24_C7
noncomputable def s24_stT8 : BTree (Nat × Nat) := 
  TL [(0x900300200100a,13),(0x900300200103d,13),(0x6009003002001,13)]
noncomputable def s24_st8 (i : Nat) : List Nat := getW swAt (s24_stT8.get (0,0) i)
noncomputable def s24_hT8 : BTree (List Nat) := 
  TL [[0x1015011003002001,0x16014004017,0xea767083a98942,0xea6650c3aa4ac2,0xea8cb0c3a9e9c3,0xea7c7103a9a144,0xea9e5303aa2ac4,0xeaa65383aa814d],[0x100301601300f001,0x1400400202201b,0xeac2f043aa28c1,0xeadeb083ab19c2,0xeadab0c3ab29c3,0xeaee9283abca49,0xeb165303ac0a8b],[0x100b00c01d019004,0x100200100a01400d,22,0xeb2a10c3aa7840,0xeae0a0c3acf883,0xeb3611c3ac5a44,0xeaeaa1c3ad2887,0xeb5a72c3ac8a48,0xeb667383ad51cd,61729486]]
noncomputable def s24_h8 (i : Nat) : List Nat := s24_hT8.get [] i
noncomputable def s24_chk8 (j : Nat) : Bool := stOKF true s24_T s24_t 7 15 s24_st7 (s24_st8 j) (s24_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C8 : sp s24_chk8 3 0 := span_ok (by decide +kernel)
theorem s24_I8 : LevelNF true s24_T 8 3 s24_st8 := levelStepF s24_B s24_W s24_I7 s24_C8
noncomputable def s24_stT9 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s24_st9 (i : Nat) : List Nat := getW swAt (s24_stT9.get (0,0) i)
noncomputable def s24_hT9 : BTree (List Nat) := 
  TL [[0x16014004002001,0xea7e9043a98840,0xea7690c3a9e242,0xea849143aa2244,0xea8a51c3aa0a46,0xea925243aa3148]]
noncomputable def s24_h9 (i : Nat) : List Nat := s24_hT9.get [] i
noncomputable def s24_chk9 (j : Nat) : Bool := stOKF true s24_T s24_t 8 3 s24_st8 (s24_st9 j) (s24_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C9 : sp s24_chk9 1 0 := span_ok (by decide +kernel)
theorem s24_I9 : LevelNF true s24_T 9 1 s24_st9 := levelStepF s24_B s24_W s24_I8 s24_C9
theorem s24_L : LowN true s24_R s24_T 10 := lowSearchF s24_B s24_I9 (by omega) (by decide +kernel)

def s14_T : Nat := 0xe8a8e8a8e8a8e8a8
def s14_R : List Nat := [0, 1, 2, 3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s14_B s7_B s7_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 1, SliceN true s14_R s14_T (s14_zAt i) := by
  intro i hi; interval_cases i
  · exact s14_S0
noncomputable def s14_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s14_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s14_cT.get (0,[]) i
noncomputable def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
noncomputable def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s14_kcAt (_ : Nat) : List Nat := []
def s14_permAt (_ : Nat) : List Nat := []
noncomputable def s14_t : FTabs := ⟨1, s14_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s14_kwAt, 0, s14_kcAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s14_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st3 (_ : Nat) : List Nat := []
theorem s14_I3 : LevelNF true s14_T 3 0 s14_st3 := by intro j hj; omega
noncomputable def s14_stT4 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s14_st4 (i : Nat) : List Nat := getW swAt (s14_stT4.get (0,0) i)
noncomputable def s14_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s14_h4 (i : Nat) : List Nat := s14_hT4.get [] i
noncomputable def s14_chk4 (j : Nat) : Bool := stOKF true s14_T s14_t 3 0 s14_st3 (s14_st4 j) (s14_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_C4 : sp s14_chk4 1 0 := span_ok (by decide +kernel)
theorem s14_I4 : LevelNF true s14_T 4 1 s14_st4 := levelStepF s14_B s14_W s14_I3 s14_C4
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchF s14_B s14_I4 (by omega) (by decide +kernel)

def s27_T : Nat := 0xfeeaeee8feeaeee8
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (0x3333333333333333,6,[0, 2, 3, 4]) := mkSlice (w:=0) s27_B s19_B s19_L (by decide +kernel)
theorem s27_S1 : SliceN true s27_R s27_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s27_B s14_B s14_L (by decide +kernel)
theorem s27_S2 : SliceN true s27_R s27_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s27_B s10_B s10_L (by decide +kernel)
theorem s27_S3 : SliceN true s27_R s27_T (0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) s27_B s7_B s7_L (by decide +kernel)
theorem s27_S4 : SliceN true s27_R s27_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s27_B s10_B s10_L (by decide +kernel)
theorem s27_S5 : SliceN true s27_R s27_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s27_B s7_B s7_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[0,2,3,4])
  | 1 => (0x5555555555555555,5,[1,2,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf0f00000f0f,4,[0,1,3])
  | 4 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 5 => (0x5555000055550000,4,[1,2,3])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 6, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
  · exact s27_S1
  · exact s27_S2
  · exact s27_S3
  · exact s27_S4
  · exact s27_S5
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,1,2)])]
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
noncomputable def s27_kwT : BTree KwD := 
  TL [(5,24,4,25,1,28),(28,1,24,5,20,9)]
noncomputable def s27_kwAt (i : Nat) : KwD := s27_kwT.get (0,0,0,0,0,0) i
noncomputable def s27_kcAt (_ : Nat) : List Nat := []
def s27_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s27_t : FTabs := ⟨8, s27_cutAt, [(3,8),(5,32),(28,0x10000000),(17,131072),(9,512),(6,64),(10,1024),(22,4194304),(21,2097152),(26,67108864),(13,8192)], 2, s27_kwAt, 0, s27_kcAt, 2, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s27_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s27_st4 (_ : Nat) : List Nat := []
theorem s27_I4 : LevelNF true s27_T 4 0 s27_st4 := by intro j hj; omega
noncomputable def s27_stT5 : BTree (Nat × Nat) := 
  TL [(0x6007003002001,13)]
noncomputable def s27_st5 (i : Nat) : List Nat := getW swAt (s27_stT5.get (0,0) i)
noncomputable def s27_hT5 : BTree (List Nat) := 
  TL [[83894276]]
noncomputable def s27_h5 (i : Nat) : List Nat := s27_hT5.get [] i
noncomputable def s27_chk5 (j : Nat) : Bool := stOKF true s27_T s27_t 4 0 s27_st4 (s27_st5 j) (s27_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C5 : sp s27_chk5 1 0 := span_ok (by decide +kernel)
theorem s27_I5 : LevelNF true s27_T 5 1 s27_st5 := levelStepF s27_B s27_W s27_I4 s27_C5
noncomputable def s27_stT6 : BTree (Nat × Nat) := 
  TL [(0x901e003002001,13),(0x6009003002001,13)]
noncomputable def s27_st6 (i : Nat) : List Nat := getW swAt (s27_stT6.get (0,0) i)
noncomputable def s27_hT6 : BTree (List Nat) := 
  TL [[0x1001005004002003,28678,0xfa20303a991ca],[0x1002005006008004,1,0xea626083a99181,0xfa4e0c03e8983]]
noncomputable def s27_h6 (i : Nat) : List Nat := s27_hT6.get [] i
noncomputable def s27_chk6 (j : Nat) : Bool := stOKF true s27_T s27_t 5 1 s27_st5 (s27_st6 j) (s27_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6 : sp s27_chk6 2 0 := span_ok (by decide +kernel)
theorem s27_I6 : LevelNF true s27_T 6 2 s27_st6 := levelStepF s27_B s27_W s27_I5 s27_C6
noncomputable def s27_stT7 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s27_st7 (i : Nat) : List Nat := getW swAt (s27_stT7.get (0,0) i)
noncomputable def s27_hT7 : BTree (List Nat) := 
  TL [[0x1007006004002001,5,0xea645083a98941,61446471]]
noncomputable def s27_h7 (i : Nat) : List Nat := s27_hT7.get [] i
noncomputable def s27_chk7 (j : Nat) : Bool := stOKF true s27_T s27_t 6 2 s27_st6 (s27_st7 j) (s27_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7 : sp s27_chk7 1 0 := span_ok (by decide +kernel)
theorem s27_I7 : LevelNF true s27_T 7 1 s27_st7 := levelStepF s27_B s27_W s27_I6 s27_C7
theorem s27_L : LowN true s27_R s27_T 8 := lowSearchF s27_B s27_I7 (by omega) (by decide +kernel)

def s26_T : Nat := 0xfeeafeeafeeafeea
def s26_R : List Nat := [0, 1, 2, 3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s26_B s7_B s7_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 1, SliceN true s26_R s26_T (s26_zAt i) := by
  intro i hi; interval_cases i
  · exact s26_S0
noncomputable def s26_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s26_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s26_cT.get (0,[]) i
noncomputable def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
noncomputable def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s26_kcAt (_ : Nat) : List Nat := []
def s26_permAt (_ : Nat) : List Nat := []
noncomputable def s26_t : FTabs := ⟨1, s26_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s26_kwAt, 0, s26_kcAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s26_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st3 (_ : Nat) : List Nat := []
theorem s26_I3 : LevelNF true s26_T 3 0 s26_st3 := by intro j hj; omega
noncomputable def s26_stT4 : BTree (Nat × Nat) := 
  TL [(0x9003002001,0)]
noncomputable def s26_st4 (i : Nat) : List Nat := getW swAt (s26_stT4.get (0,0) i)
noncomputable def s26_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s26_h4 (i : Nat) : List Nat := s26_hT4.get [] i
noncomputable def s26_chk4 (j : Nat) : Bool := stOKF true s26_T s26_t 3 0 s26_st3 (s26_st4 j) (s26_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_C4 : sp s26_chk4 1 0 := span_ok (by decide +kernel)
theorem s26_I4 : LevelNF true s26_T 4 1 s26_st4 := levelStepF s26_B s26_W s26_I3 s26_C4
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchF s26_B s26_I4 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfeeaeee8fee0e880
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,9,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,8,[2, 3, 5, 1, 4]) := mkSlice (w:=1) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xcccccccccccccccc,8,[2, 3, 0, 5, 4]) := mkSlice (w:=2) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,9,[0, 3, 1, 5, 4]) := mkSlice (w:=0) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xff00ff00ff00ff,9,[0, 2, 1, 5, 4]) := mkSlice (w:=0) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xffff0000ffff,10,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xaaaa0000aaaa,7,[1, 2, 3, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xffffffff,10,[2, 3, 0, 1, 4]) := mkSlice (w:=0) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,5,[3, 5, 1, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xc0c0c0c0c0c0c0c,5,[3, 0, 5, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xaaaaaaaa,5,[2, 3, 1, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0x202020202020202,4,[3, 4, 5]) := mkSlice (w:=1) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xffff000000000000,5,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0xf0f0f0f0,7,[0, 1, 3, 4]) := mkSlice (w:=4) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0xcccc0000cccc,7,[0, 2, 3, 5]) := mkSlice (w:=2) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0x444400004444,4,[2, 3, 5]) := mkSlice (w:=2) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xf0f00000f0f,7,[0, 1, 3, 5]) := mkSlice (w:=0) s0_B s13_B s13_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,9,[0,2,3,4,5])
  | 1 => (0x5555555555555555,8,[1,2,3,4,5])
  | 2 => (0xaaaaaaaaaaaaaaaa,8,[2,3,5,1,4])
  | 3 => (0xcccccccccccccccc,8,[2,3,0,5,4])
  | 4 => (0xf0f0f0f0f0f0f0f,9,[0,3,1,5,4])
  | 5 => (0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5])
  | 6 => (0xff00ff00ff00ff,9,[0,2,1,5,4])
  | 7 => (0xff00ff00ff00ff00,8,[0,1,2,4,5])
  | 8 => (0xffff0000ffff,10,[0,1,2,3,5])
  | 9 => (0xaaaa0000aaaa,7,[1,2,3,5])
  | 10 => (0xffffffff,10,[2,3,0,1,4])
  | 11 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 12 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 13 => (0xa0a0a0a0a0a0a0a,5,[3,5,1,4])
  | 14 => (0x50505050,4,[1,3,4])
  | 15 => (0xc0c0c0c0c0c0c0c,5,[3,0,5,4])
  | 16 => (0xff00ff00000000,5,[0,1,2,4])
  | 17 => (0xaaaaaaaa,5,[2,3,1,4])
  | 18 => (0x55555555,7,[1,2,3,4])
  | 19 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 20 => (0x202020202020202,4,[3,4,5])
  | 21 => (0xaa000000aa,4,[1,2,5])
  | 22 => (0xffff000000000000,5,[0,1,2,3])
  | 23 => (0x3030303030303030,5,[0,3,4,5])
  | 24 => (0xf0f0f0f0,7,[0,1,3,4])
  | 25 => (0x2222222222222222,7,[2,3,4,5])
  | 26 => (0x5500550055005500,5,[1,2,4,5])
  | 27 => (0x55550000,4,[1,2,3])
  | 28 => (0xcccc0000cccc,7,[0,2,3,5])
  | 29 => (0x444400004444,4,[2,3,5])
  | 30 => (0xf0f00000f0f,7,[0,1,3,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 31, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
  · exact s0_S23
  · exact s0_S24
  · exact s0_S25
  · exact s0_S26
  · exact s0_S27
  · exact s0_S28
  · exact s0_S29
  · exact s0_S30
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(6,[(1,0,2)]),(10,[(1,2,3)]),(25,[]),(4,[(2,0,2)]),(25,[(1,0,1)]),(26,[]),(27,[]),(6,[(2,0,2)])])) (TN (
  TL [(15,[]),(16,[]),(17,[]),(11,[(1,2,3)]),(18,[]),(19,[]),(20,[]),(21,[])]) (
  TL [(8,[(1,2,3)])]))) (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[]),(4,[(1,0,2),(2,5,3)]),(12,[]),(13,[]),(14,[])]) (
  TL [(28,[]),(24,[]),(8,[(2,0,3)]),(29,[]),(4,[(2,0,1)]),(6,[(1,1,2)]),(0,[(1,1,2)]),(30,[])])) (
  TL [(22,[]),(9,[(1,1,2)]),(6,[(1,0,2),(2,5,3)]),(4,[(1,0,2)]),(23,[]),(5,[(1,0,1)]),(24,[(1,0,1)]),(4,[(1,0,2),(0,5,1)])]))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s0_kcAt (_ : Nat) : List Nat := []
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s0_t : FTabs := ⟨49, s0_cutAt, [(7,128),(11,2048),(35,0x800000000),(21,2097152),(13,8192),(14,16384),(22,4194304),(37,0x2000000000),(25,33554432),(28,0x10000000),(49,0x2000000000000),(38,0x4000000000),(41,0x20000000000),(26,67108864),(60,0x1000000000000000),(42,0x40000000000),(51,0x8000000000000),(54,0x40000000000000)], 0, s0_kwAt, 0, s0_kcAt, 2, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s0_st7 (_ : Nat) : List Nat := []
theorem s0_I7 : LevelNF true s0_T 7 0 s0_st7 := by intro j hj; omega
noncomputable def s0_stT8 : BTree (Nat × Nat) := 
  TL [(0x9003002001041,53254),(0x9003042002001,274445),(0x9044003002001,274445)]
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := 
  TL [[0x100f01200e00d010,0x1013018017014011,0x19004016003015,53844],[0x101701a01600f010,0x2001f018011],[0x100402600101700f,0x100b00c009019002,44]]
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 0 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8 : sp s0_chk8 3 0 := span_ok (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 3 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := 
  TL [(0x9003002001041,13),(0x9003008002001,0x4300d006),(0x900300200102a,0x4300d006),(0x400300200100f,0x4300d009)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := 
  TL [[0x100d00c00a004003,27,61442380],[0x101600f00d01a010,0x101e01f018011017,0x600400300201d,0x10038000380e,0xea62c443a9990f,0x26068000e112],[0x100801a011016010,0x1025023006002007,0x2401700400101d,0x143640013017,80601],[0x102c017004016010,0x1008007002001023,159754,61453315]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 3 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9 : sp s0_chk9 4 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 4 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x9003008002001,274445),(0x900300200102a,274445),(0x901e003002001,274445),(0x900300200100f,274445),(0x9004003002001,274445),(0x6009003002001,274445)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[0x101500a002001003,0x1007006005004022,0x1c00c00b009008,0xea6653c3a98b0e,68431],[0x102901500a001002,0x1023007008005006,0x2802400b00c,61450575],[0x102300a005002003,0x1008007004001015,0x2a00c00b009],[0x101500a02b007002,0x1003005006001004,0x2d02300b00c,61454667],[0x101f029005004001,0x102e00300202a023,0xc00b009008007,61454915],[0x101f031007006005,0x103000300202f02a,0xc00b009004001,0xea6a9003a99940]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 4 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10 : sp s0_chk10 6 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 6 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_stT11 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,67)]
noncomputable def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
noncomputable def s0_hT11 : BTree (List Nat) := 
  TL [[0xb009007005001,0xea669003a98940,0xea709043a9a941,0xea6e9083a9b142,0xea745183a9c945,61462857]]
noncomputable def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 6 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C11 : sp s0_chk11 1 0 := span_ok (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def s46_T : Nat := 0xeaa8e880eaa8e880
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 9 := lower_down s18_L

def s29_T : Nat := 0xe8a8e880e8a8e880
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_L : LowN false s29_R s29_T 8 := lower_down s1_L

def s48_T : Nat := 0xfeeefee8feeefee8
def s48_R : List Nat := [0, 1, 2, 3, 4]
def s48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 8 := lower_down s20_L

def s45_T : Nat := 0xfee8fee8fee8fee8
def s45_R : List Nat := [0, 1, 2, 3]
def s45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_L : LowN false s45_R s45_T 7 := lower_down s17_L

def s50_T : Nat := 0xeac8e880eac8e880
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 9 := lower_down s22_L

def s52_T : Nat := 0xeee8e880eee8e880
def s52_R : List Nat := [0, 1, 2, 3, 4]
def s52_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_L : LowN false s52_R s52_T 10 := lower_down s24_L

def s41_T : Nat := 0xe880e880e880e880
def s41_R : List Nat := [0, 1, 2, 3]
def s41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_L : LowN false s41_R s41_T 7 := lower_down s13_L

def s40_T : Nat := 0xa880a880a880a880
def s40_R : List Nat := [0, 1, 2, 3]
def s40_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_L : LowN false s40_R s40_T 5 := lower_down s12_L

def s35_T : Nat := 0xe8e8e8e8e8e8e8e8
def s35_R : List Nat := [0, 1, 2]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_L : LowN false s35_R s35_T 4 := lower_down s7_L

def s25_T : Nat := 0xfeeafce8feeafce8
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0x555500005555,4,[1, 2, 3]) := mkSlice (w:=0) s25_B s7_B s7_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0x3333333333333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) s25_B s23_B s23_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s25_B s26_B s26_L (by decide +kernel)
theorem s25_S4 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s23_B s23_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x555500005555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3,4])
  | 2 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 4 => (0xf0f0f0f0f0f0f0f,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 5, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
  · exact s25_S4
noncomputable def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
noncomputable def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwT : BTree KwD := 
  TL [(6,0,4,10,2,12)]
noncomputable def s25_kwAt (i : Nat) : KwD := s25_kwT.get (0,0,0,0,0,0) i
noncomputable def s25_kcAt (_ : Nat) : List Nat := []
def s25_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s25_t : FTabs := ⟨5, s25_cutAt, [(3,8),(5,32),(10,1024),(17,131072),(6,64),(12,4096),(22,4194304),(25,33554432),(26,67108864)], 1, s25_kwAt, 0, s25_kcAt, 1, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 1 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s25_kcAt j).all (fun e => Nat.blt e 1)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s25_st4 (_ : Nat) : List Nat := []
theorem s25_I4 : LevelNF true s25_T 4 0 s25_st4 := by intro j hj; omega
noncomputable def s25_stT5 : BTree (Nat × Nat) := 
  TL [(0x9004003002001,13)]
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := 
  TL [[0x1004003002,4098828]]
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 0 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C5 : sp s25_chk5 1 0 := span_ok (by decide +kernel)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_stT6 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,0)]
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
noncomputable def s25_hT6 : BTree (List Nat) := 
  TL [[0x5004003002001,61442372]]
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 1 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C6 : sp s25_chk6 1 0 := span_ok (by decide +kernel)
theorem s25_I6 : LevelNF true s25_T 6 1 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchF s25_B s25_I6 (by omega) (by decide +kernel)

def s53_T : Nat := 0xfeeafce8feeafce8
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 7 := lower_down s25_L

def s47_T : Nat := 0xeaa8eaa8eaa8eaa8
def s47_R : List Nat := [0, 1, 2, 3]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 6 := lower_down s19_L

def s54_T : Nat := 0xfeeafeeafeeafeea
def s54_R : List Nat := [0, 1, 2, 3]
def s54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 5 := lower_down s26_L

def s38_T : Nat := 0xeae8eae8eae8eae8
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s10_L

def s51_T : Nat := 0xeac8eac8eac8eac8
def s51_R : List Nat := [0, 1, 2, 3]
def s51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_L : LowN false s51_R s51_T 4 := lower_down s23_L

def s55_T : Nat := 0xfeeaeee8feeaeee8
def s55_R : List Nat := [0, 1, 2, 3, 4]
def s55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
theorem s55_L : LowN false s55_R s55_T 8 := lower_down s27_L

def s30_T : Nat := 0xeee8eee8eee8eee8
def s30_R : List Nat := [0, 1, 2, 3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_L : LowN false s30_R s30_T 5 := lower_down s2_L

def s43_T : Nat := 0xfefefee8fefefee8
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_L : LowN false s43_R s43_T 8 := lower_down s15_L

def s28_T : Nat := 0xfeeaeee8fee0e880
def s28_R : List Nat := [0, 1, 2, 3, 4, 5]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN false s28_R s28_T (0x3333333333333333,9,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s28_B s46_B s46_L (by decide +kernel)
theorem s28_S1 : SliceN false s28_R s28_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s28_B s29_B s29_L (by decide +kernel)
theorem s28_S2 : SliceN false s28_R s28_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s28_B s48_B s48_L (by decide +kernel)
theorem s28_S3 : SliceN false s28_R s28_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S4 : SliceN false s28_R s28_T (0xff00ff00ff00ff,9,[0, 2, 1, 5, 4]) := mkSlice (w:=0) s28_B s50_B s50_L (by decide +kernel)
theorem s28_S5 : SliceN false s28_R s28_T (0xffff0000ffff,10,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s28_B s52_B s52_L (by decide +kernel)
theorem s28_S6 : SliceN false s28_R s28_T (0xffffffff,10,[2, 3, 0, 1, 4]) := mkSlice (w:=0) s28_B s52_B s52_L (by decide +kernel)
theorem s28_S7 : SliceN false s28_R s28_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S8 : SliceN false s28_R s28_T (0xf0f0f0f0,7,[0, 1, 3, 4]) := mkSlice (w:=4) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S9 : SliceN false s28_R s28_T (0xaaaa0000aaaa,7,[1, 2, 3, 5]) := mkSlice (w:=1) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S10 : SliceN false s28_R s28_T (0x303030303030303,5,[0, 3, 4, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S11 : SliceN false s28_R s28_T (0x202020202020202,4,[3, 4, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S12 : SliceN false s28_R s28_T (0xa0a00000a0a,4,[1, 3, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S13 : SliceN false s28_R s28_T (0x33003300330033,5,[0, 2, 4, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S14 : SliceN false s28_R s28_T (0xcccc0000cccc,7,[0, 2, 3, 5]) := mkSlice (w:=2) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S15 : SliceN false s28_R s28_T (0xc0c00000c0c,4,[0, 3, 5]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S16 : SliceN false s28_R s28_T (0xf0f00000f0f,7,[0, 1, 3, 5]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S17 : SliceN false s28_R s28_T (0xffff0000ffff0000,7,[0, 2, 3, 1, 5]) := mkSlice (w:=16) s28_B s53_B s53_L (by decide +kernel)
theorem s28_S18 : SliceN false s28_R s28_T (0x3333333300000000,6,[0, 2, 3, 4]) := mkSlice (w:=32) s28_B s47_B s47_L (by decide +kernel)
theorem s28_S19 : SliceN false s28_R s28_T (0xffff000000000000,5,[0, 1, 2, 3]) := mkSlice (w:=48) s28_B s54_B s54_L (by decide +kernel)
theorem s28_S20 : SliceN false s28_R s28_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S21 : SliceN false s28_R s28_T (0x5050505050505050,5,[1, 3, 4, 5]) := mkSlice (w:=4) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S22 : SliceN false s28_R s28_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S23 : SliceN false s28_R s28_T (0xf0f00000f0f0000,4,[0, 3, 1, 5]) := mkSlice (w:=16) s28_B s51_B s51_L (by decide +kernel)
theorem s28_S24 : SliceN false s28_R s28_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S25 : SliceN false s28_R s28_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S26 : SliceN false s28_R s28_T (0x555500005555,5,[1, 2, 3, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S27 : SliceN false s28_R s28_T (0x30303030,4,[0, 3, 4]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S28 : SliceN false s28_R s28_T (0x55005500,4,[1, 2, 4]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S29 : SliceN false s28_R s28_T (43690,4,[1, 2, 3]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S30 : SliceN false s28_R s28_T (65535,7,[0, 1, 2, 3]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S31 : SliceN false s28_R s28_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s28_B s55_B s55_L (by decide +kernel)
theorem s28_S32 : SliceN false s28_R s28_T (0xffff0000,5,[2, 3, 0, 1]) := mkSlice (w:=16) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S33 : SliceN false s28_R s28_T (0xf0f0f0f0f0f0f0f,9,[0, 3, 1, 5, 4]) := mkSlice (w:=0) s28_B s50_B s50_L (by decide +kernel)
theorem s28_S34 : SliceN false s28_R s28_T (0xf000f000f000f0,5,[0, 1, 4, 5]) := mkSlice (w:=4) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S35 : SliceN false s28_R s28_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s28_B s48_B s48_L (by decide +kernel)
theorem s28_S36 : SliceN false s28_R s28_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S37 : SliceN false s28_R s28_T (0x3333000033330000,5,[0, 2, 3, 5]) := mkSlice (w:=16) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S38 : SliceN false s28_R s28_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S39 : SliceN false s28_R s28_T (0x22002200220022,4,[2, 4, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S40 : SliceN false s28_R s28_T (0x444400004444,4,[2, 3, 5]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S41 : SliceN false s28_R s28_T (0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) s28_B s51_B s51_L (by decide +kernel)
theorem s28_S42 : SliceN false s28_R s28_T (0x333300003333,5,[0, 2, 3, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S43 : SliceN false s28_R s28_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S44 : SliceN false s28_R s28_T (0xff00ff00,7,[0, 1, 2, 4]) := mkSlice (w:=8) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S45 : SliceN false s28_R s28_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S46 : SliceN false s28_R s28_T (61680,4,[0, 1, 3]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S47 : SliceN false s28_R s28_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S48 : SliceN false s28_R s28_T (0xcccccccccccccccc,8,[2, 3, 0, 5, 4]) := mkSlice (w:=2) s28_B s48_B s48_L (by decide +kernel)
theorem s28_S49 : SliceN false s28_R s28_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S50 : SliceN false s28_R s28_T (0xaaaaaaaaaaaaaaaa,8,[2, 3, 5, 1, 4]) := mkSlice (w:=1) s28_B s43_B s43_L (by decide +kernel)
theorem s28_S51 : SliceN false s28_R s28_T (0xf0000000f00,4,[0, 1, 5]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S52 : SliceN false s28_R s28_T (16711935,5,[2, 0, 1, 4]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S53 : SliceN false s28_R s28_T (15728880,4,[0, 1, 4]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S54 : SliceN false s28_R s28_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S55 : SliceN false s28_R s28_T (0xf0f0f0f,5,[3, 0, 1, 4]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S56 : SliceN false s28_R s28_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S57 : SliceN false s28_R s28_T (0x222200002222,4,[2, 3, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S58 : SliceN false s28_R s28_T (0x33333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S59 : SliceN false s28_R s28_T (52428,4,[0, 2, 3]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S60 : SliceN false s28_R s28_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S61 : SliceN false s28_R s28_T (0x33003300,4,[0, 2, 4]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S62 : SliceN false s28_R s28_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S63 : SliceN false s28_R s28_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S64 : SliceN false s28_R s28_T (0xf0f00000000,4,[0, 1, 3]) := mkSlice (w:=32) s28_B s35_B s35_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,9,[0,2,3,4,5])
  | 1 => (0x5555555555555555,8,[1,2,3,4,5])
  | 2 => (0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5])
  | 3 => (0x2222222222222222,7,[2,3,4,5])
  | 4 => (0xff00ff00ff00ff,9,[0,2,1,5,4])
  | 5 => (0xffff0000ffff,10,[0,1,2,3,5])
  | 6 => (0xffffffff,10,[2,3,0,1,4])
  | 7 => (0x55555555,7,[1,2,3,4])
  | 8 => (0xf0f0f0f0,7,[0,1,3,4])
  | 9 => (0xaaaa0000aaaa,7,[1,2,3,5])
  | 10 => (0x303030303030303,5,[0,3,4,5])
  | 11 => (0x202020202020202,4,[3,4,5])
  | 12 => (0xa0a00000a0a,4,[1,3,5])
  | 13 => (0x33003300330033,5,[0,2,4,5])
  | 14 => (0xcccc0000cccc,7,[0,2,3,5])
  | 15 => (0xc0c00000c0c,4,[0,3,5])
  | 16 => (0xf0f00000f0f,7,[0,1,3,5])
  | 17 => (0xffff0000ffff0000,7,[0,2,3,1,5])
  | 18 => (0x3333333300000000,6,[0,2,3,4])
  | 19 => (0xffff000000000000,5,[0,1,2,3])
  | 20 => (0xff000000ff,7,[0,1,2,5])
  | 21 => (0x5050505050505050,5,[1,3,4,5])
  | 22 => (0x50505050,4,[1,3,4])
  | 23 => (0xf0f00000f0f0000,4,[0,3,1,5])
  | 24 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 25 => (0x5500550055005500,5,[1,2,4,5])
  | 26 => (0x555500005555,5,[1,2,3,5])
  | 27 => (0x30303030,4,[0,3,4])
  | 28 => (0x55005500,4,[1,2,4])
  | 29 => (43690,4,[1,2,3])
  | 30 => (65535,7,[0,1,2,3])
  | 31 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 32 => (0xffff0000,5,[2,3,0,1])
  | 33 => (0xf0f0f0f0f0f0f0f,9,[0,3,1,5,4])
  | 34 => (0xf000f000f000f0,5,[0,1,4,5])
  | 35 => (0xff00ff00ff00ff00,8,[0,1,2,4,5])
  | 36 => (0x55550000,4,[1,2,3])
  | 37 => (0x3333000033330000,5,[0,2,3,5])
  | 38 => (0x5555000000000000,4,[1,2,3])
  | 39 => (0x22002200220022,4,[2,4,5])
  | 40 => (0x444400004444,4,[2,3,5])
  | 41 => (0xff000000ff0000,4,[0,2,1,5])
  | 42 => (0x333300003333,5,[0,2,3,5])
  | 43 => (0x44444444,4,[2,3,4])
  | 44 => (0xff00ff00,7,[0,1,2,4])
  | 45 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 46 => (61680,4,[0,1,3])
  | 47 => (0xaa000000aa,4,[1,2,5])
  | 48 => (0xcccccccccccccccc,8,[2,3,0,5,4])
  | 49 => (0xff00ff00000000,5,[0,1,2,4])
  | 50 => (0xaaaaaaaaaaaaaaaa,8,[2,3,5,1,4])
  | 51 => (0xf0000000f00,4,[0,1,5])
  | 52 => (16711935,5,[2,0,1,4])
  | 53 => (15728880,4,[0,1,4])
  | 54 => (0xffff00000000,5,[0,1,2,3])
  | 55 => (0xf0f0f0f,5,[3,0,1,4])
  | 56 => (0xf000f00,4,[0,1,4])
  | 57 => (0x222200002222,4,[2,3,5])
  | 58 => (0x33333333,7,[0,2,3,4])
  | 59 => (52428,4,[0,2,3])
  | 60 => (0xcc000000cc,4,[0,2,5])
  | 61 => (0x33003300,4,[0,2,4])
  | 62 => (0xf0000000f0,4,[0,1,5])
  | 63 => (0x22222222,4,[2,3,4])
  | 64 => (0xf0f00000000,4,[0,1,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 65, SliceN false s28_R s28_T (s28_zAt i) := by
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
  · exact s28_S11
  · exact s28_S12
  · exact s28_S13
  · exact s28_S14
  · exact s28_S15
  · exact s28_S16
  · exact s28_S17
  · exact s28_S18
  · exact s28_S19
  · exact s28_S20
  · exact s28_S21
  · exact s28_S22
  · exact s28_S23
  · exact s28_S24
  · exact s28_S25
  · exact s28_S26
  · exact s28_S27
  · exact s28_S28
  · exact s28_S29
  · exact s28_S30
  · exact s28_S31
  · exact s28_S32
  · exact s28_S33
  · exact s28_S34
  · exact s28_S35
  · exact s28_S36
  · exact s28_S37
  · exact s28_S38
  · exact s28_S39
  · exact s28_S40
  · exact s28_S41
  · exact s28_S42
  · exact s28_S43
  · exact s28_S44
  · exact s28_S45
  · exact s28_S46
  · exact s28_S47
  · exact s28_S48
  · exact s28_S49
  · exact s28_S50
  · exact s28_S51
  · exact s28_S52
  · exact s28_S53
  · exact s28_S54
  · exact s28_S55
  · exact s28_S56
  · exact s28_S57
  · exact s28_S58
  · exact s28_S59
  · exact s28_S60
  · exact s28_S61
  · exact s28_S62
  · exact s28_S63
  · exact s28_S64
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(0,0,1),(1,5,2)])]) (
  TL [(35,[(1,1,3)]),(44,[(1,1,3)]),(58,[(0,0,1)]),(20,[(0,0,2)]),(33,[(1,1,3)]),(14,[(1,2,3)]),(2,[(1,1,2)]),(14,[(1,0,1)])])) (TN (
  TL [(0,[(1,1,3)]),(33,[(0,0,2),(1,5,4),(0,6,3)]),(5,[(0,0,1),(1,5,4)]),(33,[(0,0,2)]),(4,[(0,0,2)]),(18,[(0,1,2)]),(44,[]),(33,[(0,0,1)])]) (
  TL [(6,[(0,0,1),(1,5,4)]),(16,[(0,1,3)]),(33,[(0,0,1),(1,2,5)]),(5,[(1,2,3),(1,5,4)]),(5,[(1,3,4)]),(33,[(0,0,3)]),(5,[(1,2,4),(1,3,4)])]))) (TN (TN (
  TL [(3,[(1,0,1)]),(5,[(1,2,3),(0,0,1)]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[(0,0,1)])]) (
  TL [(33,[(1,2,3)]),(6,[(0,0,1),(1,2,4)]),(5,[(1,2,3)]),(35,[(1,0,3)]),(5,[(1,2,3),(0,0,5)]),(6,[(1,2,4),(0,0,5)]),(3,[(1,0,3)]),(5,[(1,2,4)])])) (
  TL [(50,[(1,1,2)]),(48,[(1,1,3)]),(33,[(1,0,2),(1,1,3)]),(35,[(1,0,1)]),(51,[]),(52,[]),(33,[(1,0,2),(1,1,3),(0,5,6)]),(9,[(1,2,3)])]))) (TN (TN (TN (
  TL [(14,[]),(15,[]),(0,[(0,1,2)]),(16,[(0,0,1)]),(17,[]),(18,[]),(19,[]),(20,[(0,0,1)])]) (
  TL [(61,[]),(62,[]),(0,[(1,2,3)]),(4,[(1,0,1),(0,5,3)]),(31,[(1,0,2)]),(3,[(1,2,3)]),(6,[(1,2,4)]),(2,[(1,0,3)])])) (
  TL [(48,[(1,0,1)]),(35,[(1,0,1),(1,1,3)]),(14,[(1,1,2)]),(44,[(1,0,1),(1,1,3)]),(6,[(1,2,3),(1,3,4)]),(48,[(1,0,3)]),(9,[(1,1,3)]),(30,[])])) (TN (TN (
  TL [(35,[]),(33,[(0,0,2),(1,5,4)]),(31,[]),(36,[]),(37,[]),(38,[]),(3,[(1,0,2)]),(39,[])]) (
  TL [(8,[(1,2,3)]),(48,[(1,0,2),(1,1,2)]),(64,[]),(6,[(1,3,4)]),(6,[(0,0,1),(1,3,4)]),(16,[(0,1,2),(0,0,2)]),(5,[(1,2,3),(0,5,1)]),(6,[(1,3,4),(0,0,5)])])) (
  TL [(20,[]),(16,[]),(4,[(1,1,3)]),(55,[]),(7,[(0,0,1)]),(56,[]),(4,[(1,1,3),(1,0,2)]),(9,[(1,1,3),(1,2,3)])])))) (TN (TN (TN (TN (
  TL [(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(1,[(0,1,2)])]) (
  TL [(8,[(1,1,2)]),(35,[(1,0,2)]),(3,[(1,1,2)]),(59,[]),(4,[(1,0,1)]),(4,[(1,2,3)]),(58,[]),(60,[])])) (
  TL [(4,[(0,0,1)]),(33,[(1,0,2)]),(6,[(1,2,3)]),(45,[]),(8,[(1,0,1),(1,1,3)]),(46,[]),(30,[(0,2,3)]),(47,[])])) (TN (TN (
  TL [(17,[(1,1,2)]),(31,[(1,2,3)]),(5,[(0,0,1)]),(4,[(0,0,2),(1,5,4)]),(32,[]),(33,[]),(5,[(0,0,1),(1,2,4)]),(34,[])]) (
  TL [(5,[(1,2,4),(0,5,0)]),(4,[(1,0,3)]),(9,[(1,0,1)]),(14,[(1,0,3)]),(33,[(1,0,3)]),(20,[(0,1,2)]),(1,[(0,0,2)]),(35,[(1,1,2)])])) (
  TL [(6,[(1,2,3),(1,5,4)]),(53,[]),(6,[(1,2,3),(0,0,1)]),(6,[(0,0,1)]),(33,[(1,0,2),(0,5,1),(1,6,3)]),(54,[]),(44,[(1,0,1)]),(9,[(1,1,2),(1,4,3)])]))) (TN (TN (TN (
  TL [(21,[]),(0,[(0,1,2),(1,1,2)]),(22,[]),(23,[]),(24,[]),(7,[(0,1,2)]),(0,[(1,1,2)]),(9,[(1,1,2)])]) (
  TL [(8,[(1,0,3)]),(4,[(1,1,2)]),(3,[(1,1,3)]),(8,[(1,0,3),(1,1,3)]),(6,[(0,0,1),(1,2,4),(1,3,4)]),(35,[(1,0,3),(1,1,3)]),(6,[(1,2,4),(1,3,4)]),(63,[])])) (
  TL [(2,[(1,0,1)]),(8,[(1,0,1)]),(33,[(1,0,2),(0,5,1)]),(4,[(1,0,2)]),(49,[]),(6,[(1,2,3),(0,5,0)]),(4,[(1,0,2),(0,5,1)]),(33,[(1,0,2),(0,5,3)])])) (TN (TN (
  TL [(33,[(0,0,2),(1,5,4),(0,1,6)]),(18,[(1,1,2),(0,1,2)]),(40,[]),(41,[]),(42,[]),(18,[(1,1,2)]),(7,[(0,1,3)]),(43,[])]) (
  TL [(0,[(0,1,3)]),(16,[(0,0,3)]),(4,[(1,1,3),(0,5,0)]),(5,[(1,2,4),(0,5,1)]),(33,[(1,2,3),(0,5,0)]),(4,[(1,2,3),(0,5,0)]),(58,[(0,1,2)]),(6,[(0,0,1),(1,5,3)])])) (
  TL [(2,[(1,1,3)]),(8,[(1,1,3)]),(33,[(0,1,2)]),(4,[(0,1,2)]),(16,[(0,1,2)]),(33,[(1,1,2)]),(30,[(0,0,2)]),(57,[])]))))
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF false s28_zAt (s28_cAt i)
noncomputable def s28_kwT : BTree KwD := TN (TN (TN (TN (TN (TN (
  TL [(7,12,6,13,5,14),(25,20,24,21,17,28),(37,6,36,7,5,38),(26,20,24,22,18,28),(38,5,36,7,6,37),(42,17,50,25,10,49),(13,20,12,21,5,28),(35,12,34,13,33,14)]) (
  TL [(13,34,12,35,9,38),(37,34,36,35,33,38),(22,56,20,26,50,28),(49,10,56,11,33,26),(49,10,56,11,17,42),(35,12,50,13,33,14),(7,24,6,25,3,28),(26,33,56,35,18,41)])) (
  TL [(14,56,44,26,10,28),(14,33,44,35,6,41),(14,17,10,21,6,25),(11,20,10,21,9,22),(7,24,5,26,19,28),(21,10,17,14,20,11),(41,34,24,35,33,42),(37,10,36,11,33,14)])) (TN (
  TL [(28,3,24,7,20,11),(26,33,50,41,10,49),(7,20,6,21,5,22),(21,6,20,7,5,22),(22,5,20,7,6,21),(37,34,52,35,33,38),(11,6,10,7,3,14),(22,33,20,35,50,37)]) (
  TL [(35,52,50,21,33,22),(22,33,52,35,18,37),(21,50,17,22,20,35),(35,20,50,21,33,22),(21,50,20,35,17,22),(25,50,24,35,17,26),(7,50,6,35,3,22),(11,50,10,35,3,26)]))) (TN (TN (
  TL [(28,33,20,13,44,49),(49,44,33,28,48,13),(21,34,20,35,17,38),(21,12,20,13,5,28),(22,33,20,35,18,37),(22,12,20,14,6,28),(21,33,17,37,5,49),(28,9,24,13,12,25)]) (
  TL [(14,20,44,22,6,28),(25,10,9,26,24,11),(49,6,33,22,19,38),(41,6,9,38,44,7),(41,6,44,7,33,14),(41,6,44,7,9,38),(26,6,19,14,10,22),(49,44,52,13,33,28)])) (TN (
  TL [(14,5,44,7,6,13),(7,9,5,11,19,13),(7,10,6,11,19,14),(11,6,10,7,19,14),(38,9,50,13,6,41),(42,5,50,13,10,37),(26,5,50,13,10,21),(22,9,6,25,50,13)]) (
  TL [(11,20,10,21,19,28),(11,52,9,22,19,28),(38,3,34,7,6,35),(37,10,44,11,33,14),(37,10,44,11,5,42),(49,5,33,21,19,37),(35,10,34,11,19,42),(41,17,33,25,9,49)])))) (TN (TN (TN (TN (
  TL [(11,20,10,21,3,28),(14,9,12,11,10,13),(11,20,9,22,3,28),(22,56,20,26,3,28),(26,52,24,22,3,28),(22,12,20,14,5,28),(28,3,56,7,52,11),(7,33,3,37,5,35)]) (
  TL [(14,52,12,38,6,28),(13,18,9,22,5,26),(28,50,24,22,52,26),(37,24,44,25,33,28),(49,12,56,13,33,28),(35,6,34,7,19,38),(37,17,33,21,5,49),(7,33,5,35,19,37)])) (
  TL [(21,56,20,49,17,28),(28,33,24,37,44,49),(49,44,33,28,48,37),(35,24,34,25,33,26),(26,5,24,7,18,13),(25,34,24,35,17,42),(25,10,24,11,9,26),(26,5,56,7,50,13)])) (TN (
  TL [(37,3,5,35,33,7),(49,5,17,37,33,21),(7,36,6,37,5,38),(21,6,52,7,5,22),(22,5,52,7,6,21),(13,10,44,11,9,14),(14,9,44,11,10,13),(25,33,17,41,9,49)]) (
  TL [(14,33,12,35,10,37),(14,33,10,37,6,41),(41,50,33,26,56,35),(37,50,33,22,52,35),(41,50,56,35,33,26),(28,33,56,37,52,41),(13,52,12,21,5,28),(21,34,52,35,17,38)]))) (TN (TN (
  TL [(11,33,9,35,3,41),(41,3,33,11,9,35),(13,50,12,49,3,22),(21,12,5,28,20,13),(28,33,19,37,44,49),(21,50,20,49,17,22),(28,5,20,13,12,21),(13,17,9,21,5,25)]) (
  TL [(49,6,33,22,17,38),(41,20,44,21,33,28),(49,12,52,13,33,28),(26,33,18,41,10,49),(26,33,24,35,18,41),(41,52,33,28,44,21),(42,5,40,7,50,13),(42,3,50,11,10,35)])) (TN (
  TL [(49,10,50,11,33,26),(41,34,40,35,33,42),(28,34,24,38,52,42),(21,10,19,14,5,26),(35,20,34,21,33,22),(13,6,12,7,5,14),(49,6,48,7,33,22),(22,33,20,35,6,49)]) (
  TL [(38,19,34,22,6,35),(28,6,20,14,44,22),(22,33,18,37,6,49),(35,5,33,21,3,37),(49,6,33,22,48,7),(13,6,5,14,12,7),(14,24,44,26,10,28),(28,10,24,14,44,26)]))))) (TN (TN (TN (TN (TN (
  TL [(14,20,12,22,6,28),(13,20,5,28,12,21),(14,24,12,26,10,28),(13,24,9,28,12,25),(13,24,12,25,9,28),(13,33,9,37,5,41),(11,12,10,13,9,14),(13,10,12,11,9,14)]) (
  TL [(7,56,6,25,3,28),(11,52,3,28,10,21),(37,17,5,49,33,21),(41,17,9,49,33,25),(22,5,18,7,6,21),(49,5,33,21,17,35),(38,5,6,35,34,7),(13,19,9,21,5,25)])) (
  TL [(21,10,52,11,5,26),(26,9,24,11,10,25),(22,10,18,14,6,26),(11,50,10,35,19,26),(11,20,9,22,19,28),(28,18,24,22,20,26),(35,44,34,37,33,42),(35,9,33,11,3,41)])) (TN (
  TL [(11,5,9,7,3,13),(28,33,56,37,20,41),(7,10,6,11,3,14),(41,34,56,35,33,42),(7,9,5,11,3,13),(26,33,24,35,50,41),(28,33,24,37,52,41),(49,6,50,7,33,22)]) (
  TL [(14,5,12,7,6,13),(13,34,9,38,5,42),(38,9,34,13,6,41),(42,5,34,13,10,37),(14,5,6,13,12,7),(37,24,52,25,33,28),(41,20,56,21,33,28),(37,50,52,35,33,22)]))) (TN (TN (
  TL [(21,24,20,25,17,28),(22,24,20,26,18,28),(28,17,24,21,20,25),(7,33,5,35,3,37),(28,5,20,7,12,21),(35,5,33,7,3,37),(37,3,33,7,5,35),(49,5,33,21,17,37)]) (
  TL [(28,33,44,49,52,41),(41,52,33,28,24,21),(41,52,44,21,33,28),(28,33,52,41,44,49),(49,44,33,28,52,13),(49,6,52,7,33,22),(49,6,52,7,17,38),(42,3,34,11,10,35)])) (TN (
  TL [(7,34,6,35,19,38),(49,6,33,22,50,7),(22,33,6,49,50,37),(7,24,6,25,5,26),(25,6,24,7,9,22),(26,5,24,7,10,21),(11,6,3,14,10,7),(11,34,10,35,19,42)]) (
  TL [(49,9,33,25,17,41),(42,52,44,22,34,28),(25,34,17,42,24,35),(42,6,34,14,10,38),(13,52,12,37,5,28),(13,3,9,7,5,11),(7,56,5,26,3,28),(11,52,9,22,3,28)])))) (TN (TN (TN (TN (
  TL [(11,33,3,41,9,35),(14,48,12,38,5,28),(14,52,12,38,5,28),(14,56,12,26,9,28),(14,20,12,22,5,28),(26,44,24,14,9,28),(28,9,56,13,44,11),(13,20,12,21,1,28)]) (
  TL [(22,33,50,37,6,49),(41,10,40,11,9,42)])) (
  TL [(25,52,24,49,17,28),(28,33,20,41,44,49),(49,44,33,28,48,41),(22,9,20,11,6,25),(25,6,17,14,9,22),(22,9,52,11,6,25),(25,6,19,14,9,22),(49,10,48,11,33,26)])) (TN (
  TL [(11,34,3,42,10,35),(41,3,9,35,33,11),(7,24,5,26,3,28),(7,24,3,28,6,25),(35,6,3,38,34,7),(21,6,5,22,20,7),(7,50,6,35,19,22),(13,6,44,7,5,14)]) (
  TL [(25,34,56,35,17,42),(21,44,52,13,5,28),(21,10,17,14,5,26),(35,36,34,37,33,38),(22,9,20,11,18,13),(37,9,33,13,5,41),(7,24,6,25,19,28),(22,9,52,11,50,13)]))) (TN (TN (
  TL [(21,9,17,13,5,25),(25,5,17,13,9,21),(37,10,36,11,5,42),(38,9,36,11,6,41),(38,17,50,21,6,49),(7,34,6,35,3,38),(11,34,10,35,3,42),(35,6,34,7,3,38)]) (
  TL [(38,5,6,37,36,7),(21,50,20,35,19,22),(14,3,10,7,6,11),(25,20,17,28,24,21),(21,33,3,37,5,49),(25,33,3,41,9,49),(49,5,33,21,3,37),(37,6,33,22,5,38)])) (TN (
  TL [(26,6,18,14,10,22),(21,10,20,11,17,14),(35,10,34,11,3,42),(38,10,34,14,6,42),(41,5,33,13,9,37),(11,24,10,25,9,26),(38,9,44,11,6,41),(35,40,34,41,33,42)]) (
  TL [(37,56,44,25,33,28),(28,33,56,37,44,49),(49,44,33,28,56,13),(13,34,12,35,9,22),(37,6,20,7,5,22),(13,17,9,37,5,25),(22,9,34,13,6,41),(26,5,18,13,10,37)])))))
noncomputable def s28_kwAt (i : Nat) : KwD := s28_kwT.get (0,0,0,0,0,0) i
noncomputable def s28_kcT : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0,1,2,3,4,5],[7,8,9],[7,10,11],[7,12,6,10,8,13],[14,15,16,17,18,13],[19,20,21,22,23,24],[27,28,29,13,30,24],[31,32,33]]) (
  TL [[219,262,16,193,263,64],[264,22,265],[61,62,67,22,38,87],[266,267,81,64,38,87],[43,48,68,22,38,87],[268,269,270],[15,117,2,273,221,124],[0,262,113,90,77,274]])) (
  TL [[127,149,150,151,68,57],[152,153,154],[125,62,150,18,155,156],[125,62,150,48,157,158],[147,62,159,160,119,120],[125,111,150,140,137,87],[113,65,161],[67,162,163]])) (TN (
  TL [[66,61,62,43,48,22],[61,22,88],[63,61,62,80,89,64],[66,90,91],[79,47,92],[61,79,63,38,46,47],[66,68,93],[94,60,92]]) (
  TL [[76,77,109,78,56,65],[116,94,63,220,143,221],[131,222,113,220,77,78],[219,34,67,223,157,56],[125,12,224,223,225,42],[68,47,184],[90,3,4,141,226,5],[66,61,67,90,68,218]]))) (TN (TN (
  TL [[53,38,51],[7,6,35,8,37,54],[12,6,35,55,56,57],[14,40,58,41,59,60],[61,62,63,64,46,49],[61,62,63,22,46,49],[66,61,67,43,68,38],[66,67,63,68,45,47]]) (
  TL [[182,183,184],[185,186,187],[22,188,46,189,49,190],[192,193,194],[195,196,197,43,48,22],[66,198,199,43,48,22],[17,200,45,201,202,203],[17,201,204]])) (TN (
  TL [[73,65,106],[74,111,112,42,39,87],[74,113,108,114,115,65],[116,117,118,3,119,120],[121,1,122,42,123,124],[125,121,122,10,126,123],[127,121,16,128,129,130],[131,121,113,132,77,114]]) (
  TL [[116,117,118,160,119,241],[116,61,118,36,119,242],[15,117,63,13,221,124],[116,119,244],[15,117,2,13,221,124],[15,13,245],[116,15,118,246,119,247],[248,249,250]])))) (TN (TN (TN (TN (
  TL [[7,34,35,36,37,38],[7,12,35,10,37,39],[7,40,6,41,8,42],[7,12,1,10,3,42],[43,44,45,38,46,47],[43,48,45,22,46,49],[50,38,51],[50,52,33]]) (
  TL [[66,104,67,132,68,38],[14,275,276,132,68,38],[222,67,277,38,278,47],[131,279,194],[257,280,93],[34,67,2,38,278,47],[149,67,281,87,231,232]])) (
  TL [[164,67,165,158,49,162],[167,168,169],[170,171,172],[117,173,174,120,175,176],[0,177,178,140,137,87],[0,170,67,77,68,65],[170,179,93],[0,180,181]])) (TN (
  TL [[82,95,83,96,84,54],[98,99,63,55,100,101],[13,102,103],[104,70,79,42,38,54],[70,57,105],[78,65,106],[107,70,108,72,109,57],[107,72,110]]) (
  TL [[66,61,67,43,68,115],[227,150,228,115,46,229],[224,150,230,87,231,232],[0,113,67,233,68,65],[0,233,234],[186,138,123,120,235,176],[66,61,62,76,72,237],[66,61,62,238,239,22]]))) (TN (TN (
  TL [[66,69,70,71,72,73],[66,74,75,76,77,78],[63,61,79,80,81,38],[61,63,79,46,38,81],[82,61,83,43,84,38],[82,85,83,86,84,39],[61,62,79,22,38,87],[43,22,24]]) (
  TL [[195,205,206,17,200,13],[195,207,1,208,72,209],[195,77,210],[195,71,211],[195,207,212,71,77,213],[131,207,16,71,72,73],[215,216,217,186,218,156],[219,215,216,90,18,64]])) (TN (
  TL [[125,10,133],[131,121,134,132,77,114],[125,135,136,10,137,138],[125,135,139,10,140,141],[142,143,92],[142,137,93],[144,145,146],[147,139,122,148,45,124]]) (
  TL [[251,70,252,253,254,255],[256,70,2,13,221,124],[131,257,70,258,18,73],[116,61,118,246,119,138],[15,259,260,138,226,176],[261,36,194],[261,10,11],[261,8,9]]))))
noncomputable def s28_kcAt (i : Nat) : List Nat := s28_kcT.get [] i
def s28_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s28_t : FTabs := ⟨199, s28_cutAt, [(7,128),(13,8192),(11,2048),(22,4194304),(35,0x800000000),(14,16384),(21,2097152),(28,0x10000000),(26,67108864),(37,0x2000000000),(25,33554432),(38,0x4000000000),(49,0x2000000000000),(41,0x20000000000),(42,0x40000000000)], 282, s28_kwAt, 143, s28_kcAt, 2, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP false s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 282 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s28_kcAt j).all (fun e => Nat.blt e 282)) 143 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s28_st4 (_ : Nat) : List Nat := []
theorem s28_I4 : LevelNF false s28_T 4 0 s28_st4 := by intro j hj; omega
noncomputable def s28_stT5 : BTree (Nat × Nat) := 
  TL [(0xd045042002001,67)]
noncomputable def s28_st5 (i : Nat) : List Nat := getW swAt (s28_stT5.get (0,0) i)
noncomputable def s28_hT5 : BTree (List Nat) := 
  TL [[0,0xfe282c03f7a07]]
noncomputable def s28_h5 (i : Nat) : List Nat := s28_hT5.get [] i
noncomputable def s28_chk5 (j : Nat) : Bool := stOKF false s28_T s28_t 4 0 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C5 : sp s28_chk5 1 0 := span_ok (by decide +kernel)
theorem s28_I5 : LevelNF false s28_T 5 1 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
noncomputable def s28_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x4303002d042001,0),(0x30009003042001,274502),(0x3000602d002001,71),(0x4300d006048008,0),(0x4300d02d042049,0),(0x4a00d02d042001,307267),(0x4304a02d042001,76),(0xd02d042002001,311371)]) (
  TL [(0x2d04204d002001,274445),(0x4f04e02d002001,67)])
noncomputable def s28_st6 (i : Nat) : List Nat := getW swAt (s28_stT6.get (0,0) i)
noncomputable def s28_hT6 : BTree (List Nat) := TN (
  TL [[0x1b01900d,0xfac51403f5045],[0x1b01903500d,4108555],[0x2503a01b],[0x1b01900e],[0x1b01900d00e],[0xe04d01b,4160016],[0xd01200e,0xfde22003f7987],[57434,0xfe243803f7a08]]) (
  TL [[0xe01b01200d,0xea6283003f7a09,4164113],[28]])
noncomputable def s28_h6 (i : Nat) : List Nat := s28_hT6.get [] i
noncomputable def s28_chk6 (j : Nat) : Bool := stOKF false s28_T s28_t 5 1 s28_st5 (s28_st6 j) (s28_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C6_0 : sp s28_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C6_1 : sp s28_chk6 2 8 := span_ok (by decide +kernel)
theorem s28_C6 : sp s28_chk6 10 0 := (range_split s28_C6_0 s28_C6_1)
theorem s28_I6 : LevelNF false s28_T 6 10 s28_st6 := levelStepF s28_B s28_W s28_I5 s28_C6
noncomputable def s28_stT7 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x3000602d002001,311363),(0x3000602d008001,67),(0x30009003042001,67),(0x605002d002001,274480),(0x3000602d002001,331843),(0x6009003002001,290864),(0x52009003002001,274480),(0xd02d04200100a,67)]) (
  TL [(0x4e02d002001032,274445),(0x6009003059001,0x4304a04f),(0x4e009003002001,274511),(0xd00605a002001,67),(0xd00605b002001,67)])) (
  TL [(0x4a009003042001,311363),(0x2d042002001032,274445),(0xd02d042002001,307267),(0xd02d042002001,311363),(0x9003042002001,0x4c043055),(0x9003042002001,0x4c04b00d),(0x304204d002001,0x4300d009),(0x605602d002001,274506)])) (TN (
  TL [(0xd006053002001,274516),(0xd009048003008,67),(0xd00602d008049,67),(0xd009003042049,67),(0xd00602d042001,274506),(0x4a00d02d042001,67),(0x4a00602d008001,311363),(0xd009003042001,0x4b04304a)]) (
  TL [(0x604e02d002001,0x4304a057),(0x56009003002001,0x4304a04e),(0xd05802d002001,67),(0xd006048002001,274506),(0x9048003002001,0x4c04304a),(0xd006048002001,67),(0x4f00602d002001,274506),(0xd02d033001032,274506)]))
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := TN (TN (TN (
  TL [[0x100e01401200c01b,0xa00d019],[0x1b00c01900d,61442310],[0x2302001b00d019,0xea6651c03f5847,61442313],[0x101200c01b039019,37,0xea6a84403eb991],[0x100d01900c01c01b,18,20496657],[0x102402602501601b,253975,61450507],[0x100900f00c02601b,0x1025011001004002,253977,20496651],[0x1b01900e00d,61442563]]) (
  TL [[0x101c00d0250120b6,3,0x10906100424181,61479428],[0x21020019,0x109045c046090d],[0x101903c01c020002,23,61479179],[0x1b01900d012,4172106],[0x1b04e00e019,4108293]])) (
  TL [[0x100d02005300b04d,0x105405000e02703d,33,0xfde02803f7989,61466891],[0x301b01900e00d],[0x101901b00d05a06d,14,0xea7e6483a9d9c8,4108691],[0xd01200e,0x105e6303a9ea08,0xea822383a9f98d,4108686],[110615,0x105e4480419111],[0xe01705a,0xfe444403f7a0a,61470994],[0xe01b01901200d,0x106485003f7a0b,0xea8245803f9215],[0x9c03a02500c00d,4489426]])) (TN (
  TL [[0x101b01901400d00c,58,4165776],[0x102301e01b00d00e,16,61454854],[0xd01900e,0xea724183a9ba01],[0x2301b02001900e,61458697],[0x1904d00d01200e],[0x4d01200d00e,0xea765203a9c903,61467085],[0x4e00d04d01200e,61466887],[0xe04d01b,0xfde85c3a9d90d]]) (
  TL [[0x1200d025,4489494],[147469,4489485],[0x1d01b00e00d],[0x1b00e01400d012,0x117031c045e8c2,0xfac630040b0cb,0x117a74c045e810],[0x102500b01101200d,21,4581902],[0x101401201900e00d,27,61454848],[0x100c09c01900d01c,14,61479184],[0x107a02501900e00d,10,0x102a6100460983,4571337]]))
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF false s28_T s28_t 6 10 s28_st6 (s28_st7 j) (s28_h7 j)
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
theorem s28_C7_3 : sp s28_chk7 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C7_4 : sp s28_chk7 5 32 := span_ok (by decide +kernel)
theorem s28_C7 : sp s28_chk7 37 0 := (range_split s28_C7_0 (range_split s28_C7_1 (range_split s28_C7_2 (range_split s28_C7_3 s28_C7_4))))
theorem s28_I7 : LevelNF false s28_T 7 37 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
noncomputable def s28_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0xd009003002001,376880),(0xd00602d002001,274480),(0x900302d002001,0x4c043030),(0x6009003002001,0x4c043030),(0x5d009003002001,0x4303000d),(0xd009003002001,385072),(0x900302d008001,274480),(0x6009003008001,274480)]) (
  TL [(0x56009003002001,0x4304a006),(0x56009003002001,274506),(0x4e009003002001,0x4304a057006),(0x72009003002001,0x4304a057),(0x602d002001032,0x4305700d),(0x605602d002001,0x4305700d),(0x605602d002001,274445),(0xd00602d002001,471107)])) (TN (
  TL [(0xd009003042001,274506),(0x6009003008001,0x4c04304a),(0x4a009003008001,311395),(0x9064017002001,274445),(0x9003042002001,274445),(0x3065017002001,0x4300d009),(0x3066042002001,53257),(0x9003067002001,13)]) (
  TL [(0x9003033001032,0x4304a00d),(0x9003002001032,0x4304a00d04e),(0x9003002001032,0x4300d04e),(0x7200907c002001,274445),(0x900307c002001,0x4c06104a),(0x900300200107d,311370),(0x7e009003002001,76),(0x905a003002001,274445)]))) (TN (TN (
  TL [(0x5d009003002001,274480),(0x30009003002001,94),(0x900305f002001,0x61043030),(0x62009003002001,274480),(0x9053003008001,274445),(0x602d00800100a,274445),(0x900304200100a,274445),(0xd006053002001,67)]) (
  TL [(0x907a07c002001,274445),(0x9048003002001,0x4304a00d),(0x602d002001049,0x4304a00d),(0x302d002001049,0x4c04304a009),(0x307c002001049,0x4c043009),(0x9048003002001,274445),(0x9003002001049,376845),(0x602d002001049,274445)])) (TN (
  TL [(0x9003068002001,274445),(0x9003069002001,397325),(0x9003069002001,311309),(0x906a003002001,0x4304a00d),(0x9016003002001,0x4306b00d),(0x9016003002001,0x4c04300d),(0x906c003002001,274445),(0x906d003002001,0x4c04304a)]) (
  TL [(0xd00602d002001,274562),(0x602d002001083,274445),(0x905b003002001,274445),(0x9003059002001,0x4304f00d006),(0x3059033001032,0x4300d009),(0x9003059033001,274445),(0x3002033001032,0x4304f00d009),(0x9003081002032,274445)])))) (TN (TN (TN (
  TL [(0x900305f008001,274480),(0x30009003008001,274528),(0x30009003002001,92),(0x3000602d002001,67),(0x900302d002001,0x51043030),(0x50009003002001,0x43030006),(0x50009003002001,274480),(0x6009003002001,0x51043030)]) (
  TL [(0x58009003002001,274445),(0x75009074002001,274445),(0xd00602d002001,0x7604304a),(0x9003077002001,274445),(0x9003078002001,274445),(0x9003079002001,274445),(0x907a003002001,0x4304a00d07b),(0x907a003002001,0x4304a030)])) (TN (
  TL [(0x2d008002001032,0x4300d006),(0x602d042002001,274445),(0xd02d042002001,67),(0x602d008002001,0x4c04300d),(0x3042002001032,0x4300d009),(0x9003042002001,0x4305500d),(0x9003042002001,0x4b04300d),(0x9003042002001,0x4c04300d)]) (
  TL [(0x602d00200107f,274445),(0x80009003002001,92),(0x2d059002001032,0x4300d006),(0x602d059002001,274445),(0x602d002001032,0x4304f00d),(0xd00602d002001,274511),(0x2d002033001032,274445),(0x602d081002001,274445)]))) (TN (TN (
  TL [(0x9053003002001,0x4305400d),(0x9053003002001,0x4c04300d),(0x602d00200100a,0x4c04300d),(0x900302d008049,274445),(0x6009003008049,274445),(0xd00602d008001,274506),(0x900302d008001,0x4c04304a),(0x6009003042001,0x4304a00d)]) (
  TL [(0x602d002001032,0x4304a00d),(0xd00602d033001,274506),(0x604e02d002001,0x4304a00d),(0x604e02d002001,274445),(0x4a00602d002001,311363),(0x9003059001032,0x4304a00d006),(0x9003002001032,0x4304a04f006),(0x6009003002001,0x4304a04f)])) (TN (
  TL [(0x906d003002001,0x4300d06e),(0x906d003002001,0x6f04300d),(0x906d003002001,0x6104300d),(0x906d003002001,311363),(0x9070003002001,0x4304a00d),(0x9070003002001,311309),(0x9071003002001,0x6104300d),(0x5700602d002001,274506)]) (
  TL [(0x9003085084001,274445),(0x900308600207d,274445)]))))
noncomputable def s28_st8 (i : Nat) : List Nat := getW swAt (s28_stT8.get (0,0) i)
noncomputable def s28_hT8 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x101600f00e01400c,0x1701200d],[0x101900d00e01400c,0x101c00301b01a012,29,0x4e2424003eb810,61442515],[0x101200901800c014,0x101e00b00e01c015,0xf01601100d010,0x143683a98a12],[0x100c01600901901b,0x101402502200d00b,0x2402300f026018,0x2a7583a9890d,0x5046000138d8,20698],[0x101b02400f018019,0x1025011001004002,0xa016009005014],[0x101201600e01400c,0x1702400d],[0x100f02301000c00d,0x100903400400201e,110614,0xea6683c138b20e],[0x102301b02000d019,0x9024004,0xea6642c3a9a908]]) (
  TL [[0x100c01902002100d,0x9c02903e025038,0xeac63643aaf90d],[0x103802903b02100d,0x1609e09c020024],[0x2903d00d025,0xeac64783ab090f],[0x1019004024038029,0x109c00d01101800f,0x2501702703b],[0xa01b00e01900d],[0xe09901b00d],[0x109900e01908400d,0x4e01201b,0xeabe6240400147],[0x9901b00e00d,61548817]])) (TN (
  TL [[0x105104c04d00e020,335890,0xea9e5283aa3904,0xeaa274c3aa590b],[0x100d02705304d020,0x105405000e04e022,126998,0xea9a4343aa8909],[0x105703603400e016,0x4d05802f012],[0x101201900e02000d,0x500401b05a],[0x101202000e01900d,0x2305b03805a01b],[0x1067038027004016,0x105900c040023061,0x64066062011019,0x4c344001b1d0,0xb474c0409012,0x3875000058d4,213403],[0x101202000e01b00d,0x3802605a,20537618],[0x103806601200e00d,327776,20554059]]) (
  TL [[0x101200402000d021,0x101603d001025035,0x2300303801900e,0x102a6140462184,0xeade448045e8cb,0x1436c003d1da],[0x102103d029024012,32,0x1182454045e90d],[0x1002051003012025,0x103d05204c00d020,0x3008107907a029,0x10906140424181,0xeae24483abaa05,0x427640011996,0x6c76800048da],[0x104c02903d025012,0x107a034079038065,0x15005011],[0x1016040034036017,0x1103d054018],[0x105507a024034016,761986],[0x101703d076036016,475258],[0x101901d01001200d,0x1501b023,0xfea5403abba0c]]))) (TN (TN (
  TL [[0x102502401b00f019,36905],[0x101702400d01600c,50,20494720],[0x100f00903600c017,0x102301204000d019,147519],[0x1002019024017016,0xf00c042],[0x101000200e00c00d,0x1e00f023,20507148],[0x1900e00c00d,0xea66810138ea02,61470988],[0x101b00e02000d019,35,0xea7e43c3a9aa04],[0x101401901a00d00c,27,0xea82528138e980,0x4e40538138f94b]]) (
  TL [[0x102501201400e00d,0x7a079023034036],[0x100401101800d012,0x100800c00101000e,0x1602501401500f,0xfac04c3ab3a0e,0x3636c3ab49da],[0x100e02500c00d012,0x1b0b301a,0xeace80803eb002,0xfac010040b0c3,0x1170338045e8c9,0x117a768045e817],[0x101101c04f00d012,0x15017014,0x117a8683ab4a02],[0x101500b034011014,0x100e03d06507a00d,221192],[0x101401001200e00d,0x1e01b018,0xead68303aa1a00],[0x101801200e01400d,0x1b01601e,20509190],[0x101200e01401900d,110618,0xea8a8183ab5a02]])) (TN (
  TL [[0x1064059036019016,0x5a070023],[0x105a076074036016,0xd06000505e],[0x105701203601600e,0x6005a047076074],[0x100e08000400d034,0x100c01100103b024,0x25015006012018,0x9805c000b1d5],[0x102303802500400f,0x1700d034,4166107],[0x101600a004023009,0x101103b00b00f015,0xd08900e012040,0xc34c0012991,0x4e35400038d4,0xca65c03f9015],[0x1034026038023012,557110],[0x100802700403400b,0x102501401103d036,0x15054018]]) (
  TL [[0x107907d00d01200c,0x1d01907a01c025,4108292],[0x104e01b0ba00e019,0x1400a012,61590018],[0x101904f01d01000e,0x5001100101b023,0xeaf283003eb007],[0x24019012021020,0xeae6830047010b,4589845],[0x101b00200d019021,0x2300a034012003,0x102a75004701c5,20754710],[0x101b02101901200d,0x1003036034002023,340021],[0xd034019002020,0x118885c0470202,0x1182468040aa18],[0x102100e01902000d,0x2300901601b]])))) (TN (TN (TN (
  TL [[0x100201b02400c00d,0x36016009023004,20494862],[0x102401b03700d019,0x9038034002],[0x101700f00d01600c,180254,20492672],[0x102c01a01900d00c,27,0xea6e1303a99980,61458766],[0x101600900c01e01c,0x101501203b00d010,0xf03c02601b,61458962],[0x102500c01b023019,0xf03d022,0xfae6603a9b90d,61463064],[0x102502301b019024,0x1603903b008],[0x102501601900901b,0x102300f00d02600c,0x29015024,0xea7a4603a9c90d]]) (
  TL [[0x101d02000e01b00d,229409,61548811],[0x102102000e01900d,0x6502400500401b],[0x103a07a00e00c00d,0x1b01d00a,4192282],[0x103b01b03501900e,0x75065038],[0x106503801d019016,86075,4247885],[0x100503501900e016,35,4395020],[0x10190250b201203d,55,4581904],[0x1011034008004025,0x100208801203d00d,0x902300f024001]])) (TN (
  TL [[0x101b00c01900e00d,10,61511955],[0x101205b00e01900d,0x5901b05a,0xea927243aa9883,0x4e6e73403ff14d],[0x5a01200e05b00d,0xeaa61043a9f880,0x4e705283aa59c7,0xeaae5383aaa94b],[0x100a00c01205a00e,78,0xeaae4383aa6a0a],[0x101b00e01900d020,0x23009002012003,61511958],[0x101900e01200d020,0x1b05001702d035,0xeab2768139c112,4194779],[0x100d01901601b05a,0x101706e05d03601d,0xe02302006f,0xeaaa4483aa79ca,0x10006683aad999],[0x100a01900900d00b,0x101205302001b015,0x27016007006014,0xeab263c3aa8a0a,0xeaba2443aad990,0x1c2480400191,0xeaae44800280d2,0xde65c002d194,0x46660001c098]]) (
  TL [[0x101b0bd01901200d,26,0x4f207103abba02],[0x101700d00f01600c,434230,20750468],[0x101201b00d0c3019,0xa00e003,0x4f2c43c04609c5,0xff004c04609d0,0x102a7503aa9913],[0x100305901900d012,0x1b00a05b],[0x100e00d01b084019,40963,0x118223804609c1,0x102a640046098f],[0x101b01c01908400e,0x1d01200c098099,0xfac0243ab6988],[0x1905b00a00d,0x4f2c6083aa9981,0xeade7400460944],[0x101a05900e00c00d,0x1b00a05b003]]))) (TN (TN (
  TL [[0x101b01700f00d00c,70,61475342],[0x100900e01800c014,0x100d01001e04600b,0x600a008012011,0xe350139020e,0x4e354000b1d4,30872],[0x100a00c00e01401b,0x102500d01901d01c,18,0xea628101390202],[0x100201e01000d00e,0x1b02300900b,0x4e3c8383aa1a01,61483535],[0x102301b02001900e,36875,0xea8a42c3aa3908],[0x4d01401200d00e,0xea9231c3aa2904,0xea9a74c3aa5907],[0x101600d00b01200e,0x1104f04e050,61499922],[0x101904d05100e020,311374,61491469]]) (
  TL [[0x100c07907a00d084,0xa02501900e012,0x11820100460801,0x102c3143ab6a04,0x117a32c040a985,0x118235c3ab790e,61573399],[0x107907d00d01200c,0x101900e07a01a025,78,0x11700103ab7882],[0x102507900c07a012,13,0x118220c040b082,0x117a2143ab0984],[0x107907a07d025012,0x4e00d019,0xeae220c0424002],[0x104e07107a025012,0xa03a00d01a01c,0x117a10c3aa6980],[0x24020019,0x11824543ab9a05,4342047],[135193,0x11884443ab9a01,0x109047c0460915],[0x109c019024020029,0x103c01c00c03500d,0x1a01702d015021,0xeaea45c3ab690d]])) (TN (
  TL [[0x102500402303d038,0x3602600d034050,0x10ee76c03f39d5],[0x102702503d004036,0x101201d016034017,229389,4143570],[0x100a004034009036,0x101201801d027025,0x1602300500d017,0x7a05400038d4,0x4eb4864001c097,22682],[0x103402701400b025,0x7a00404003603d,0x4eb4648043b94f],[0x1025016027004036,0x101100101b00a01d,0x3006600602800c,0x702600011997,20634138],[0x103601d01e00a027,0x94030065050066,0x4eb6624043c147],[0x100c00a004019009,0x101d00f01b018016,0x5092017011040,0xe35000119d2,0xcc354043d814,0x7025c0401195,0x1c2680043199,108954],[0x1a09c01200d,0xeac21403aaf88f]]) (
  TL [[0x105601901201600d,0x100f003034023002,54],[0x103601900e01600d,0x30003076074057]]))))
noncomputable def s28_h8 (i : Nat) : List Nat := s28_hT8.get [] i
noncomputable def s28_chk8 (j : Nat) : Bool := stOKF false s28_T s28_t 7 37 s28_st7 (s28_st8 j) (s28_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_0 : sp s28_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_1 : sp s28_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_2 : sp s28_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_3 : sp s28_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_4 : sp s28_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_5 : sp s28_chk8 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_6 : sp s28_chk8 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_7 : sp s28_chk8 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_8 : sp s28_chk8 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_9 : sp s28_chk8 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_10 : sp s28_chk8 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_11 : sp s28_chk8 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_12 : sp s28_chk8 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_13 : sp s28_chk8 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_14 : sp s28_chk8 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C8_15 : sp s28_chk8 2 120 := span_ok (by decide +kernel)
theorem s28_C8 : sp s28_chk8 122 0 := (range_split s28_C8_0 (range_split s28_C8_1 (range_split s28_C8_2 (range_split s28_C8_3 (range_split s28_C8_4 (range_split s28_C8_5 (range_split s28_C8_6 (range_split s28_C8_7 (range_split s28_C8_8 (range_split s28_C8_9 (range_split s28_C8_10 (range_split s28_C8_11 (range_split s28_C8_12 (range_split s28_C8_13 (range_split s28_C8_14 s28_C8_15)))))))))))))))
theorem s28_I8 : LevelNF false s28_T 8 122 s28_st8 := levelStepF s28_B s28_W s28_I7 s28_C8
noncomputable def s28_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x900302d002001,0x4303000d),(0x6009003002001,0x4303000d),(0x30009003002001,274484),(0x900305f002001,0x4303000d),(0xd009003002001,0x63043030),(0x30009003002001,311363),(0x30009003008001,67),(0x900302d002001,274480)]) (
  TL [(0x72009003002001,0x4304a00d),(0xd009003002001,0x9c04304a),(0x8e00307c002001,0x4300d009),(0x900307c002001,0x6104304a00d),(0x900307c002001,0x4c04304a),(0x900300200107d,0x4304a00d),(0xd009003002001,0x6106304a),(0x900308b002001,0x6104304a00d)])) (
  TL [(0x906d003002001,274445),(0x901e003002001,0x6104304a00d),(0x901e003002001,0x4c04304a),(0x901e003002001,0x9004303100d),(0x9070003002001,274445),(0x901e003002001,0x4c06100d),(0x9071003002001,274445),(0x9004003002001,0x6104305700d)])) (TN (TN (
  TL [(0x3008066002001,0xd006009),(0x9003008002001,376845),(0x602d008002001,274445),(0x302d008002001,0x4c04300d009),(0x3008002001032,0x4300d006009),(0x3008042002001,0x4300d009),(0x9003042002001,0x4300d006),(0x9003042002001,274445)]) (
  TL [(0x9003085002001,0x6304300d),(0x300208400107d,0x4300d009),(0xa100300200107d,0x4300d009),(0xd009003002001,274594),(0x900300200107d,311309),(0x9003086002001,0x6304300d),(0x90a3003002001,0x6104300d),(0x90a4003002001,0x6104300d)])) (
  TL [(0x300201b001095,0x4300d009),(0x300201b00107d,0x4300d009),(0x300200c001083,0x4300d009),(0x9096003002001,0x4300d005),(0x98003002001097,0x4300d009),(0xd009003002001,274585),(0x9003002001095,0x4300d005),(0x900300200107d,0x4300d005)]))) (TN (TN (TN (
  TL [(0x900300200100a,0x4302800d),(0x900300200100a,376845),(0x602d00200100a,274445),(0x302d00200100a,0x4c04300d009),(0x900300200100a,0x4c04300d006),(0x87003008002001,0x4300d009),(0xd009003008049,67),(0x900302d008001,0x4304a00d)]) (
  TL [(0x900300209f001,376845),(0x602d002001032,274445),(0x602d002033001,274445),(0xd00602d002001,311363),(0x302d002001083,0x4300d009),(0x3059002001032,0x4300d006009),(0x9003059002001,0x4300d006),(0x9003002001032,0x4304f00d006)])) (
  TL [(0x900302d002001,0x7304300d),(0x9003002001032,0x4305700d006),(0x56009003002001,0x4305700d006),(0x56009003002001,0x4300d006),(0x56009003002001,274445),(0x6009003002001,0x7304300d),(0x75009003002001,0x4305700d),(0x91003074002001,0x4300d009)])) (TN (
  TL [(0x9087003002001,0x4305700d),(0x9087003002001,0x4304a00d),(0x12009003002001,274506),(0x12009003002001,274481),(0x12009003002001,311363),(0xd009003002001,0x8c04304a),(0x900308d002001,274445),(0x900300200100b,0x4c04300d005)]) (
  TL [(0x307c002001049,0x4300d009),(0x9003002001049,0x4c04304a),(0x302d002001049,0x4300d009),(0x9003002001049,0x4300d006),(0x4a009003002001,274472),(0xd009003002001,0x5c04304a),(0xd009003002001,376906),(0xd00602d002001,274506)])))) (TN (TN (TN (TN (
  TL [(0x6009003002001,274480),(0x900305f002001,274480),(0x30009003002001,274528),(0x30009003002001,405571),(0x30009003002001,331843),(0x302d00800100a,0x4300d009),(0x900300800100a,0x4300d006),(0x9053003002001,274445)]) (
  TL [(0x4a009003002001,311395),(0xd009003002001,274558),(0xd009003002001,274589),(0x302d00200107f,0x4300d009),(0x900300200107f,0x4300d006),(0x900300200107f,0x4303400d),(0xd00602d002001,589891),(0x900300200109e,376845)])) (
  TL [(0x900302d002001,0x4304a057),(0x6009003002001,0x4304a057),(0x900307c002001,0x4304a057),(0x57009003002001,0x6304304a),(0x6009003002001,0x9004305700d),(0x57009003002001,274472),(0xd009003002001,376919),(0xd00602d002001,274519)])) (TN (
  TL [(0x9003008002001,0x8a04300d),(0x9003008002001,0x4c04300d006),(0x9003008002001,0x6104303400d),(0x3008069002001,0x4300d009),(0x9003069002001,274445),(0x9003008002001,0x6106300d),(0x308b008002001,0x6104300d009),(0x9003008002001,0x4c06300d)]) (
  TL [(0x909a003002001,274445),(0x9004003002001,0x4c06100d),(0x7a003002001049,0x4304a00d009),(0x907a003002001,0x4304a00d),(0x9003002001049,0x4304a030),(0xd009003002001,0x9b04304a),(0x302d002001049,0x4304a00d009),(0x9003002001049,0x4304a00d006)]))) (TN (TN (TN (
  TL [(0x6009003008001,0x4304a00d),(0xd009003008001,0x6304304a),(0x4a009003008001,311363),(0x64003008002001,0x4300d009),(0x9003008002001,0x8804300d),(0x3089017002001,0x4300d009),(0x3066017002001,53257),(0x3008017002001,0x6104300d009)]) (
  TL [(0x6009003002001,0x4304f00d),(0x3002033001032,0x4300d009),(0xd009003002001,274511),(0x9003081002001,0x4300d006),(0x6009003002001,0x4308200d),(0xd0090030020a0,67),(0x9003002001083,0x4300d006),(0x900300200107d,0x4303100d)])) (
  TL [(0xd009003002001,274578),(0x9004003002001,0x7604303100d),(0x900302d002001,0x7604304a00d),(0x6009003002001,0x7604304a00d),(0xd009003002001,0x4304a093),(0xd00602d002001,483395),(0x94009003002001,274481),(0x94009003002001,311363)])) (TN (
  TL [(0x8e00300200100b,0x4304a00d009),(0x900300200100b,0x4c04304a),(0x900300200100b,0x4c06100d),(0x9016003002001,0x4300d005),(0x9016003002001,274445),(0x901e003002001,0x4308f00d),(0x901e003002001,0x4c04300d005),(0x906d003002001,0x4304a00d)]) (
  TL [(0x900302d002001,0x4c04304a),(0x9003002001032,0x4304a00d006),(0x9003002001032,0x4304a00d),(0x6009003033001,0x4304a00d),(0x4e009003002001,0x4304a00d006),(0x4e009003002001,0x4300d006),(0x4e009003002001,274445),(0x6009003002001,0x4c04304a)]))))
noncomputable def s28_st9 (i : Nat) : List Nat := getW swAt (s28_stT9.get (0,0) i)
noncomputable def s28_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x100f00e00d01400c,0x1002015012010018,0x8013011001004,0x2c74400048d1,0xea668483a98a11,0x3c06c3a9a9da,0x3a76c000e15b],[0x102001801f014019,0x101502302201a01b,0x3024021004002,0xfae05c3a9990d,0x4e2845c1389897,0x2c76000048d8,0x5256c3a9b9da,86491],[0x101101900b015014,0x102500201701b001,36908],[0x100d01500e01400c,0x1002008001012024,0x1702d016009004,0xea768443a9d1ce],[0x102f017014016009,0x8018030019,20490522],[0x1032001016015009,44,0xea6e52c3a9a84b],[0x9002004,0xea7e5243a9e849,0xea865283aa084a,0xea885303aa104c],[0x103200f02c00d00c,0x1001004002013010,0x1e016009015011,0xea8a8383a9e980,0xea925503aa3a0f]]) (
  TL [[0x1051079018025012,0x103407a02907103d,0xb705301f001019,0xebee4403adb984,0x2c76000140d8],[0x1034036017012016,0x1805d0140720b8],[0x104c07d03d012011,0x100d038065005080,0x1d07905d0810b7,0xebee8483afc20f],[0x104000c034036017,0x106201600d012011,0xe04c065052018,0x2a6803afca1f,125218],[0x1034015072012011,0x108000b02d0170b8,0x160280820710b9,0xebf265c3aec884,237785],[0x1011017016024034,0x105503b079002004,0xba015006081018,0x17625c003a094,0x1236c3afda1a],[0x1065009036017016,0x7101803001201d],[0x1052012036017016,0x101800c01e03401d,0x6600a00e06505d]])) (
  TL [[0x103d00b079014004,0x7a016007031005,0xeb465443ad094f,0xeb4e7503ad2953],[0x1004034009027036,0x106801801d025016,0x5200d00a012040,0xeb4a45c000b9d6,0xeb5246400140d8,0x4666c001809b,0x4eb687c001c09c,0xd448800058a0,279074],[0x100403402702500b,0x104001602807a072,0x36080055071,0xeb4e44c3acf8d3,20634007],[0x100b023004009036,0x108b017026030011,0xe00a00d012035,0x12045c00260d5,0x702680048919,0x3a784001a1a0,0x1108880012922],[0x108a06606101e00a,0x15006068011001,0xeb5252413af947,0xeb5665013b0150],[0x103601d00902700a,0x1065050016068018,0x3002809505806a,0xeb5645013ad98a,289048],[0x100509801100c004,0x99016007003031,0x4ec454413b094f,61696339],[0x1019009017016004,0x101800d00a011040,0x9201d01b027086,0x13635c00119d5,0x100c3643ad6917,0xca66c001809b,0x1c280001c09c,0x76088001a9a0,217314]])) (TN (TN (
  TL [[0x105a00e02001b00d,0x106a026004009012,56,0x4e564583abe914],[0x101203801600e00d,0x104a04700500a014,80,0x4e60114138f080,0x4e6273413931c9,0x4e66238139904e,0xeafe43813988ce],[0x101205a04a00e00d,0x5900a014003005,0xeb0210c3aad880,0x4e6a1303ab59c9,0xeb06330139b08c,0x4e4e7343ac290c,0x4e72738139588e,61618516],[0x100905000c00b00e,0x1018011016014012,0xf04f04e00a,0xeb0e8683ab6a0c],[0x101b00e00d020019,0x9012023,0xeb024683ac4917],[0x105a01200e00d020,0x105905f05b016038,100,0xeafa45403fc151,20558102],[0x102302101b020019,0x2505f05a059051,0xeade72c3ac4884,0x4e6e74003ff150,61610258],[0x105b05a051021020,0x101500206405905f,22,0xeb121043aae880,0xeb165343ab89c9,0xeb0a43c3ac694e,61634900]]) (
  TL [[0x1036056016012009,0x105e017030003014,311321,61933836],[0x101900a00301600d,0x100f05e076002074,0x7505703503603d,0xec4681c3b10a02,0x6874000119cf],[0x101600a01900301e,0x1036026047005033,0x3b07401804c030,0x4835c13ce1c5],[0x103b035009015002,0x50040980ba001],[0x102403401600a009,0xba03b047007033,61856141],[0x101905700e01600d,0x1017030009014003,0x3803605e007,61937926],[0x106103802701e01d,0x1068085009036023,0xd08a01606a004,0x3034c00028d2,0x14054000b9d3],[0x104c04001d065016,0x106100906a00c062,0x1802300503b086,0x222680005115]])) (
  TL [[0x103502502301200d,0x107d03700b011002,0x16026004031005,0x1c3383ae4201,0x2a74000019ce,0x6c74400048d1],[0x100202502301600d,0x10110310050af030,0x3400305703503b,0x123443ae5201],[0x100203501901600e,0x106500f00300b075,0x9015023,61757953],[0x108702302101200f,0x1026004002088025,0x904e016],[0x100401100a00300c,0xb000200d],[0x1014015009011002,20632],[0x1016002011023012,9],[0x100201103b016023,0x1074076031047026,36900]]))) (TN (TN (TN (
  TL [[0x103400f01400e00c,0x100801501801200d,0x400202d001005,0x1236c0008990,45531],[0x100d00f01401600c,0x1804404500500a,0xea8a8103a989c4,20509062],[0x101900d01401a00c,0x1b00a003005044,0xea667103aafa02,0x4e447143aa3a04,0xeaca5503aad986],[0x100c01801e00e014,0x101c01601d00a009,0x4601100d01000b,0xea6a8143ab1a02,0x1035c0009194,0x1e2803ab2a1a],[0x100c00900a01401b,0x1025016019026018,0xb02a01d022047,0x1a6383a9ba05,0x1e2743ab2915,0x10378001199d,0x5048000138e0],[0x100e00900200d020,0x1005011048021019,229400],[0x900200b,0xead25243ab3849],[0x104c00401200d00e,0x3803601100b014,0x4e4a83c3ab3905,0xead68481393211,61565402]]) (
  TL [[0x101400d00f01600c,0x104700500a0c206a,118,0x4f2821413ca980,0xec0682413c01c9],[0x101a00300a048019,0x84014005,0xec0e7043b02941,0xec167103b04944,0xeb725243ac0946,0xebc25343b0688c],[0x107b00301a00a00c,0x1400507d00d,0xec1a20c3b07980,0xebc67343b089c9],[0x104e01d07101400a,26,0xeb0e5003ab2840,0xeb7e6143b09885,0x4f026283af4988],[0x10190ba01d01000e,0x101604f00b002023,0xa03100301201b,0x287183b0aa02,0xa013c001d98d,0x12354000a9d4,0xec268580019a15],[0x100301201b023019,0x902400a020021,0xec324483b0b9c6,0xff005c3af59d3,0x102a7603ac4917,61876506],[0x105101b021019012,0x105304c014023059,0x2a00500300201f,0xeaf243c3b0d90a,0x123683b03912],[0x100302401b023019,0xa009020021,0xec3a2443b0b9c1,0x102a64c3af6992,61884693]])) (
  TL [[0x100401600500e00d,0x1d014038,61733394],[0x100e02002100d019,0x100902401802301b,10,61720853],[0x100e02101900d020,0x101806503809901b,132,61724943],[0x102302101b020019,0x1024084065098099,0x4e0a503b051,0xeb6262c0400149,61729037],[0x100403b021024020,0x10a40a5002098084,0x16007099011,0x4ed054c3ad9989],[0x102100e02001b00d,0x103801a00400901d,0x16015005003014,0x1322603adf90d,61737240],[0x100e01802001900d,0x100400201b098021,0x90a5015071011,0x2e7603ae1910],[0x100500b02400d004,0x109805d0840a5065,0x3801d092,0xeb868483ae220f]])) (TN (
  TL [[0x102100902000200d,0x101104800e018019,21],[0x1021034020025018,0x100207a03607903b,0x2803d01501f011,0x2c75413a2114,231831],[0x103402d00b015012,0x1072035017001002,188436],[0x102600b023015014,0x35072002005017],[0x35072015014009,0x4e9464013a4947],[0x1002017034012016,0x101805d00a014072,9],[0x101107c04800f004,0x75016007015006,0x4e9c53813a694d,20609364],[0x1016009011026012,0x102304700400b00c,0x7f02701400e,20597253]]) (
  TL [[0x103400e01401100d,0x103600800203d004,0x902301d032065,0xebb276c3ae8a03],[0x1017028015034011,0x100b05508207a036,36868,0x117a5483aeb852,0xebb42583aec893],[0x101200e01401000d,0x1013003004002018,0x1e00900801101d,0xeace81c3aeda02,0xebbe8583aeea15],[0x102201b018014019,0x101f031002023003,0x9008004051,0xebbe4483ab4a07],[0x1071017018015012,0x107203400500102d,20,20523392],[0x1018036017012016,0x101407103401e00a,5,20707610],[0x1071017018016012,0x4700a014072036,0x4ec660c1393180,0x4e626103aee884,20709588],[0x107907a01a071012,12293,0xebc21083ab5980,0xebaa1103ad7983,0x4e4e6103aef884,0xebc631c3ae2945,0xebce2403af2850,0x4f027503af49d3]])))) (TN (TN (TN (TN (
  TL [[0x102101a01b01f019,0x100400202303202c,0x16009015,0xea8e42c3a9f980,0xea9a3483aa5852,61503828],[0x101503202400d00c,0x101100100400203b,0x3f01600902c,0xeaa47303aa0980,0xeaaa54c3aa9a0e],[0x103701b017019015,0x1001041002032025,36908,61479296],[0x1019017032016009,44,0xeaae24c3aab04f],[0x1032001016015009,44,0xea9e52c3aa484b],[0x100200100e00c00d,0x101600900b010004,0x1e00f023,0xea7a8143aaca02,0xeab6858138f215],[0x101b02000e00d019,0x9023004,0xeaba43c3a9fa05,61528338],[0x101001300f00d00c,0x1002014045044001,0x15006003005004,0xeabe8303aac980,0xe3443ab0950,0x2c7441390951,0xeac6550000c152]]) (
  TL [[0x1707207a036016,0x4f105083aba980,0xebf413c3afd884,0xebfa44813c4892],[0x105603d036017016,0x1002079003076074,0x31005011006004,0x17864c0000992,0xe3503afea13],[0x1014015009011002,5,0x4f1e52c13c704b],[0x100201d01201000d,0x10230190110040bd,0x3401303100300a,0x4f1c7143affa02,0x2c75400048d5,0xec028580019a15,55386],[0x100200301b023019,0x100403100a021025,36881,0xec0244813c79c5],[0x1002017012019011,0x10be004003015065,0x1600901b],[0x102501a08e00a012,81925,0xec0221413b2143,0x4f0264c139c985],[0x103306a03601e016,0x100500a076014066,475207,0x4f2670413c9141,0x4e6051813b31c4,20750478]])) (
  TL [[0x101803801100400d,0x9d013017012,0xeb5e84813b1a11],[0x109c03802902100d,0x102d08009e01a020,126999,0xeb622583ad790d,0xeb6a15c3ad9916],[0x3202d01701100d,61718990],[0x103600903400d017,0x3809c016040],[0x101900400900d021,0x109901700a012011,0x1804c03801a01b,0x4666413b210f,0xa6374001d91b,0x1c280005011d,0x3a78400149a0,75810],[0x101801700e01500d,0x107103802d005002,20],[0x107101800e01700d,0x100a014038036016,71,0x4e6262413b1988,20656340],[0x109809900e07100d,50352154,0xeb5e6203adc842,0x4ec85281393989,0xeb7a2403add850,61733332]])) (TN (
  TL [[0x1064036059019016,0x104e070001002023,0xb05a017,0xeb22444139d891],[0x100b00900d05a020,0x101b00a014016019,0x4e018012053011,0xeb1e4443ab9a0c,0xa03540007095,0xde6703ac3915,0x46674001c09d,79904],[0x100b019009016036,0x106806501800d034,0x1d01102701b05a,0x2e74400051cf,0x7026c0035114,0xa0270001199b,28706],[0x102705705600e00d,0x103805e040016012,0x5905a064,0xeaf834c041000f,20574618],[0x105e05a056057016,0x1002059076060074,0x15031005075,0xeb2664c13a014d,61647252],[0x106305a036009016,0x101705807807706f,0x4a03800d,0xeb26440139f090,0xeb2844413a0891],[0x1061027009063016,0x106201e02303600d,0x1704f05d01200c,0x10240500035813,0x703580033114,0x1c288003209f],[0x101205700901600e,0x101705d00a014036,0xb04a05a058,0xeb2a4403abaa0a]]) (
  TL [[0x106206600d00c00a,0x1011001086004002,0xb0015006,20703568],[0x101804e06500a016,0x103003b08606a009,69786],[0x101203d004008034,0x1018014088025011,0x9023017028019,0xeb9e8143ae69c4,0xfce768045e9d6],[0x1037034008012025,0x103600408803d079,0x301401100107a,0x303483ae8910,0x2c75400140d5,98455],[0x101702d024011004,0x903d034015,0xeba070c3ae79c2,0x117a54803eb052],[0x1002004034017016,0x105d01201d0b3011,36888,4536653],[0x100e00c01800d012,0x104f01300f011004,0x170140150080b3,0xeba680803eb182,0x6c86403eb005,0xebae7883aeaa1a,55523],[0x1024079022018012,0x101a021051020034,0x402501f081052,0x117a60c045e802,0x117a014045e804,0x117a02c04539c7,0xebaa454045e811,0x32660000a098,0x117a07c001199c,0x2287c001e91f,0x2e78000140e0,0x3638c045e9e2]]))) (TN (TN (TN (
  TL [[0x104d04c01200e020,0x36027052022051,0xeade3243ab4905,0xead64343ab8909,61577690],[0x105602703403600e,0x105502f009016012,311373,61581847],[0x100601602701100b,360488,0xeae652c3ab684b,0xeaec6403aba98d],[0x101200e01902000d,0x100500400201b059,0x905c03800a018,0xeaf24383abb90d,0xb4568000b1d8],[0x103601200e01600d,0x100205e04a014056,0x3801705d],[0x105f05b00d00b004,0x1d05a05d005038,0xeaf083c3abca0d,61585938],[0x106005e00b00d004,0x4700705a],[0x1009027016063061,0x103b06800c004038,0x64023011062040,0xb4754001b1d2,0xca35c002f8d6,0x1024364002f018,0x162883abd919]]) (
  TL [[0x109802301b020019,0x10a5099084065029,0x2405101a035002,0x11c212c3af798a,0x123603b0590d,0x5476c000b9d8],[0x101900a00302100d,0x1004031023020002,0x3403503d,0xeaf28043ac4981,0xec368083b0c982,0xec3e81c3b0e945,0xec1a4583af89d4],[0x103b035009015002,0x98084001004],[0x100e01f01902000d,0x101a01400305901b,0x2702303800a005,0xeaf243c3b0f904,0x2c7683b07912],[0x107902102501f01a,0x103d02908106504e,0x2d0520190340b7,0xec22434045e845,0xf4768000b1d8,86491],[0x1031016009003002,51,20756807],[0x100200301b023019,0x100a03105102004e,0x900b016,61905170],[0x1076002015017023,0x1047011026016024,0x9034074031]])) (
  TL [[0x103f00403b024017,0x10a7003074002057,0x31005076011001,0x2c7500054993],[0x102301700a035004,0x103000d01103b00b,0x50012019026038,0xca6740056019,0x120088000b1e1,55522],[0x101700e00400c00d,0x101201600b040038,0x1e01d00a04600f,0xffe0883ae2a15],[0x103802101200d020,0x100401900e07a00a,0x2708001802301a,0x2c7703ae290f,0x7c77c001a11d,0x114e288000e9e1,55330],[0x101203d00b017004,90136,0x114e53403ff84d],[0x101a0aa00e00d00a,81925,0x4e726283ae2948,61733267],[0x101702d011015014,0x1035072005065034,1],[0x1011072016015014,0x700108f096034]])) (TN (
  TL [[0x100401100f034012,0x101508108000b00c,0x7d02401703d,61653507],[0x101101601c012034,0x1015082036004028,0x907204000b],[0x108603601601d009,0xb049065017047,20599300],[0x108701208800f004,90230],[0x108a08808700f004,0x1007015006089011,22,0x4eb05443acc950,61659476],[0x1038034026023012,0x1035004002088036,0x8b01800300d011,0x1236c3ace914],[0x102300b009088089,0x101603b01d012004,0xd00a00e040011,0x303540012994,0xeb3645800131d5,0x1180640023918,0x60274003299c,0x70080001a1de,80096],[0x103600b03d012004,0x1014008088079034,129,61667802]]) (
  TL [[0x101c018046071012,0x10110160b507204f,0xd00b034028013,0xebae1103ab6980,0x2a044000608c,0x143683af4a12],[0x107a025079020012,0x101801a019051021,0x3048081029052,0xebda6143af5981,0x117a3183af7a05,0x117a334040a986,0xebc24543af8911,0x46670001809c,0xebe637c001d91e,0x683803afa91f,0x1438c001b1e0],[0x1011021020024034,0x107207103b002004,0x48079084028015,149655],[0x102104e01f01a025,0x103d052081065079,0x510b701902007a,0x117a1143af8883,61806861],[0x107a012079051025,0x104c03d01a020053,0x81018065,0xebe6210045e883,0x117a2183ada985,61810959],[0x106507905104e025,0x101905203d07a081,749600,0xebea2100424003,61815053],[0x107a08007905103d,0x10020ae00107d081,0x3005011006004,0x4f0854c00038d3,0x16e550000b1d3],[0x107204e02907a025,0x102801f016053071,0x8203e021034054,0x117a1103ab9980,0x4f0c3583af490d,0x14368002c118]]))))
noncomputable def s28_h9 (i : Nat) : List Nat := s28_hT9.get [] i
noncomputable def s28_chk9 (j : Nat) : Bool := stOKF false s28_T s28_t 8 122 s28_st8 (s28_st9 j) (s28_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_0 : sp s28_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_1 : sp s28_chk9 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_2 : sp s28_chk9 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_3 : sp s28_chk9 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_4 : sp s28_chk9 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_5 : sp s28_chk9 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_6 : sp s28_chk9 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_7 : sp s28_chk9 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_8 : sp s28_chk9 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_9 : sp s28_chk9 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_10 : sp s28_chk9 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_11 : sp s28_chk9 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_12 : sp s28_chk9 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_13 : sp s28_chk9 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_14 : sp s28_chk9 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_15 : sp s28_chk9 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_16 : sp s28_chk9 8 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_17 : sp s28_chk9 8 136 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_18 : sp s28_chk9 8 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_19 : sp s28_chk9 8 152 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C9_20 : sp s28_chk9 8 160 := span_ok (by decide +kernel)
theorem s28_C9 : sp s28_chk9 168 0 := (range_split s28_C9_0 (range_split s28_C9_1 (range_split s28_C9_2 (range_split s28_C9_3 (range_split s28_C9_4 (range_split s28_C9_5 (range_split s28_C9_6 (range_split s28_C9_7 (range_split s28_C9_8 (range_split s28_C9_9 (range_split s28_C9_10 (range_split s28_C9_11 (range_split s28_C9_12 (range_split s28_C9_13 (range_split s28_C9_14 (range_split s28_C9_15 (range_split s28_C9_16 (range_split s28_C9_17 (range_split s28_C9_18 (range_split s28_C9_19 s28_C9_20))))))))))))))))))))
theorem s28_I9 : LevelNF false s28_T 9 168 s28_st9 := levelStepF s28_B s28_W s28_I8 s28_C9
noncomputable def s28_stT10 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x9035003002001,274445),(0xd009003002001,274480),(0x30009003002001,67),(0xd009003002001,675907),(0x900300800100a,274445),(0x302d00200100a,0x4300d009),(0x900300200100a,0x4300d006),(0x900300200100a,0x4303400d)]) (
  TL [(0x900300200c001,0x4c04300d),(0x4003002001097,0x4300d009),(0x9003002001097,274445),(0x900301f002001,0x4300d005),(0xb1009003002001,274445),(0xd009003002001,274610),(0xd009003002001,733251),(0x9004003002001,0x4303100d)])) (TN (
  TL [(0x900300200100b,0x4303100d),(0x900300200100b,0x6104300d),(0x900300200100b,0x4c04300d),(0x901e003002001,0x4300d005),(0x901e003002001,0x4304a00d),(0x901e003002001,0x9004300d),(0x90030aa002001,0x4300d007),(0xab009003002001,274445)]) (
  TL [(0xd009003002001,274495),(0xd009003002001,565315),(0x6009003002001,0x4c04300d),(0x9003002001095,274445),(0xd009003002001,0x61043034),(0xd009003002001,749635),(0x900300200107d,0x6304300d),(0x900300200107d,274445)]))) (TN (TN (
  TL [(0xd009003002001,688195),(0x302d008002001,0x4300d009),(0x9003008002001,0x4300d006),(0x9003008002001,0x4303400d),(0x9003008002001,0x6304300d),(0x9003008002001,0x4c04300d),(0x90030a9002001,274445),(0x9087003002001,274445)]) (
  TL [(0x4a009003002001,311363),(0xd009003002001,737347),(0x900300200107f,274445),(0x900302d002001,0x9004300d),(0x6009003002001,0x9004300d),(0xd009003002001,0x90043034),(0x90b5003002001,274445),(0x90b6003002001,274445)])) (
  TL [(0x900302d002001,0x4305700d),(0x6009003002001,0x4305700d),(0x9003074002001,0x4305700d),(0xd009003002001,0x63043057),(0xd009003002001,471107),(0x9004003002001,0x7604300d),(0xd009003002001,0x7604304a),(0x900302d002001,0x7604300d)]))) (TN (TN (TN (
  TL [(0x900300200100a,0x6304300d),(0x900300200100a,0x4c04300d),(0x300800200100b,0x4300d009),(0xd009003008001,274506),(0x3008017002001,0x4300d009),(0x90a6003002001,274445),(0xd009003002001,274599),(0x3008066002001,53257)]) (
  TL [(0x9004003002001,0x6104300d),(0x9004003002001,0x4c04300d),(0x9003002001049,0x4304a00d),(0x9003002001049,274445),(0x900302d002001,0x4304a00d),(0x6009003002001,0x4304a00d),(0x900307c002001,0x4304a00d),(0xd009003002001,0x6304304a)])) (TN (
  TL [(0xd009003002001,274604),(0xd009003002001,708675),(0x901e003002001,0x4303100d),(0x901e003002001,0x6104300d),(0x901e003002001,0x4c04300d),(0x9004003002001,0x4305700d),(0x57009003002001,274506),(0xd009003002001,0x90043057)]) (
  TL [(0x9003002084001,0x6304300d),(0xd009003002001,397411),(0x900308b002001,0x6104300d),(0xd009003002001,311395),(0x9003002001083,274445)]))) (TN (TN (
  TL [(0xd009003002001,274450),(0xd009003002001,573507),(0x900300200100b,0x4300d007),(0x900300200100b,0x4305700d),(0x300201b00100b,0x4300d009),(0x900300200100b,0x4300d005),(0x900300200100b,0x4304a00d),(0x900300200100b,0x9004300d)]) (
  TL [(0xd009003002001,274472),(0xd009003002001,376899),(0xd009003002001,92),(0xd00602d002001,67),(0x900302d002001,0x4c04300d),(0x9003002001032,0x4300d006),(0x9003002001032,274445),(0x9003002033001,0x4300d006)])) (
  TL [(0x6009003002001,0x7604300d),(0xd009003002001,0x76043034),(0x90030ae002001,274445),(0x90af003002001,274445),(0xd009003002001,274580),(0xd009003002001,720963),(0x900300200c001,0x4303100d),(0x900300200c001,0x6104300d)])))
noncomputable def s28_st10 (i : Nat) : List Nat := getW swAt (s28_stT10.get (0,0) i)
noncomputable def s28_hT10 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x1008004002001003,0x900700600500a,20482386],[0x1009015004002001,0x100302e00b02b008,0x33031005,0xea6652c3a9884b,0xea6e1343a9a98c,0xea6c63c3a9c94e,0xea745443a9c050,61462995],[0x9004002001,0xea7e1243a9e980,0xea861283aa0949,0xea8e52c3aa294a,0xea8c5303aa204c,0xea925383aa414d],[0x1033004002009001,0x31003043,0x4e3452c138c84b,0x4e3853c138d94c],[0x900b002001004,0xea9613c3a9ea04,61499727],[0x104400f00d01300c,0x1045010005001014,0x400200a031003,0xea627143aa7a02,0x4e327183a9fa05,0x226343aa5987,0xeaa275000040d4,0x2c75400048d5,0xeaaa8583aa9a15,0xeaae56c000c159],[0x102201a01b01f019,0x1031005023021003,0x4400400200a001,0xea828143a999c5,0xea9a61c138d1c6,0xeaaa44800228d2,0x1236813919d9,0xeab256c000b1da],[0x101100b008019014,0x100100301b04102b,0x3604502500200a,0xea6a81013921c3,0x4e4665c138d9c6,0x2c76c00048db]]) (
  TL [[0x103501101400a016,0x108f09600b009033,0x7c001015047,0xebea21813a7843,61831690],[0x100c00a004011003,0x901909a,0xebf071013bb144,61851862],[0x1003004009011002,0x44031001,0x4eee5483afd9c4],[0x107e03104701100f,0x4005001012,61853828],[0x100203100a011003,28678],[0x100500200a011003,7,0xeb5850813bc042],[0x100500200a011003,6,0x4ef450813bc842],[0x10b0090092072011,0x10180050030b1004,0xa047071,0xebfc21413bb882,0x4ef676c3af1946]])) (TN (
  TL [[0x102607200b023014,0x1034049004002031,0x15018005011036,0x8e3183acba04,0x10814013a61c6,0x665013a9990,0x4eac76c00048db],[0x104903100a01d009,0x1065016033036023,0xb003014085004,0x4e9071013a19c1,0x4ea864413ab851,0x4eac6683ad2999],[0x101500b01400a009,0x101101d07f034033,0x49072004047,0x4ea41383acca04,0xeb4663c3acf94e,0xeb4a65c13aa991,20623768],[0x107e088087038004,0x104701100502e08a,36875,0xeb5244c3ad38d3,0x4eb27683ad59d9,61696347],[0x108800b079072004,0x108005500607107a,141,0xeb624503ad78d4,0xeb665603ad5997,0x4eb876c3ada9da],[0x102508800900a004,0x108f08300701108e,45197,0x4eb26603adb956,20636058],[0x104703100d00b004,36869],[0x100b00100a004003,28678]]) (
  TL [[0x103101502200a003,0x7001002,0x4e745001391840],[0x10c403101600a003,0x6033001002,0x4ed250c3ac0940,0x4f0a5203b35905],[0x104e0a302204700a,0x100601f01600902a,0x58028033,0xeb065003aac840,0xebb66183b36886,0x4f0e6303b1798a,62044429],[0x101400b003009002,0x2e031011072,0xebfa5303af884c],[0x106a06501703600a,0x104101600b009058,0x150060c5005011,0xece02183ac2940,0x4f303680019a19,233754],[0x102f01501600a003,0x5033001002,0x4f32108139e140,0x4f3651c13cd142],[0x10a9036016003009,0x76047033,0x4edc7103b389c1,0xecea2603b39891],[0x10c60a9009003002,200721,0xebe61303b3b9c4,0xec765343aff94c,0xecf26503b37952]]))) (TN (TN (
  TL [[0x102e01600900b004,24581,0x4e5c52c139684b],[0x101203800e04a00d,0x100100206b00405c,0x900b06c014011,0xeabe72c3aa5880,0x4e5624413939d0,0x4e4a75013969d1,0xeae685413979d5,0xa05643abaa16,61585755],[0x105a04a05101f020,0x100206400305905c,0x900a022031,0xeaf21103aa6880,0x4e6a13c3ab09cb,0xeafa33c3abd88f,0x4e507403abf90f,0x4e5c7443ab8891,0x4e747643aba912,0xeb0656c3ac09da],[0x101405901100e00b,0x105c00a072071001,36954,0xeb0a560139d197,20570587],[0x104a056057016009,0x1003011001059004,0x5c04b02f047073,0xeae01383ab19ca,0x4e7a14413949cf,0x4e7e3443ac3891,0xeb0c5583ac4911,0xeb1c1603ac5997,0xeb1e6643ac0998,20570522],[0x102701601100900b,0x1058028007071072,376906,0xeaee1483ab2a0a,0xeb1e6503ac1952,0xeb2065c139e195,20582808],[0x100902e002011004,5,20584787],[0x100a009005002003,0x7006071001,0xeb225103aad940,61643081]]) (
  TL [[0x1015058055011016,0x70040010b4,0xeb461043ab2980,0xeb481083ada941,0xec2610c3adb142,0xec5e52c3b1084b,0xec826343b1c84c,0xec846403b1d04f],[0x502e002033011,0x4eb850413aa841,0x4f1a50813c6042,0x4f0e52c13c104b],[0x1007009004011002,16977923,0xec8e13c3b229c4,0xec965403b2494f,62021970],[0x104708e01d00a012,0x101400504c013011,0x160010bf004009,0xec8e21813b2144,0x4f2273c1396986,0x1063440019a10,0x66543b26a12,0x4f046680018998],[0x102a02501f04700a,0x1005001053009051,0x2208f083011031,0xec922183ae4944,0xec9a4341397186,20724122],[0x100100903601100a,0x7207108e,0xec962183adc142],[0x100600b02e005004,7],[0x10c000202e005011,7,20674885]])) (
  TL [[0x100401800e07100d,0x10380110020720a2,0x14009005006013,0x4e4e62c3ae098a,0xeb9683c13b214c,0xeb9a84413b29d1,0x66503ae7a12,0xeba276c0018997],[0x1098071072021020,0x10020030a40990a3,0x901503101f011,0xeb866283ae9843,0xeb92530139418b,0xebaa15c3ae790d,0x4ece35c3aeb897,0x4ed27603aec917,61790683],[0x10a600b07200d004,36977,0x4ed47443aef1ce,0x4ed65603aef897],[0x10a7057072009017,0x100301609800402f,0xa8071047073011,0xeb8e6243ae0148,0x4ed814c139498a,0x4ed815413b6994,0xc26013b4995,0x4ed4268000a998,0xebc246813b70da],[0x102e01600900b004,5,0xebb652c3ae884b],[0x100900b0aa00a004,0x1109a0ab,61806934],[0x108001700b016004,0x10aa07200a0ad034,0x9007006071047,0xebce5343af284d,61819034],[0x100401d00e00a00d,0x10140470050aa01e,0xb01303806c002,0xebca52813b7987,0x4ee073c139698c,0x66840000b1d0,0xebd684800048d1,0x626600001995,61770138]]))) (TN (TN (TN (
  TL [[0x102f019003016009,0x1045036044033047,8,0xea8e8103a9c9c4],[0x102b015008016009,0x104401103304700a,69,0xeaae1483a9da04,61524306],[0x101400900b002004,0x4a00d049,61530564],[0x605501100b,0xeabe12c3aae904,0xeac65383ab094b,0xeaca74c3ab2151],[0x105e04a00d00b004,9,0xead27443ab41cf,0xeada4543ab58d3,61569370],[0x100600500a004003,45063],[0x100502e06900b004,7,0x4e5052c139384b,0x4e54544139494e],[0x4b00900b004,0xeadc3403ab68cf,0xeae25481395852]]) (
  TL [[0x10b006206a01600a,0x1001004086009011,360453,0xec002183adf944,0xec0245413be0d5,0x4ef66683b01999],[0x100901604e01100a,0x1058028006071004,154,0xeb5c50c3ad0043,0xec0665c13bf086,20699544],[0x1036008034004011,0x100b055001071072,9,0xec0e7083b02942,0xec1070c3b03143,0xec167183b04984,0xec1e5483b06852,0xec2425c3b08894,61905370],[0x1008004011009002,0x103100300602b,0xec2a13c3aaea06,61913423],[0x1072018013071012,0x10060010040110b5,0x31003014055005,0xeb826103aaf980,0xec2a2143b06845,0xebca5181393985,0xec367443b0ca0f,0xec3e8483b0ea11,0x4f0476c3b109da],[0x102207107201f051,0x100308107a0a3079,0x55031001004,0xec4610c3ab0980,0xeb866103b12883,0xec2e2143b07845,0xebce5181394185,0xec3e4343b138c9,0xec5625c3b14857,0xec5a45c13c18d7,0xec5e76813c29d8,20724187],[0x10800b8072012011,0x55071004,0xeb8a6103ad1043,0xec647383b08885,0xec6a25c3b199d1,0xec727683b1b958],[0x102f056036017016,0x1055003011079072,0x47073001004009,0xeb685083ab1980,0x4e526103ae3983,0xec7014c3b1d886,0xec801543b1e994,0x4f0a6540038895,0xec8285c0054197,0x2a6600003098,0x4f1426800038d9,0xec8646813c58da]])) (TN (
  TL [[0x100b00100a004003,28677],[0x100100a009004003,0x600500b],[0x109207208a05000b,0x100302e08b004093,0x9047071018005,0xeb6e5303ad598b,20638171],[0x106808a06100900a,0x5800500401606a,0x4eb26303ad994a,0xeb7245413af0d5,0x4eba6683add999],[0x109502700b00900a,0x1006071004096016,0x8d058028007,0xeb6a6283ad6949,0xeb7665c13ae18c,20638104],[0x102e09800d011004,0x109909a009006071,10,0xeb7e5603ade914],[0x109f011004,0xeb8652c3ae084b,0xeb8e5383ae284d,0xeb905443ae3050],[0x10a1017009011004,0x8f00707108e072,0xeb9253413b204d]]) (
  TL [[0x10760bc00a016003,290983,0x4f3a10c3b3d980,0x4f167283b39886,20770968],[0x104707300a033016,0xc700502e085,0x4eda50c3ac5940,61991240],[0x103301d03101600a,0x1058005009065085,20,0xecfa6043ac6940,0xecec21813b5944,0xec7e5283b3f987,0x4f3073c13cf88c],[0x10a802f00a033016,0x602e072,0xeb4c1083ac7940,0xecf22103ade142,0xec826203b02147],[0x101100b009058002,0x6007031003,0x4efc52c3afa84b,0x4efc5303afb04c,0xecda53c3b2c84f]]))) (TN (TN (
  TL [[0x101401500900200b,0x103100501100102e,51,0x4e8c51c13a2847,0x4e8e5283aca988,0x4e905443acb98f,61655507],[0x102e016033002009,0x3107200301100a,0xeb3652013a5947,20603215],[0x103100b009004002,0x1402300d],[0x100d00b009004002,0x49014072,61641155],[0x100504907b00c004,0x7d003016047011,0x4e8a7143acf201,0x4ea274413a81d0,20615515],[0x101107e023004012,0x1047031005002026,0x900b076014,0x4e9671813a31c5,0x4ea876813a99d9,61667675],[0x100b072034004012,0x1055071036002011,0x9049014,0xeb2a8103aca1c3,0xeb4215c3acd9c6,0xeb4676813a9997,20621787],[0x100a011004012009,0x1036003014033047,0xb049083,0x4ea866013a39c4,20621722]]) (
  TL [[0x10c102e015005014,0x1007011001004002,51,0x4e4a5003aa8840,0x4ee05143ae5983,0x4f225283b0c988],[0x102e01603300a005,0x101100100207106c,6,0x4eca50c1397940,61921608],[0x3307102e005,0xeae65003aa9840,0xec9e1103ae6943,0xeca21203b0e947],[0x7100300a005,0xeaea5003aaa840,0xeb9e50c3b29842,0xecaa1183af5944,0xec9a5203b0f947,62044494],[0x101801d07100a014,0x103301501604f047,0x1301106c00b009,0xeaee5003aab840,0xeba26183b2c886,0x4f046303b1098a,0x5034400030cf,0xecae8480002911,0x626600039194],[0x102303100a019003,0x102202e00501f0a5,9,0xecba7043b2d941,0xecc27143b2f945,0xeba652c3abc947,0xec465403b3188f,62036242],[0x1049048003009002,0xa502e011031,0xec4a5343b329c4],[0x103100a01f01a003,0x2e0050210b7,0xecc62103b33980,0xec4e7403b349cb,62040338]])) (
  TL [[0x100202601b02000a,0x100504701f004021,0x2200900b031,0x4e5c6303af394a,0xebb66683af590d],[0x100403700200b00a,0x90710aa041,61808968],[0x100500b02e001004,0x8f007006,20678995],[0x100200a005001003,0x7006004071],[0x102e011004001014,0x103100500208f015,208903,0xebda63c13b9042,0xebde74c13b9951],[0x100400a03302e001,0x6005002016072,0x4eea53c13ba042],[0x1065072035014011,0x107c00b001031076,0x1800508b0040ae,0xebda8283af9085,0x8e330000a9cb,0x665013ba9cc,0x2c76c00050db],[0x107c06501d00a016,0x101403309b001031,17,0xebe821813b8980,20683210]])))
noncomputable def s28_h10 (i : Nat) : List Nat := s28_hT10.get [] i
noncomputable def s28_chk10 (j : Nat) : Bool := stOKF false s28_T s28_t 9 168 s28_st9 (s28_st10 j) (s28_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_0 : sp s28_chk10 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_1 : sp s28_chk10 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_2 : sp s28_chk10 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_3 : sp s28_chk10 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_4 : sp s28_chk10 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_5 : sp s28_chk10 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_6 : sp s28_chk10 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_7 : sp s28_chk10 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_8 : sp s28_chk10 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_9 : sp s28_chk10 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_10 : sp s28_chk10 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_11 : sp s28_chk10 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_12 : sp s28_chk10 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C10_13 : sp s28_chk10 5 104 := span_ok (by decide +kernel)
theorem s28_C10 : sp s28_chk10 109 0 := (range_split s28_C10_0 (range_split s28_C10_1 (range_split s28_C10_2 (range_split s28_C10_3 (range_split s28_C10_4 (range_split s28_C10_5 (range_split s28_C10_6 (range_split s28_C10_7 (range_split s28_C10_8 (range_split s28_C10_9 (range_split s28_C10_10 (range_split s28_C10_11 (range_split s28_C10_12 s28_C10_13)))))))))))))
theorem s28_I10 : LevelNF false s28_T 10 109 s28_st10 := levelStepF s28_B s28_W s28_I9 s28_C10
noncomputable def s28_stT11 : BTree (Nat × Nat) := TN (
  TL [(0x900300200100a,274445),(0x9003008002001,274445),(0x900300200100b,274445),(0x901e003002001,274445),(0xd009003002001,274519),(0xd009003002001,483395),(0x900300200c001,274445),(0x9004003002001,274445)]) (
  TL [(0xd009003002001,274506),(0xd009003002001,589891),(0x900302d002001,274445),(0x6009003002001,274445),(0xd009003002001,274484),(0xd009003002001,405571),(0xd009003002001,311363)])
noncomputable def s28_st11 (i : Nat) : List Nat := getW swAt (s28_stT11.get (0,0) i)
noncomputable def s28_hT11 : BTree (List Nat) := TN (
  TL [[0x2b009004002001,0xea6470c3a989c2,0xea6a8103a999c4,0xea726183a9b9c5,0xea7a53c3a9d84f,0xea825443a9f950,0xea8454c3aa0152,61479252],[0x101104b00b001004,0x700600502e,0xea8a1083a9c880,0xea8e7243aa3043,0xea9672c3aa484b,0xea987303aa504c,0xea9e2383aa69cd,0xeaa613c3aa89ce,0xeaae5403aaa94f,0xeab05483aac951,0xeab65503aad153],[0x100107200902e002,0x7006005,0xeac070c3aae9c1,0xeac67143ab09c4,0xeaca5203aa2946,0xead21303ab3949,0xeada5343ab594c,0xeae25483ab794e,0xeaea5503ab9953],[0x102e00300b00a004,0x7006005001,0xea9661c3ab3043,0xeaf25243abb948,0xeafc13c3abd94a,0xeb027403abf9cf,0xeb0a5483ac19d1,0xeb125503ac3953],[0x102e001097006004,5,0xead01083ab3841,0xeb1851c3ac5946,0xea9a6243ac6988,0xeb2212c3ac794a,0xeb2a1343ac994b,0xeb2e5383ac098d,0xeb046403acb050,0xeb327503acc151],[0x100100b007009004,0x600502e,0xeb3851c3acd946,0xeaa26283ace948,0xeb4252c3acf84b,0xeb066383ad194c,0xeb086443ad214f,61655443],[0x8f07200402e001,0xead410c3ad2980,0xeb527243ad41c8,0xeb5a5483ad59ca,0xeb625503ad7953],[0x102e00a003001011,0x7006005,0xeb6a2083ad9842,0xead810c3aa5982,0xeb165103abc143,0xeb7013c3acd945,0xeb767403adc9cf,0xeb7e5483ade9d1,0xeb865503ae0953]]) (
  TL [[0x102e0b4006001011,5,0xeada1043aa3980,0xeadc1083abc941,0xeb1a60c3abd142,0xeb8e2103ae2844,0xeb3a5143aa6984,0xeb9652c3ae484b,0xeb766343ae684d,0xeb9c1403ae794e,0xeba05443ade190,0xeba67503ae89d3],[0x102e08f007001011,24581,0xeaf65043ab7841,0xeaf85083ab8042,0xebaa2143ac7943,0xebae12c3aa8985,0xebb65303aec94b,0xebb853c3ade98e,0xeba664c3adf191],[0x7106c02e005,0xeaa65003a9d840,0xeb225103aee981,0xebbe6183acf945,0xebae5283ae4949,0xebc67383af09cd,0xebce83c3af2a0e,61819220],[0x103102e00a005003,0x70010a3,0xeaaa5003a9e840,0xebda20c3af5843,0xeb265103abf983,0xebde1203ad0945,0xeb965243adc988,0xebce42c3aec94a,0xebe674c3af89d2,61843796],[0x107202e00a006003,0x7005001,0xeaae5003a9f840,0xeb0c5083ab9042,0xeb026103afb884,0xeb5c11c3ad1945,0xeb766243ae0147,0xebe26403aed94a,0xebf67503afc951],[0x10010a802e007003,5,0xeab25003aa0840,0xeb105083aba042,0xebfa1143acb943,0xeb066143aff885,0xeb8451c3ad8047,0xec021283ae7948,0xebf453c3ade98a,0xec0c1443b01990,0xec0e6483af9991,61856147],[0x1001033058007006,20526,0xeab65003aa1840,0xeb125043aba841,0xeb145083abb042,0xeb326143b04885,0xeb865183ad8846,0xeb8851c3ad9047,0xeba66283ae8988,0xebea52c3af484b,0xebf66383b0398d,0xebf86443b04190]])
noncomputable def s28_h11 (i : Nat) : List Nat := s28_hT11.get [] i
noncomputable def s28_chk11 (j : Nat) : Bool := stOKF false s28_T s28_t 10 109 s28_st10 (s28_st11 j) (s28_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C11_0 : sp s28_chk11 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C11_1 : sp s28_chk11 7 8 := span_ok (by decide +kernel)
theorem s28_C11 : sp s28_chk11 15 0 := (range_split s28_C11_0 s28_C11_1)
theorem s28_I11 : LevelNF false s28_T 11 15 s28_st11 := levelStepF s28_B s28_W s28_I10 s28_C11
noncomputable def s28_stT12 : BTree (Nat × Nat) := 
  TL [(0xd009003002001,67)]
noncomputable def s28_st12 (i : Nat) : List Nat := getW swAt (s28_stT12.get (0,0) i)
noncomputable def s28_hT12 : BTree (List Nat) := 
  TL [[28678,0xea665003a98840,0xea6e5043a9a841,0xea705083a9b042,0xea765103a9c943,0xea7e5143a9e845,0xea805183a9f046,0xea865203aa0947,0xea8e5243aa2849,0xea9652c3aa494a,0xea985343aa514c,61499726]]
noncomputable def s28_h12 (i : Nat) : List Nat := s28_hT12.get [] i
noncomputable def s28_chk12 (j : Nat) : Bool := stOKF false s28_T s28_t 11 15 s28_st11 (s28_st12 j) (s28_h12 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C12 : sp s28_chk12 1 0 := span_ok (by decide +kernel)
theorem s28_I12 : LevelNF false s28_T 12 1 s28_st12 := levelStepF s28_B s28_W s28_I11 s28_C12
theorem s28_L : LowN false s28_R s28_T 13 := lowSearchF s28_B s28_I12 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368756714659965056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 13 := s28_L
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=13) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=12) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79862__k13_aux

theorem PEqualNP.Outside.V_meta_79862__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714659965056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714659965056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79862__k13_aux.upper, PEqualNP.Outside.V_meta_79862__k13_aux.lower⟩
