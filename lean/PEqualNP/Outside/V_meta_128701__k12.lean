import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128701__k12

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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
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
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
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
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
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
        rw [Bool.cond_true] at hv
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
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
  · rw [kept,ite_eq_left rfl,mass_cons]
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
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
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
  dsimp at *; omega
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
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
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
  · rw [hc,Bool.cond_false] at h3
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
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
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
    · simp only [Bool.cond_false,List.mem_cons,ih]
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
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
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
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
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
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
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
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
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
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
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x00000000cccccccc
def w1 : Nat := 0x00000000ff00ff00
def w2 : Nat := 0x00000000ffaaffaa
def w3 : Nat := 0x0000aaaa0000aaaa
def w4 : Nat := 0x0000cccc0000cccc
def w5 : Nat := 0x0000f0f00000f0f0
def w6 : Nat := 0x0000fcfc0000fcfc
def w7 : Nat := 0x0000ff000000ff00
def w8 : Nat := 0x0000fff00000fff0
def w9 : Nat := 0x0000ffff00000000
def w10 : Nat := 0x0000ffff0000cccc
def w11 : Nat := 0x0000ffff0000f0f0
def w12 : Nat := 0x0000ffff0000ff00
def w13 : Nat := 0x000c000c000c000c
def w14 : Nat := 0x00aa00aa00aa00aa
def w15 : Nat := 0x00cc00cc00cc00cc
def w16 : Nat := 0x00f000f000f000f0
def w17 : Nat := 0x00fc00fc00fc00fc
def w18 : Nat := 0x00ff00cc00ff00cc
def w19 : Nat := 0x00ff00ff00000000
def w20 : Nat := 0x00ff00ff00aa00aa
def w21 : Nat := 0x00ff00ff00cc00cc
def w22 : Nat := 0x0a0a0a0a0a0a0a0a
def w23 : Nat := 0x0c0c0c0c0c0c0c0c
def w24 : Nat := 0x0f000f000f000f00
def w25 : Nat := 0x0f0c0f0c0f0c0f0c
def w26 : Nat := 0x0f0f0c0c0f0f0c0c
def w27 : Nat := 0x0f0f0f000f0f0f00
def w28 : Nat := 0x0f0f0f0f00000000
def w29 : Nat := 0x0f0f0f0f0c000c00
def w30 : Nat := 0x0f0f0f0f0c0c0c0c
def w31 : Nat := 0x0f0f0f0f0f000f00
def w32 : Nat := 0x3030303030303030
def w33 : Nat := 0x3300330033003300
def w34 : Nat := 0x3333333300000000
def w35 : Nat := 0x3333333333003300
def w36 : Nat := 0x33ff33ff00000000
def w37 : Nat := 0x5050505050505050
def w38 : Nat := 0x5454545454545454
def w39 : Nat := 0x8888888888888888
def w40 : Nat := 0xa0a0a0a0a0a0a0a0
def w41 : Nat := 0xaa00aa00aa00aa00
def w42 : Nat := 0xaa0aaa0aaa0aaa0a
def w43 : Nat := 0xaaaaaaaaaaaaaaaa
def w44 : Nat := 0xaaaaffffaaaaaaaa
def w45 : Nat := 0xc0c0c0c0c0c0c0c0
def w46 : Nat := 0xc0ccc0ccc0ccc0cc
def w47 : Nat := 0xcc00cc00cc00cc00
def w48 : Nat := 0xcc00cc00ff00ff00
def w49 : Nat := 0xcc00cccccc00cc00
def w50 : Nat := 0xcc88cc88ffaaffaa
def w51 : Nat := 0xccc0ccc0ccc0ccc0
def w52 : Nat := 0xcccc0000cccccccc
def w53 : Nat := 0xcccc00cccccc00cc
def w54 : Nat := 0xcccccc00cccccc00
def w55 : Nat := 0xcccccccc00000000
def w56 : Nat := 0xcccccccc00cc00cc
def w57 : Nat := 0xcccccccccc00cc00
def w58 : Nat := 0xcccccccccccccccc
def w59 : Nat := 0xccccccccffaaffaa
def w60 : Nat := 0xccccffffcccccccc
def w61 : Nat := 0xccfcccfcccfcccfc
def w62 : Nat := 0xeeeeeeeeeeeeeeee
def w63 : Nat := 0xf0f0f0f0f000f000
def w64 : Nat := 0xf0f0f0f0f0f0f0f0
def w65 : Nat := 0xf0f0f0f0fff0fff0
def w66 : Nat := 0xf0f0fffff0f0f0f0
def w67 : Nat := 0xf0fcf0fcf0fcf0fc
def w68 : Nat := 0xf3f0f3f0f3f0f3f0
def w69 : Nat := 0xf3f3f3f300000000
def w70 : Nat := 0xfcf0fcf0fcf0fcf0
def w71 : Nat := 0xfcfc0000fcfcfcfc
def w72 : Nat := 0xfcfcfcfc00000000
def w73 : Nat := 0xfcfcfcfcfcfcfcfc
def w74 : Nat := 0xff000000ff00ff00
def w75 : Nat := 0xff00ff0000000000
def w76 : Nat := 0xff00ff00ff00ff00
def w77 : Nat := 0xff00ffffff00ff00
def w78 : Nat := 0xff0fff0fff00ff00
def w79 : Nat := 0xff33ff33ff00ff00
def w80 : Nat := 0xffaa0000ffaaffaa
def w81 : Nat := 0xffaaffaaffaaffaa
def w82 : Nat := 0xffbbffbbffaaffaa
def w83 : Nat := 0xffccffccffccffcc
def w84 : Nat := 0xfff0fff0fff0fff0
def w85 : Nat := 0xffff000000000000
def w86 : Nat := 0xffff000000550000
def w87 : Nat := 0xffff0000ff000000
def w88 : Nat := 0xffff0000ff00ff00
def w89 : Nat := 0xffff0000ffff0000
def w90 : Nat := 0xffff0000ffffcccc
def w91 : Nat := 0xffff0000ffffff00
def w92 : Nat := 0xffff0000ffffffaa
def w93 : Nat := 0xffff030300000000
def w94 : Nat := 0xffff0f00ffff0f00
def w95 : Nat := 0xffff333300000000
def w96 : Nat := 0xffffcc00cc00cc00
def w97 : Nat := 0xffffcc00ffffcc00
def w98 : Nat := 0xffffcccc00000000
def w99 : Nat := 0xffffccccffffcccc
def w100 : Nat := 0xffffff00ffffff00
def w101 : Nat := 0xffffffff00000000
def w102 : Nat := 0xffffffff0000cccc
def w103 : Nat := 0xffffffffaaaaaaaa
def w104 : Nat := 0xffffffffcc00cc00
def w105 : Nat := 0xffffffffcccccccc
def w106 : Nat := 0xffffffffeeaaeeaa
def w107 : Nat := 0xfffffffff0f0f0f0
def w108 : Nat := 0xffffffffff00ff00
def w109 : Nat := 0xffffffffffaaffaa
def w110 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,11,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RN (RL (3,2)) (RL (3,6))) (RL (3,7))) (RN (RN (RL (3,1)) (RL (4,2))) (RL (3,5)))) (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (4,6))) (RN (RL (4,5)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w39,w62,w64],[2,5,8]),([w43,w58,0xf2f2f2f2f2f2f2f2],[10,1,3,2,5]),([w43,w58,0xd0d0d0d0d0d0d0d0],[6,3,1,9,2]),([w43,w58,0xf4f4f4f4f4f4f4f4],[11,3,1,2,5]),([w43,0xb0b0b0b0b0b0b0b0,w58],[1,4,5,2]),([w43,0xecececececececec,w64],[6,3,1,7,2]),([0x4c4c4c4c4c4c4c4c,w43,w64],[4,1,3,7,2]),([w43,0xc8c8c8c8c8c8c8c8,w64],[4,3,5,2,8]),([0x3232323232323232,w43,w64],[8,4,3,6]),([w22,w37,w58],[6,3,9]),([w58,0xeaeaeaeaeaeaeaea,w64],[4,1,3,7,2]),([0x2a2a2a2a2a2a2a2a,w58,w64],[4,1,3,7,2]),([0xa8a8a8a8a8a8a8a8,w58,w64],[4,1,7,2,5]),([w38,w58,w64],[8,6,1,4]),([w23,w32,w43],[4,1,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I1 s0_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G3x0 : List StP := [([w39,w43,w58,w64],[2,5,1,3,6,4,0]),([w43,w58,w62,w64],[2,5,1,3,4,6,0]),([0x2222222222222222,w43,w58,w64],[5,2,4,3,6,1,8,0]),([0x4444444444444444,w43,w58,w64],[5,2,1,6,4,3,8,0]),([w40,w43,w58,w64],[3,6,4,5,9,2,1,0]),([w43,w58,w64,0xfafafafafafafafa],[3,6,4,9,5,1,2,0]),([w22,w43,w58,w64],[6,3,1,5,2,4,0]),([w37,w43,w58,w64],[3,6,4,2,1,5,0]),([w43,w45,w58,w64],[1,4,6,5,7,2,3,0]),([w43,w58,w64,w73],[4,1,7,6,5,3,2,0]),([w23,w43,w58,w64],[4,1,3,5,2,6,0]),([w32,w43,w58,w64],[1,4,6,2,3,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := rfl
noncomputable def s0_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s0_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LN (LN (LN (LN (LN (LN (LL s0_B s0_W s0_I2 s0_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s0_G4x0 : List StP := [([w43,w58,w64],[4,1,6,3,2,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G4x0_ok : K true s0_T s0_t 3 s0_D3 s0_G4x0 = true := rfl
noncomputable def s0_D4 : BTree StP := (BL s0_G4x0)
theorem s0_I4 : LevelNT true s0_T 4 s0_D4 := (LL s0_B s0_W s0_I3 s0_G4x0_ok)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearchT s0_B s0_I4 0 rfl
def s1_T : Nat := 0x0242024202420242
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000ff,5,[1,2,0]) := mkSlice (w := 0) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 6 := lowProjected (k := 5) s1_B s1_slice (by decide)
def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  intro q h; cases h
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0 : List StP := [([w43,w58,w64],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G2x0_ok : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_G2x0_ok)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 0 rfl
def s3_T : Nat := 0x88a088a088a088a0
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s3_B s2_B s2_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0xa8aca8aca8aca8ac
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s4_B s2_B s2_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x88f088f088f088f0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s5_B s2_B s2_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x8ad08ad08ad08ad0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x0000000000003333,5,[0,3,2]) := mkSlice (w := 0) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 6 := lowProjected (k := 5) s6_B s6_slice (by decide)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  intro q h; cases h
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP := [([w43,w58,w64],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G2x0_ok : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
noncomputable def s7_D2 : BTree StP := (BL s7_G2x0)
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_G2x0_ok)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 0 rfl
def s8_T : Nat := 0x02ee02ee02ee02ee
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s8_B s7_B s7_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0xa8acb80ca8acb80c
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,2,10),(4,5,21)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x0000000055555555,6,[1,2,3,4]),(0x0000000033333333,4,[2,0,3,4]),(0x00000000ff00ff00,4,[0,2,1,4]),(0x0000000000ff00ff,4,[0,4,1,2]),(0x000000000000ffff,6,[3,0,1,2]),(0x00000000f0f0f0f0,4,[0,3,4,1]),(0x0000000030303030,3,[0,3,4]),(0x00000000cccccccc,4,[2,3,4,0]),(0x00000000ffff0000,4,[0,1,2,3]),(0x0000000000ff0000,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s9_B s1_B s1_L rfl,mkSlice (w := 0) s9_B s3_B s3_L rfl,mkSlice (w := 8) s9_B s4_B s4_L rfl,mkSlice (w := 0) s9_B s5_B s5_L rfl,mkSlice (w := 0) s9_B s6_B s6_L rfl,mkSlice (w := 4) s9_B s4_B s4_L rfl,mkSlice (w := 4) s9_B s2_B s2_L rfl,phaseSlice (w := 2) (flip := true) s8_B s8_L rfl,mkSlice (w := 16) s9_B s4_B s4_L rfl,mkSlice (w := 16) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(1,0,3),(2,4,1)]))) (RL (4,[(3,0,2)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(3,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (4,[(2,0,3)]))) (RL (0,[(1,0,2)]))) (RN (RL (0,[(2,0,1)])) (RL (0,[(0,1,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,2)]))) (RL (8,[]))) (RN (RL (4,[])) (RL (4,[(2,0,2)])))) (RN (RN (RL (5,[])) (RL (4,[(1,0,2)]))) (RN (RL (4,[(0,0,2),(3,4,3)])) (RL (4,[(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,1)])) (RL (4,[(1,0,3)]))) (RL (4,[(0,0,2),(1,4,3)]))) (RN (RL (7,[])) (RL (4,[(3,0,3),(1,4,2)])))) (RN (RN (RN (RL (4,[(0,2,3)])) (RL (0,[(2,1,3)]))) (RL (4,[(1,0,2),(0,4,3)]))) (RN (RL (4,[(2,2,3)])) (RL (4,[(3,0,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,1,2)]))) (RL (4,[(0,0,2)]))) (RN (RL (4,[(1,2,3)])) (RL (9,[])))) (RN (RN (RL (6,[])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(1,1,2)])))))))
def s9_t : Tabs := (38,60,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (11,10)) (RL (29,28))) (RN (RL (15,7)) (RL (15,4)))) (RN (RN (RL (23,7)) (RL (27,25))) (RN (RL (11,7)) (RL (21,16))))) (RN (RN (RN (RL (21,20)) (RL (13,8))) (RN (RL (3,1)) (RL (18,28)))) (RN (RN (RL (21,5)) (RL (3,17))) (RL (12,10))))) (RN (RN (RN (RN (RL (2,0)) (RL (2,26))) (RN (RL (18,16)) (RL (18,6)))) (RN (RN (RL (12,4)) (RL (2,7))) (RN (RL (2,16)) (RL (23,22))))) (RN (RN (RN (RL (2,6)) (RL (15,5))) (RN (RL (2,22)) (RL (19,16)))) (RN (RN (RL (18,26)) (RL (13,4))) (RL (2,8)))))) (RN (RN (RN (RN (RN (RL (12,28)) (RL (2,14))) (RN (RL (3,7)) (RL (18,0)))) (RN (RN (RL (13,5)) (RL (29,25))) (RN (RL (29,9)) (RL (23,17))))) (RN (RN (RN (RL (2,10)) (RL (13,9))) (RN (RL (11,1)) (RL (19,1)))) (RN (RN (RL (18,22)) (RL (11,25))) (RL (21,1))))) (RN (RN (RN (RN (RL (12,14)) (RL (12,0))) (RN (RL (21,17)) (RL (18,20)))) (RN (RN (RL (15,14)) (RL (3,5))) (RN (RL (3,0)) (RL (27,17))))) (RN (RN (RN (RL (12,8)) (RL (18,10))) (RN (RL (2,4)) (RL (21,7)))) (RN (RN (RL (11,9)) (RL (15,1))) (RL (15,9))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0 : List StP := [([w5,w43,w61,w64,w76],[1,3,4,6,39,12,24,28]),([w5,0x00cc00fc00cc00fc,w43,w58,w64],[6,1,11,22,4,12,7,47])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G4x0_ok : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
noncomputable def s9_D4 : BTree StP := (BL s9_G4x0)
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_G4x0_ok)
noncomputable def s9_G5x0 : List StP := [([w38,w58,w64,w76,w89],[28,5,1,18,10,15,13,4,14,2,37,9,55,67]),([w16,w43,w58,w73,w76,w89],[1,2,5,29,8,6,7,20,25,51,37,3,53,56,26,35,63,65]),([w43,w58,w64,0xfc00fc00fc00fc00,w89],[3,5,1,7,6,2,10,20,9,4,21,19,15,67,65]),([w17,w43,w58,w64,w89],[6,1,5,22,36,2,14,9,10,4,15,18,60,64,67]),([w23,w33,w43,w64,w76,w89],[2,1,33,6,8,13,3,16,24,22,27,32,4,11,49,48,30]),([w16,w32,w43,w58,w76,w89],[1,5,9,2,7,6,8,3,58,25,29,36,22,75]),([w43,w58,w70,w76,w89],[3,5,7,11,2,1,9,8,25,29,18,14,21,19,67,78]),([0x30f030f030f030f0,w43,w58,w76,w89],[1,6,9,7,5,2,3,8,14,10,16,15,18,19,68]),([w43,w58,0xf0c0f0c0f0c0f0c0,w64,w76,w89],[3,1,6,2,4,17,12,13,28,27,7,30,82]),([w43,0xc0f0c0f0c0f0c0f0,w58,w64,w76,w89],[1,3,6,2,17,12,13,8,28,4,7,29,22,27,26,86]),([0x5550555055505550,w58,w64,w76,w89],[3,5,1,43,10,13,4,8,2,9,57,11,17,19,67,93]),([w43,w61,w64,w76,w89],[3,33,24,6,2,1,13,39,4,8,52,21,44,5,19,15,70,86,0]),([w43,0xcc0ccc0ccc0ccc0c,w64,w76,w89],[1,6,5,3,8,2,13,20,10,4,19,15,21,68])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
noncomputable def s9_G5x1 : List StP := [([w6,w43,w58,w64,w76],[2,5,1,50,14,15,10,4,9,26,7,54,71]),([w8,w43,w58,w64,w76],[2,5,1,3,23,38,35,10,16,9,4,71])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x1_ok : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
noncomputable def s9_G5x2 : List StP := [([w5,w43,w58,0xccccfcfcccccfcfc,w64,w76],[1,11,5,6,30,23,12,4,2,7,88,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x2_ok : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
noncomputable def s9_G5x3 : List StP := [([w43,w58,w64,w76,0xffff0c0cffff0c0c],[27,5,23,38,6,10,2,12,4,9,45,1,74]),([w43,w58,w64,w76,w97],[1,40,9,7,10,2,3,46,5,8,14,18,68,79]),([w5,w43,w58,w64,w76,w83],[1,5,2,30,13,23,16,6,4,7,17,31,3,11]),([w5,w16,w43,w58,w64,w76],[4,1,5,2,13,3,8,23,6,68,0]),([w43,w58,w64,w76,w94],[3,5,7,26,11,2,12,9,16,40,1,10,4,97])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x3_ok : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
noncomputable def s9_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s9_G5x0) (BL [])) (BL [])) (BL s9_G5x1)) (BL s9_G5x2)) (BL [])) (BL s9_G5x3))
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_G5x0_ok) levelEmpty) levelEmpty) (LL s9_B s9_W s9_I4 s9_G5x1_ok)) (LL s9_B s9_W s9_I4 s9_G5x2_ok)) levelEmpty) (LL s9_B s9_W s9_I4 s9_G5x3_ok))
noncomputable def s9_G6x0 : List StP := [([w43,w45,w58,w64,w76,w89],[1,6,9,5,8,2,3,17,20,12,16,15,4,7,24,19,68,62,66,64,65]),([w43,w58,w64,w73,w76,w89],[1,6,9,5,7,2,4,24,3,8,14,68,69,72,70,65,64,0]),([w23,w43,w58,w64,w76,w89],[12,11,2,15,4,8,5,20,9,1,3,7,32,67,73,74,63,64,65,0]),([w32,w43,w58,w64,w76,w89],[1,6,9,5,2,7,3,10,14,15,4,8,18,32,68,70,0]),([w43,w47,w58,w64,w76,w89],[1,7,9,5,2,3,11,8,10,16,6,31,14,68,80,76,65,0]),([w43,w58,w64,w76,w83,w89],[5,1,7,2,20,6,4,13,41,17,8,15,31,3,11,70,83,81,63,65,67,0]),([w15,w43,w58,w64,w76,w89],[1,9,59,8,14,2,4,11,10,41,3,6,18,22,68,77,84,65,83]),([w33,w43,w58,w64,w76,w89],[8,1,33,13,3,2,18,6,21,17,16,11,22,88,70,85,67,87,0]),([w43,w58,0xf000f000f000f000,w64,w76,w89],[12,4,7,2,21,9,20,6,5,1,8,25,88,68,89,70,90,91]),([w43,w58,w64,w76,w84,w89],[1,3,5,17,8,9,2,4,42,11,25,7,6,68,94,92,65,90,0]),([w16,w43,w58,w64,w76,w89],[1,5,3,2,9,8,6,42,4,21,19,7,34,64,90,68,95,70,91,0]),([w24,w43,w58,w64,w76,w89],[12,3,2,7,20,16,9,11,1,5,4,17,8,6,34,65,97,67,96,70,63,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G6x0_ok : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
noncomputable def s9_G6x1 : List StP := [([w5,w43,w58,w64,w76],[1,3,6,10,4,13,5,23,26,2,9,12,98,68,88,71,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G6x1_ok : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
noncomputable def s9_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s9_G6x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL s9_G6x1))
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_G6x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) (LL s9_B s9_W s9_I5 s9_G6x1_ok))
noncomputable def s9_G7x0 : List StP := [([w43,w58,w64,w76,w89],[3,5,1,7,6,2,10,8,4,9,14,71,61,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G7x0_ok : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
noncomputable def s9_D7 : BTree StP := (BL s9_G7x0)
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_G7x0_ok)
theorem s9_L : LowN true s9_R s9_T 8 := lowSearchT s9_B s9_I7 0 rfl
def s10_T : Nat := 0x03ca03ca03ca03ca
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x0000000000005555,5,[1,2,3]) := mkSlice (w := 0) s10_B s0_B s0_L rfl
theorem s10_L : LowN true s10_R s10_T 6 := lowProjected (k := 5) s10_B s10_slice (by decide)
def s11_T : Nat := 0x000a55cc000a55cc
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,0,8),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x000000000f0f0f0f,6,[1,0,4,3]) := mkSlice (w := 0) s11_B s10_B s10_L rfl
theorem s11_L : LowN true s11_R s11_T 7 := lowProjected (k := 6) s11_B s11_slice (by decide)
def s12_T : Nat := 0x002e002e002e002e
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s12_B s7_B s7_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0xacfcacfcacfcacfc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s13_B s7_B s7_L rfl
theorem s13_L : LowN true s13_R s13_T 4 := lowProjected (k := 3) s13_B s13_slice (by decide)
def s14_T : Nat := 0xaaaaacfcaaaaacfc
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x0000000055555555,4,[1,2,3,4]),(0x00000000000f000f,3,[0,1,4]),(0x000000000000ffff,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s12_B s12_L rfl,mkSlice (w := 0) s14_B s2_B s2_L rfl,mkSlice (w := 0) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s14_t : Tabs := (3,13,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (3,1)) (RL (10,26))) (RN (RL (5,1)) (RL (17,16)))) (RN (RN (RL (4,12)) (RL (15,14))) (RL (10,8)))) (RN (RN (RN (RL (4,0)) (RL (13,12))) (RL (6,14))) (RN (RN (RL (4,20)) (RL (17,1))) (RL (10,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0 : List StP := [([w43,w58,w64,w76,w89],[10,7,4,2,3,9,1,13,8,11,12,5,6,15,16,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0xeee2eee2eee2eee2
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x00000000000000ff,3,[2,0,1]) := mkSlice (w := 0) s15_B s2_B s2_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x028a028a028a028a
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x000000000000aaaa,3,[3,2,1]) := phaseSlice (w := 1) (flip := true) s2_B s2_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0xaaccf0ccaaccf0cc
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,8,12),(3,2,10),(4,9,25)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x00000000aaaaaaaa,4,[1,3,2,4]),(0x00000000cccccccc,4,[3,4,2,0]),(0x0000000033333333,4,[3,0,2,4]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x0000000000005555,3,[2,1,3]),(0x000000000f0f0000,3,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s17_B s15_B s15_L rfl,phaseSlice (w := 2) (flip := true) s16_B s16_L rfl,mkSlice (w := 0) s17_B s3_B s3_L rfl,mkSlice (w := 4) s17_B s13_B s13_L rfl,mkSlice (w := 0) s17_B s2_B s2_L rfl,mkSlice (w := 16) s17_B s2_B s2_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (3,[]))))
def s17_t : Tabs := (6,9,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (3,1)) (RL (27,26))) (RL (13,9))) (RN (RL (12,4)) (RL (25,9)))) (RN (RN (RL (3,11)) (RL (14,10))) (RN (RL (12,28)) (RL (25,24))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0 : List StP := [([w43,w58,w64,w76,w89],[1,5,2,3,8,4,7,6,9,14,15,10,11,12,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x0_ok : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
noncomputable def s17_D5 : BTree StP := (BL s17_G5x0)
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_G5x0_ok)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 0 rfl
def s18_T : Nat := 0x0aca0aca0aca0aca
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s18_B s2_B s2_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0xeacaeacaeacaeaca
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s19_B s2_B s2_L rfl
theorem s19_L : LowN true s19_R s19_T 4 := lowProjected (k := 3) s19_B s19_slice (by decide)
def s20_T : Nat := 0x000aeaca000aeaca
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,6,22)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x0000000033333333,4,[0,3,2,4]),(0x00000000aaaaaaaa,4,[4,2,3,1]),(0x00000000cccccccc,4,[0,2,3,4]),(0x0000000022222222,3,[4,2,3]),(0x0000000000ff00ff,4,[0,1,2,4]),(0x0000000000cc00cc,3,[0,2,4]),(0x000000000000ffff,4,[0,1,2,3]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s16_B s16_L rfl,phaseSlice (w := 1) (flip := true) s4_B s4_L rfl,mkSlice (w := 2) s20_B s8_B s8_L rfl,phaseSlice (w := 1) (flip := true) s2_B s2_L rfl,mkSlice (w := 0) s20_B s18_B s18_L rfl,mkSlice (w := 2) s20_B s7_B s7_L rfl,mkSlice (w := 0) s20_B s19_B s19_L rfl,mkSlice (w := 0) s20_B s2_B s2_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (7,[])))))
def s20_t : Tabs := (8,53,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (3,21))) (RN (RL (6,20)) (RL (6,23)))) (RN (RN (RL (13,12)) (RL (14,8))) (RL (6,10)))) (RN (RN (RN (RL (6,22)) (RL (11,25))) (RN (RL (14,10)) (RL (19,25)))) (RN (RN (RL (9,0)) (RL (3,0))) (RL (1,8))))) (RN (RN (RN (RN (RL (9,25)) (RL (9,5))) (RN (RL (7,23)) (RL (7,21)))) (RN (RN (RL (6,2)) (RL (1,23))) (RL (14,2)))) (RN (RN (RN (RL (17,25)) (RL (14,0))) (RL (1,4))) (RN (RN (RL (1,2)) (RL (3,25))) (RL (13,8)))))) (RN (RN (RN (RN (RN (RL (6,4)) (RL (6,8))) (RN (RL (6,5)) (RL (7,20)))) (RN (RN (RL (17,21)) (RL (17,0))) (RL (9,8)))) (RN (RN (RN (RL (1,5)) (RL (13,4))) (RL (14,12))) (RN (RN (RL (17,16)) (RL (3,2))) (RL (1,21))))) (RN (RN (RN (RN (RL (13,5)) (RL (9,12))) (RN (RL (13,29)) (RL (17,22)))) (RN (RN (RL (7,5)) (RL (1,27))) (RL (17,23)))) (RN (RN (RN (RL (6,12)) (RL (14,4))) (RL (1,25))) (RN (RN (RL (6,0)) (RL (6,18))) (RL (19,27))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w42,w45,w76,w89],[1,16,5,3,52,29,13,34,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
noncomputable def s20_G4x0 : List StP := [([w22,w41,w58,w64,w89],[7,5,3,2,38,1,15,23,53,16,57]),([w3,w14,w58,w64,w89],[4,12,6,14,10,2,11,19,17,57]),([w14,w32,w43,w64,w89],[5,2,16,28,12,20,1,4,24,6]),([w43,w45,w76,w84,w89],[1,5,3,26,2,18,35,34,16,7,6,30]),([w16,w43,w45,w76,w89],[1,2,5,3,41,23,35,18,29,13,0]),([w8,w43,w58,w64,w76],[1,5,3,30,24,15,45,31,26,33,43,47,44,25]),([w42,w58,w64,w76,w89],[1,11,5,3,2,15,23,29,13,8,40,25,27,0]),([0x00ff00f000ff00f0,w43,w58,w64,w89],[1,4,2,27,10,14,5,24,8,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_ok : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_G4x1 : List StP := [([w43,w64,w76,w89,0xffffc0c0ffffc0c0],[1,6,7,4,10,31,13,50,17,18,2,3]),([w43,0xf0f03030f0f03030,w64,w76,w89],[1,4,20,9,3,2,42,6,8,16,39,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x1_ok : K true s20_T s20_t 3 s20_D3 s20_G4x1 = true := rfl
noncomputable def s20_G4x2 : List StP := [([w14,w43,w64,w89,w99],[11,6,17,51,2,12,1,33,3]),([w43,w64,w76,w89,0xffff3030ffff3030],[1,16,4,10,14,7,9,2,8,17]),([w43,0xf0f0c0c0f0f0c0c0,w64,w76,w89],[1,17,3,4,2,6,18,31,13,16,8,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x2_ok : K true s20_T s20_t 3 s20_D3 s20_G4x2 = true := rfl
noncomputable def s20_D4 : BTree StP := (BN (BN (BL s20_G4x0) (BL s20_G4x1)) (BL s20_G4x2))
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LN (LN (LL s20_B s20_W s20_I3 s20_G4x0_ok) (LL s20_B s20_W s20_I3 s20_G4x1_ok)) (LL s20_B s20_W s20_I3 s20_G4x2_ok))
noncomputable def s20_G5x0 : List StP := [([w40,w43,w58,w64,w76,w89],[2,7,5,3,12,4,19,11,1,9,6,23,13,8,57]),([w22,w43,w58,w64,w76,w89],[2,4,5,3,7,9,11,1,18,8,57,56,0]),([w41,w43,w58,w64,w89],[5,11,32,4,2,3,1,10,13,14,57,59,0]),([w14,w43,w58,w64,w89],[11,5,32,4,2,10,12,19,13,3,1,38,57,58,0]),([w14,w43,w58,w64,w76,w89],[2,11,5,3,6,12,19,1,4,26,13,8,40,25,27,58]),([w3,w43,w58,w64,w76,w89],[2,11,7,6,4,12,5,14,1,19,49,8,10,57,0]),([w43,w45,w64,w76,w89],[5,3,1,6,4,7,2,9,22,10,18,14,16,57,56,0]),([w32,w43,w64,w76,w89],[9,20,41,28,7,14,4,2,5,3,12,6,59,54,0]),([w43,w58,w64,w76,w84,w89],[1,5,2,3,26,21,4,15,36,8,25,6,7,54,56,60,0]),([w16,w43,w58,w64,w76,w89],[1,22,3,5,2,21,7,6,4,15,36,13,27,55,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_ok : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
noncomputable def s20_G5x1 : List StP := [([w43,w64,w76,w89,w99],[9,14,21,22,6,4,17,37,12,7,3,61,56,0]),([w4,w43,w64,w76,w89],[21,22,3,9,46,4,7,20,17,14,61,57,0]),([w43,w58,w64,w76,w89,0xfffff0f0fffff0f0],[1,2,4,9,5,10,20,15,28,8,7,48,6,3,54,56,58,0]),([w5,w43,w58,w64,w76,w89],[1,2,7,4,9,3,10,6,5,15,42,28,8,37,30,54,56])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x1_ok : K true s20_T s20_t 4 s20_D4 s20_G5x1 = true := rfl
noncomputable def s20_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s20_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL s20_G5x1))
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I4 s20_G5x1_ok))
noncomputable def s20_G6x0 : List StP := [([w43,w58,w64,w76,w89],[1,2,11,4,5,3,32,10,9,12,14,22,21,61,56,54,55,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G6x0_ok : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
noncomputable def s20_D6 : BTree StP := (BL s20_G6x0)
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LL s20_B s20_W s20_I5 s20_G6x0_ok)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchT s20_B s20_I6 0 rfl
def s21_T : Nat := 0x88aaddf088aaddf0
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x000000000f0f0f0f,6,[0,1,3,4]) := mkSlice (w := 0) s21_B s6_B s6_L rfl
theorem s21_L : LowN true s21_R s21_T 7 := lowProjected (k := 6) s21_B s21_slice (by decide)
def s22_T : Nat := 0xaafcaafcaafcaafc
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s22_B s2_B s2_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0xeeeefff0eeeefff0
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000ff00ff,4,[2,4,0,1]) := mkSlice (w := 0) s23_B s15_B s15_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0xaaacaaacaaacaaac
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s24_B s2_B s2_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0x8888fff08888fff0
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000ff00ff,4,[0,1,2,4]) := mkSlice (w := 0) s25_B s5_B s5_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def stop_T : Nat := 0xf0f0c0ccf3aaf3aa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,10,14),(3,0,8),(4,34,50),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,8,[2,3,5,1,4]),(0x0f0f0f0f0f0f0f0f,7,[1,0,4,3,5]),(0xcccccccccccccccc,6,[2,0,5,4,3]),(0x00000f0f00000f0f,6,[0,1,5,3]),(0x00ff00ff00ff00ff,6,[2,0,1,5,4]),(0xaaaaaaaaaaaaaaaa,7,[5,3,1,4,2]),(0x00cc00cc00cc00cc,4,[2,0,5,4]),(0xffff0000ffff0000,6,[2,0,3,1,5]),(0x0055005500550055,4,[5,2,1,4]),(0x0000ffff0000ffff,7,[1,2,0,3,5]),(0xaaaaaaaa00000000,4,[2,1,4,3]),(0x5555555500000000,4,[2,1,4,3]),(0x0033003300330033,4,[2,4,0,5]),(0x3333000033330000,4,[2,0,3,5]),(0x5500550055005500,4,[5,1,4,2]),(0x00f000f000f000f0,4,[0,5,1,4]),(0x0033000000330000,3,[2,0,5]),(0x3030303030303030,4,[4,0,3,5]),(0x0055005500000000,3,[2,1,4]),(0x0000000f0000000f,3,[1,0,5]),(0x0000550000005500,3,[5,1,2]),(0xf0f0f0f0f0f0f0f0,5,[1,4,0,3,5]),(0x000f000f000f000f,4,[0,1,5,4]),(0x0505050505050505,6,[3,1,5,4]),(0x0000000000000f0f,3,[0,3,1]),(0xaa00aa00aa00aa00,4,[5,1,4,2]),(0x000000000000ffff,4,[2,0,3,1]),(0x000000000000cccc,3,[2,0,3]),(0x00000000ffff0000,4,[2,0,3,1]),(0x0000cccc0000cccc,4,[2,0,5,3]),(0x0000555500005555,6,[1,2,3,5]),(0xcccc0000cccc0000,4,[2,0,3,5]),(0x3333333333333333,5,[2,4,0,3,5]),(0x0c0c0c0c0c0c0c0c,4,[0,5,4,3]),(0x0000f0f00000f0f0,4,[1,0,3,5]),(0x0f0f00000f0f0000,4,[0,3,1,5]),(0x1111111111111111,4,[2,4,3,5]),(0x5050505050505050,4,[3,5,1,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s9_B s9_L rfl,mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 2) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s10_B s10_L rfl,mkSlice (w := 0) stop_B s17_B s17_L rfl,phaseSlice (w := 1) (flip := true) s20_B s20_L rfl,mkSlice (w := 2) stop_B s13_B s13_L rfl,mkSlice (w := 16) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,mkSlice (w := 33) stop_B s4_B s4_L rfl,mkSlice (w := 32) stop_B s4_B s4_L rfl,mkSlice (w := 0) stop_B s5_B s5_L rfl,mkSlice (w := 16) stop_B s22_B s22_L rfl,phaseSlice (w := 8) (flip := true) s8_B s8_L rfl,mkSlice (w := 4) stop_B s15_B s15_L rfl,mkSlice (w := 16) stop_B s2_B s2_L rfl,mkSlice (w := 4) stop_B s22_B s22_L rfl,mkSlice (w := 32) stop_B s2_B s2_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,phaseSlice (w := 8) (flip := true) s7_B s7_L rfl,mkSlice (w := 4) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,mkSlice (w := 0) stop_B s7_B s7_L rfl,phaseSlice (w := 9) (flip := true) s8_B s8_L rfl,mkSlice (w := 0) stop_B s13_B s13_L rfl,mkSlice (w := 2) stop_B s2_B s2_L rfl,mkSlice (w := 16) stop_B s13_B s13_L rfl,mkSlice (w := 2) stop_B s22_B s22_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 18) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 2) stop_B s12_B s12_L rfl,mkSlice (w := 4) stop_B s22_B s22_L rfl,mkSlice (w := 16) stop_B s12_B s12_L rfl,mkSlice (w := 0) stop_B s5_B s5_L rfl,mkSlice (w := 4) stop_B s15_B s15_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,3,4),(0,5,2)]))) (RL (3,[(1,0,2)]))) (RN (RN (RL (1,[(1,1,3),(2,5,4)])) (RL (0,[(0,2,4),(1,5,1)]))) (RL (3,[(2,1,3)])))) (RN (RN (RN (RL (15,[])) (RL (0,[(2,2,4),(3,2,3)]))) (RL (0,[(3,1,3),(0,5,2)]))) (RN (RN (RL (5,[(2,1,4),(3,5,2)])) (RL (1,[(1,3,4),(2,5,2)]))) (RL (0,[(2,2,4),(3,0,3)]))))) (RN (RN (RN (RN (RL (0,[(1,0,3),(2,5,4)])) (RL (0,[(0,2,3),(1,2,3)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (0,[(0,2,4)])) (RL (0,[(2,2,4),(1,1,2),(0,6,3)]))) (RL (1,[(3,2,4)])))) (RN (RN (RN (RL (0,[(3,1,3),(0,2,4)])) (RL (0,[(3,0,1),(1,5,4)]))) (RL (0,[(3,0,1),(1,5,2)]))) (RN (RL (0,[(1,1,4)])) (RL (9,[(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,3),(1,5,0)])) (RL (1,[(2,0,2),(3,5,4),(1,3,6)]))) (RL (0,[(3,0,3),(0,2,4)]))) (RN (RN (RL (0,[(2,2,3)])) (RL (3,[(0,2,3)]))) (RL (3,[(2,1,2)])))) (RN (RN (RN (RL (7,[(0,2,3),(1,1,2)])) (RL (3,[(3,2,3)]))) (RL (3,[(2,0,2)]))) (RN (RN (RL (0,[(1,0,2)])) (RL (1,[(3,2,4),(1,5,1)]))) (RL (3,[(0,1,3),(1,4,2)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(2,2,4),(1,2,3),(2,6,0)]))) (RL (0,[(2,1,3),(3,5,2)]))) (RN (RN (RL (5,[(1,1,4)])) (RL (0,[(0,2,4),(1,1,2),(2,6,3)]))) (RL (3,[(1,1,2)])))) (RN (RN (RN (RL (5,[(3,1,2),(2,0,3)])) (RL (9,[(1,1,4)]))) (RL (1,[]))) (RN (RL (0,[(2,1,2),(2,2,4)])) (RL (1,[(2,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(0,2,3)])) (RL (0,[(2,3,4),(1,5,1)]))) (RL (26,[]))) (RN (RN (RL (5,[(2,2,3),(3,5,0)])) (RL (0,[(2,1,4),(3,5,2)]))) (RL (29,[])))) (RN (RN (RN (RL (5,[(0,1,2),(1,5,4)])) (RL (0,[(1,1,2),(2,5,0)]))) (RL (9,[(3,1,3),(1,2,4)]))) (RN (RN (RL (0,[(2,1,2),(1,0,1)])) (RL (0,[(3,1,2),(0,2,4)]))) (RL (1,[(0,0,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (9,[(1,2,3)])) (RL (0,[(2,2,3),(1,1,2)]))) (RL (1,[(1,1,4),(2,5,3)]))) (RN (RN (RL (5,[(2,0,2),(1,5,1)])) (RL (5,[(1,0,1),(0,5,3)]))) (RL (13,[])))) (RN (RN (RN (RL (20,[])) (RL (9,[(3,1,3),(1,3,4)]))) (RL (30,[]))) (RN (RL (5,[(1,0,1),(2,5,3)])) (RL (2,[(0,2,3),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (26,[(3,0,3)]))) (RL (5,[(0,1,2),(3,5,0)]))) (RN (RN (RL (22,[])) (RL (0,[(0,2,4),(1,1,2)]))) (RL (0,[(1,1,2),(0,5,0)])))) (RN (RN (RN (RL (18,[])) (RL (0,[(1,0,1),(3,5,2)]))) (RL (5,[(2,1,3)]))) (RN (RN (RL (1,[(1,3,4),(1,5,1)])) (RL (0,[(2,2,4),(1,5,1)]))) (RL (9,[(1,3,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (13,[(1,1,2)])) (RL (0,[(2,2,4),(1,2,3),(3,5,6)]))) (RL (2,[(0,2,3),(1,1,2)]))) (RN (RN (RL (3,[(1,0,3),(2,4,2)])) (RL (0,[(0,2,4),(1,1,2),(2,6,0)]))) (RL (21,[])))) (RN (RN (RN (RL (0,[(1,3,4),(2,5,0)])) (RL (0,[(1,1,4),(0,5,3)]))) (RL (17,[]))) (RN (RL (5,[(1,0,3)])) (RL (1,[(1,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,4)])) (RL (0,[(1,3,4),(2,5,2)]))) (RL (25,[]))) (RN (RN (RL (5,[(2,2,3)])) (RL (0,[(2,1,4)]))) (RL (9,[(1,0,1)])))) (RN (RN (RN (RL (3,[(0,1,3),(1,0,3)])) (RL (3,[(3,1,2),(3,4,3)]))) (RL (0,[(1,0,1),(1,1,2)]))) (RN (RN (RL (9,[(3,1,3),(1,2,3)])) (RL (1,[(2,3,4),(1,5,2)]))) (RL (1,[(0,0,3),(1,5,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,2,3),(1,2,3),(2,6,0)]))) (RL (5,[(2,1,2)]))) (RN (RN (RL (0,[(3,2,3),(1,5,4)])) (RL (5,[(1,0,1),(2,5,2)]))) (RL (0,[(3,0,3),(1,5,1)])))) (RN (RN (RN (RL (19,[])) (RL (1,[(3,3,4)]))) (RL (0,[(0,1,2)]))) (RN (RL (5,[(1,0,1),(2,5,4)])) (RL (0,[(2,3,4),(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,2,4),(2,5,1)])) (RL (0,[(2,3,4),(1,2,3)]))) (RL (28,[]))) (RN (RN (RL (5,[(2,0,2),(0,0,3)])) (RL (0,[(0,1,2),(0,2,4)]))) (RL (9,[(1,3,4)])))) (RN (RN (RN (RL (5,[(0,1,2),(2,2,3),(3,6,0)])) (RL (0,[(0,0,2),(1,5,1)]))) (RL (0,[(0,1,3),(1,5,4)]))) (RN (RN (RL (5,[(2,0,4)])) (RL (0,[(2,2,4),(1,5,0)]))) (RL (4,[(0,0,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,2,4),(1,2,3)]))) (RL (9,[(1,2,4),(1,0,4)]))) (RN (RN (RL (0,[(0,1,3),(1,5,0)])) (RL (0,[(1,1,2),(2,5,4),(2,5,3)]))) (RL (0,[(3,2,3),(1,5,0)])))) (RN (RN (RN (RL (0,[(2,2,4),(3,1,3)])) (RL (0,[(2,2,4),(1,1,2),(2,6,0)]))) (RL (2,[]))) (RN (RL (9,[(1,3,4),(1,5,2)])) (RL (3,[(3,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(3,1,3)])) (RL (0,[(2,3,4),(3,5,2)]))) (RL (27,[]))) (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(0,3,4),(3,5,0)]))) (RL (1,[(0,0,4)])))) (RN (RN (RN (RL (4,[(1,2,4)])) (RL (0,[(1,0,1),(0,5,3)]))) (RL (3,[(1,0,2),(2,4,3)]))) (RN (RN (RL (0,[(2,2,4),(1,0,1)])) (RL (0,[(1,2,4),(0,5,3)]))) (RL (7,[(0,2,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (4,[(2,1,3)])) (RL (9,[(1,1,3)]))) (RL (29,[(1,1,2)]))) (RN (RN (RL (0,[(2,2,3),(3,5,1)])) (RL (3,[(1,2,3),(2,4,1)]))) (RL (0,[(0,2,3),(1,5,0)])))) (RN (RN (RN (RL (5,[(3,1,2),(1,5,4)])) (RL (0,[(0,0,2),(1,0,2)]))) (RL (30,[(1,2,3),(0,4,0)]))) (RN (RL (4,[(1,1,3)])) (RL (0,[(1,1,3),(2,5,0)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,1,2)])) (RL (0,[(2,3,4),(1,2,3),(2,6,0)]))) (RL (0,[(3,1,4),(3,5,3)]))) (RN (RN (RL (0,[(1,2,3),(2,5,0)])) (RL (1,[(1,3,4),(0,5,0)]))) (RL (0,[(2,2,4),(1,0,3),(3,5,6)])))) (RN (RN (RN (RL (0,[(2,1,2),(3,1,3)])) (RL (0,[(3,0,1)]))) (RL (0,[(0,1,3),(1,5,2)]))) (RN (RN (RL (4,[(3,0,4)])) (RL (0,[(2,2,4),(1,5,1),(0,3,6)]))) (RL (1,[(0,0,3),(3,5,4)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (1,[(2,0,4),(1,5,2)]))) (RL (0,[(1,1,2),(0,1,3),(3,6,2)]))) (RN (RN (RL (5,[(2,0,3),(1,1,4)])) (RL (0,[(1,1,2),(2,5,4),(2,5,0)]))) (RL (0,[(3,0,3),(2,2,3)])))) (RN (RN (RN (RL (9,[(2,0,1),(1,2,3)])) (RL (9,[(2,3,4),(3,1,3)]))) (RL (9,[]))) (RN (RL (1,[(1,1,4)])) (RL (1,[(1,3,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,1,3)])) (RL (3,[(0,1,2)]))) (RL (24,[]))) (RN (RN (RL (0,[(0,2,4),(1,5,3)])) (RL (0,[(1,1,4),(2,5,2)]))) (RL (1,[(2,0,2)])))) (RN (RN (RN (RL (16,[])) (RL (0,[(2,2,4),(2,2,3),(1,6,1)]))) (RL (0,[(0,2,3),(0,2,4)]))) (RN (RN (RL (5,[(2,1,4)])) (RL (0,[(2,1,2),(3,5,3)]))) (RL (3,[(0,1,3)]))))) (RN (RN (RN (RN (RL (5,[(1,2,4),(2,5,3)])) (RL (0,[(0,2,3),(1,2,3),(3,5,6)]))) (RL (0,[(3,1,2)]))) (RN (RN (RL (0,[(1,2,3),(2,5,4)])) (RL (0,[(0,2,4),(0,1,3),(1,6,2)]))) (RL (32,[])))) (RN (RN (RN (RL (0,[(2,1,3),(0,2,4)])) (RL (1,[(1,2,3)]))) (RL (5,[(3,0,1),(1,5,3)]))) (RN (RL (5,[(1,0,1),(0,5,2)])) (RL (7,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,0,1),(3,5,3)])) (RL (7,[(1,3,4)]))) (RL (0,[(3,0,3)]))) (RN (RN (RL (5,[(2,0,2)])) (RL (0,[(0,1,2),(1,1,2),(3,5,6)]))) (RL (2,[(1,2,4)])))) (RN (RN (RN (RL (4,[(2,2,4)])) (RL (1,[(2,3,4)]))) (RL (0,[(2,2,4),(1,0,2)]))) (RN (RN (RL (0,[(1,0,2),(2,5,4)])) (RL (1,[(3,2,4),(3,5,0)]))) (RL (0,[(2,3,4),(0,1,3),(1,6,2)]))))) (RN (RN (RN (RN (RL (4,[(2,3,4)])) (RL (31,[(1,2,3)]))) (RL (28,[(3,0,3)]))) (RN (RN (RL (5,[(2,0,3)])) (RL (0,[(2,2,4),(1,1,2),(2,6,3)]))) (RL (33,[])))) (RN (RN (RN (RL (5,[(0,0,3),(3,1,2)])) (RL (0,[(3,0,2)]))) (RL (0,[(1,0,3)]))) (RN (RL (1,[(3,2,4),(1,1,3),(2,6,4)])) (RL (0,[(2,1,3),(1,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,3,4),(1,5,2)]))) (RL (9,[(1,2,4),(2,5,3)]))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(0,1,2),(3,5,3)]))) (RL (0,[(1,0,3),(0,5,2)])))) (RN (RN (RN (RL (0,[(2,1,3)])) (RL (0,[(2,2,4),(2,2,3)]))) (RL (5,[(2,1,4),(1,5,3)]))) (RN (RN (RL (9,[(3,1,3),(1,2,3),(2,6,4)])) (RL (0,[(2,2,4),(2,5,1)]))) (RL (0,[(1,3,4),(0,1,3),(1,6,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,2,3),(0,2,4)]))) (RL (3,[(3,1,2),(1,0,2)]))) (RN (RN (RL (0,[(2,2,3),(1,5,1)])) (RL (1,[(1,3,4),(2,5,0)]))) (RL (0,[(3,0,3),(0,5,2)])))) (RN (RN (RN (RL (21,[(1,2,3)])) (RL (0,[(1,0,2),(0,5,3)]))) (RL (30,[(1,2,3)]))) (RN (RL (5,[(0,0,1)])) (RL (2,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,2,4)])) (RL (9,[(1,0,4),(2,5,1)]))) (RL (0,[(0,1,3),(3,5,2)]))) (RN (RN (RL (9,[(1,2,3),(1,1,3)])) (RL (36,[]))) (RL (31,[])))) (RN (RN (RN (RL (5,[(0,1,2)])) (RL (0,[(3,0,2),(1,5,1)]))) (RL (0,[(2,2,3),(0,1,3),(1,6,2)]))) (RN (RN (RL (5,[(2,0,3),(2,0,4)])) (RL (1,[(3,2,4),(1,5,3),(0,0,6)]))) (RL (2,[(2,2,4)]))))) (RN (RN (RN (RN (RL (5,[(2,2,4)])) (RL (1,[(1,0,4),(2,5,2)]))) (RL (5,[(2,0,2),(3,5,1)]))) (RN (RN (RL (5,[(0,0,3),(1,1,4)])) (RL (9,[(1,3,4),(2,5,1)]))) (RL (0,[(2,0,2),(3,5,3)])))) (RN (RN (RN (RL (5,[(1,2,3),(2,5,4)])) (RL (35,[]))) (RL (0,[(0,2,3),(1,0,3)]))) (RN (RL (0,[(2,2,4),(3,5,1)])) (RL (7,[(2,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(2,3,4)]))) (RL (7,[(1,1,4)]))) (RN (RN (RL (0,[(0,2,4),(3,5,3)])) (RL (0,[(1,1,2),(2,5,4)]))) (RL (0,[(1,0,3),(2,5,4),(3,6,2)])))) (RN (RN (RN (RL (17,[(1,1,2)])) (RL (0,[(2,2,3),(1,1,2),(0,6,3)]))) (RL (0,[(1,0,1),(0,2,4)]))) (RN (RN (RL (4,[(3,0,3)])) (RL (0,[(2,1,2),(0,2,4)]))) (RL (2,[(1,3,4)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (5,[(1,0,1)]))) (RL (9,[(2,0,1),(1,2,4)]))) (RN (RN (RL (0,[(1,2,3)])) (RL (5,[(1,0,1),(0,5,4)]))) (RL (3,[(1,1,3)])))) (RN (RN (RN (RL (5,[(1,1,2)])) (RL (9,[(3,1,3)]))) (RL (5,[(2,0,1)]))) (RN (RL (23,[(1,0,2)])) (RL (7,[(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (3,[(2,1,3),(1,0,3)])) (RL (9,[(1,0,4)]))) (RL (5,[(0,1,2),(1,5,3)]))) (RN (RN (RL (5,[(0,0,3)])) (RL (0,[(0,1,3),(1,1,2),(2,6,3)]))) (RL (0,[(1,1,2),(0,5,3)])))) (RN (RN (RN (RL (5,[(2,2,3),(0,1,2)])) (RL (0,[(2,1,2),(1,5,0)]))) (RL (5,[(1,1,3)]))) (RN (RN (RL (0,[(0,0,2)])) (RL (1,[(3,2,4),(1,5,3)]))) (RL (34,[]))))) (RN (RN (RN (RN (RL (5,[(1,1,4),(3,5,2)])) (RL (0,[(0,2,4),(1,2,3),(3,5,6)]))) (RL (0,[(2,2,3),(0,2,4)]))) (RN (RN (RL (5,[(1,1,4),(0,5,2)])) (RL (37,[]))) (RL (1,[(3,0,4)])))) (RN (RN (RN (RL (5,[(1,2,3)])) (RL (0,[(2,2,4),(3,0,2)]))) (RL (3,[]))) (RN (RL (0,[(1,2,4)])) (RL (0,[(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(0,1,3)])) (RL (3,[(3,1,2)]))) (RL (9,[(1,2,4)]))) (RN (RN (RL (5,[(0,0,2)])) (RL (0,[(0,1,2),(1,5,0)]))) (RL (1,[(2,0,4)])))) (RN (RN (RN (RL (5,[(0,1,2),(1,2,3)])) (RL (3,[(1,2,3)]))) (RL (0,[(3,0,1),(3,5,2)]))) (RN (RN (RL (1,[(3,2,4),(1,1,3)])) (RL (7,[(2,1,2)]))) (RL (9,[(0,0,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (9,[(1,2,3),(2,5,4)])) (RL (0,[(0,2,4),(1,2,3),(2,6,0)]))) (RL (0,[(3,2,3)]))) (RN (RN (RL (0,[(0,2,3)])) (RL (9,[(1,3,4),(2,5,0)]))) (RL (0,[(3,0,3),(3,5,2)])))) (RN (RN (RN (RL (5,[(3,1,2)])) (RL (3,[(2,2,3)]))) (RL (0,[(2,2,4),(1,1,2)]))) (RN (RL (0,[(2,1,2),(1,5,4)])) (RL (9,[(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,0,2),(1,1,3)])) (RL (9,[(2,0,4)]))) (RL (0,[(3,1,3),(1,1,2)]))) (RN (RN (RL (0,[(2,2,4)])) (RL (0,[(0,2,4),(1,1,2),(0,6,3)]))) (RL (0,[(2,2,4),(1,0,3)])))) (RN (RN (RN (RL (4,[(0,3,4)])) (RL (0,[(3,0,1),(3,5,3)]))) (RL (0,[(1,1,2),(2,5,3)]))) (RN (RL (0,[(1,1,4),(2,5,0)])) (RL (0,[(0,1,3),(1,3,4)]))))) (RN (RN (RN (RN (RL (4,[(3,2,3)])) (RL (2,[(2,2,3)]))) (RL (9,[(3,0,4),(1,2,4)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(2,2,4),(1,1,2),(3,5,6)]))) (RL (9,[(2,0,1)])))) (RN (RN (RN (RL (5,[(1,2,3),(2,5,1)])) (RL (9,[(2,3,4)]))) (RL (7,[]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(1,1,2),(0,5,4)]))))))))))
def stop_t : Tabs := (367,268,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (52,48)) (RL (35,49))) (RL (7,11))) (RN (RL (34,48)) (RL (9,27)))) (RN (RN (RL (1,49)) (RL (52,0))) (RN (RL (34,0)) (RL (5,44))))) (RN (RN (RN (RL (34,2)) (RL (3,27))) (RN (RL (24,50)) (RL (38,37)))) (RN (RN (RL (17,49)) (RL (19,48))) (RN (RL (38,42)) (RL (14,45)))))) (RN (RN (RN (RN (RN (RL (5,4)) (RL (54,36))) (RL (1,26))) (RN (RL (1,37)) (RL (17,36)))) (RN (RN (RL (12,44)) (RL (9,48))) (RN (RL (35,11)) (RL (8,33))))) (RN (RN (RN (RL (46,42)) (RL (1,40))) (RN (RL (3,26)) (RL (61,44)))) (RN (RN (RL (34,10)) (RL (1,50))) (RN (RL (15,10)) (RL (30,4))))))) (RN (RN (RN (RN (RN (RN (RL (8,10)) (RL (47,45))) (RL (25,26))) (RN (RL (35,10)) (RL (12,40)))) (RN (RN (RL (46,44)) (RL (54,2))) (RN (RL (12,36)) (RL (7,36))))) (RN (RN (RN (RL (24,26)) (RL (23,10))) (RN (RL (24,0)) (RL (53,33)))) (RN (RN (RL (38,6)) (RL (34,33))) (RN (RL (15,45)) (RL (21,10)))))) (RN (RN (RN (RN (RL (34,32)) (RL (46,32))) (RN (RL (5,0)) (RL (34,11)))) (RN (RN (RL (52,20)) (RL (14,2))) (RN (RL (24,48)) (RL (9,36))))) (RN (RN (RN (RL (5,37)) (RL (19,18))) (RN (RL (52,32)) (RL (3,48)))) (RN (RN (RL (35,43)) (RL (5,20))) (RN (RL (38,0)) (RL (31,44)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (39,42))) (RL (17,32))) (RN (RL (3,0)) (RL (12,6)))) (RN (RN (RL (52,4)) (RL (53,44))) (RN (RL (9,41)) (RL (5,56))))) (RN (RN (RN (RL (35,51)) (RL (17,2))) (RN (RL (60,56)) (RL (46,10)))) (RN (RN (RL (8,26)) (RL (28,0))) (RN (RL (12,20)) (RL (15,40)))))) (RN (RN (RN (RN (RN (RL (34,42)) (RL (60,49))) (RL (3,16))) (RN (RL (7,10)) (RL (24,32)))) (RN (RN (RL (17,0)) (RL (12,56))) (RN (RL (3,32)) (RL (8,49))))) (RN (RN (RN (RL (9,11)) (RL (14,22))) (RN (RL (28,20)) (RL (1,56)))) (RN (RN (RL (8,16)) (RL (3,36))) (RN (RL (30,44)) (RL (30,48))))))) (RN (RN (RN (RN (RN (RN (RL (3,2)) (RL (52,6))) (RL (52,56))) (RN (RL (30,26)) (RL (14,18)))) (RN (RN (RL (19,50)) (RL (5,32))) (RN (RL (54,6)) (RL (7,51))))) (RN (RN (RN (RL (15,11)) (RL (34,36))) (RN (RL (17,48)) (RL (60,37)))) (RN (RN (RL (24,16)) (RL (60,40))) (RN (RL (19,49)) (RL (25,50)))))) (RN (RN (RN (RN (RL (12,4)) (RL (52,16))) (RN (RL (8,42)) (RL (34,43)))) (RN (RN (RL (5,36)) (RL (14,36))) (RN (RL (53,49)) (RL (12,32))))) (RN (RN (RN (RL (1,16)) (RL (34,40))) (RN (RL (9,10)) (RL (5,10)))) (RN (RN (RL (19,26)) (RL (7,42))) (RN (RL (60,36)) (RL (34,27))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (39,36))) (RL (8,4))) (RN (RL (52,44)) (RL (9,42)))) (RN (RN (RL (1,4)) (RL (53,36))) (RN (RL (8,44)) (RL (5,45))))) (RN (RN (RN (RL (17,16)) (RL (5,33))) (RN (RL (46,36)) (RL (46,4)))) (RN (RN (RL (14,6)) (RL (25,11))) (RN (RL (1,41)) (RL (15,36)))))) (RN (RN (RN (RN (RN (RL (8,0)) (RL (60,20))) (RL (3,6))) (RN (RL (14,4)) (RL (17,57)))) (RN (RN (RL (3,51)) (RL (12,16))) (RN (RL (1,51)) (RL (8,37))))) (RN (RN (RN (RL (35,42)) (RL (9,33))) (RN (RL (8,2)) (RL (1,27)))) (RN (RN (RL (1,11)) (RL (1,57))) (RN (RL (15,44)) (RL (30,36))))))) (RN (RN (RN (RN (RN (RN (RL (38,36)) (RL (52,2))) (RL (34,18))) (RN (RL (38,32)) (RL (13,36)))) (RN (RN (RL (1,2)) (RL (1,20))) (RN (RL (24,40)) (RL (7,37))))) (RN (RN (RN (RL (3,10)) (RL (28,16))) (RN (RL (1,36)) (RL (54,4)))) (RN (RN (RL (24,10)) (RL (46,6))) (RN (RL (17,26)) (RL (25,40)))))) (RN (RN (RN (RN (RL (60,44)) (RL (47,43))) (RN (RL (38,2)) (RL (34,16)))) (RN (RN (RL (1,48)) (RL (14,11))) (RN (RL (46,37)) (RL (9,57))))) (RN (RN (RN (RL (8,56)) (RL (28,4))) (RN (RL (8,48)) (RL (5,6)))) (RN (RN (RL (9,32)) (RL (5,48))) (RN (RL (38,4)) (RL (34,22)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (34,50)) (RL (47,42))) (RL (19,11))) (RN (RL (14,44)) (RL (12,37)))) (RN (RN (RL (9,40)) (RL (53,56))) (RN (RL (12,10)) (RL (7,4))))) (RN (RN (RN (RL (3,11)) (RL (17,10))) (RN (RL (3,33)) (RL (52,40)))) (RN (RN (RL (12,0)) (RL (30,50))) (RN (RL (13,44)) (RL (17,33)))))) (RN (RN (RN (RN (RN (RL (8,40)) (RL (61,45))) (RL (25,56))) (RN (RL (3,50)) (RL (34,6)))) (RN (RN (RL (8,32)) (RL (14,0))) (RN (RL (17,50)) (RL (8,50))))) (RN (RN (RN (RL (19,51)) (RL (17,27))) (RN (RL (30,10)) (RL (3,43)))) (RN (RN (RL (19,10)) (RL (3,49))) (RN (RL (35,32)) (RL (31,11))))))) (RN (RN (RN (RN (RN (RN (RL (52,36)) (RL (53,48))) (RL (53,37))) (RN (RL (35,33)) (RL (14,40)))) (RN (RN (RL (54,50)) (RL (7,26))) (RN (RL (14,26)) (RL (8,11))))) (RN (RN (RN (RL (1,32)) (RL (39,37))) (RN (RL (35,50)) (RL (61,36)))) (RN (RN (RL (1,10)) (RL (60,48))) (RN (RL (34,26)) (RL (28,10)))))) (RN (RN (RN (RN (RL (1,33)) (RL (3,18))) (RN (RL (17,51)) (RL (34,58)))) (RN (RN (RL (24,56)) (RL (14,42))) (RN (RL (25,27)) (RL (14,20))))) (RN (RN (RN (RL (19,27)) (RL (46,40))) (RN (RL (9,56)) (RL (5,42)))) (RN (RN (RL (34,51)) (RL (8,36))) (RN (RL (7,6)) (RL (35,40)))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w2,w47,w64,w89,w98],[56,1,3,11,2,97,31,43,87,148,137,206,35]),([w58,w59,w64,w76,w87],[2,5,1,3,76,22,67,81,185,10,102,66])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w34,w57,w64,w76,w89,w103],[1,3,10,5,108,24,2,122,62,131,46,12,59,85,57,31,43]),([0x3333333322aa22aa,w57,w64,w76,w89,w101],[10,24,1,3,2,5,95,31,43,12,74,54,51,59,85,62,131,46,299,442]),([w34,w57,w64,w76,w89,w109],[1,3,57,24,5,108,2,68,44,131,46,45,97,77,66,120,10,31,43]),([0x3333333333aa33aa,w57,w64,w76,w89,w101],[24,1,3,11,8,4,2,45,97,46,299,600,293]),([w35,0xccccccccccaaccaa,w64,w76,w89,w101],[3,1,56,4,108,12,8,10,2,299])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w2,w6,w58,w64,w76,w101],[22,51,6,4,3,93,11,2,7,24,60,35,17]),([w2,w58,w64,w72,w76,w89],[5,3,22,40,6,11,2,17,47,31,43,54,51,134,35,60,89]),([w2,w26,w58,w76,w89,w101],[22,70,21,3,1,11,2,18,17,24,60,89,134,161]),([w2,w18,w58,w64,w89,w101],[56,22,1,3,2,17,18,45,7,24,13,89,60,11,54,137]),([w2,w58,w64,w79,w89,w101],[22,5,40,3,2,17,11,67,31,43,44,141,13,54,51,97,60,89,134,103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w34,w64,w70,w81,w89,w101],[2,8,223,56,6,80,13,9,97,124,65,16,1,245,224,137,69,31]),([w34,w51,w64,w81,w89,w101],[75,1,2,8,56,97,13,6,124,65,16,228,148,69,31,108,106]),([w2,w27,w58,w76,w89,w101],[3,1,63,13,5,2,17,18,54,51,60,254,161,299]),([w34,w43,w57,w64,w76,w87],[2,10,4,3,12,5,16,68,146,102,95,34,69,88,125,58,106,52,104,66])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w34,w58,w64,w76,w87,w109],[1,3,5,76,22,24,2,107,44,102,81,185,67,77,66,10,103,0]),([w34,w43,w57,w63,w76,w89],[2,3,10,12,5,80,16,68,197,244,33,174,69,31,43,125,52,104,92,59,85])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w2,w17,w58,w64,w89,w101],[56,22,40,3,6,11,2,17,31,43,24,89,60,148,137,134,35]),([w2,w13,w58,w64,w89,w101],[2,17,56,75,22,7,53,77,31,43,24,13,40,89,60,70,148,137,126,168,149,134,35]),([w2,w58,w64,w70,w89,w101],[6,8,2,45,17,9,13,38,31,24,75,65,1,149,22,89]),([w2,w58,w64,w67,w89,w101],[56,4,6,2,17,9,8,22,31,24,75,204,78,60,11,35]),([w50,w58,w64,w84,w89,w101],[2,17,6,75,22,5,28,9,31,43,13,54,51,1,168,149,191,60,89,69]),([w2,w51,w58,w64,w89,w101],[75,1,8,2,45,128,17,22,31,24,56,60,11,13,65]),([w2,w46,w58,w64,w89,w101],[40,4,2,17,45,7,1,34,31,24,13,22,60,56,137,93]),([w58,w59,w64,w76,w89,w108],[2,5,1,3,45,57,39,67,81,54,51,44,31,43,66,120,22,76,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w6,w20,w58,w64,w76,w101],[51,6,4,3,24,12,2,15,10,47,7,104,166,22]),([w20,w26,w58,w76,w89,w101],[24,70,21,3,2,10,18,55,87,12,22,92,104]),([w31,w34,w58,w76,w89,w103],[1,3,52,5,2,86,36,187,201,96,12,172,54,51,38,170,179,57,31,43]),([w20,w34,w58,w64,w89,w108],[2,1,3,10,5,12,38,31,43,22,68,102,30,24,54,51,74,52,59,76,427]),([w31,w34,w58,w76,w89,w109],[1,3,5,57,86,2,12,17,187,201,30,143,81,54,51,67,66,120,52,31,43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w47,w64,w81,w89,w98,w101],[1,3,65,56,2,26,13,16,74,181,309,0]),([w58,w64,w81,w96,w101],[3,22,2,8,16,17,1,7,319,313]),([w2,w58,w64,w76,w89,w98],[5,1,3,22,2,17,11,67,31,43,87,54,51,97,60,89,134,35,0]),([w9,w58,w64,w80,w84,w101],[5,13,75,113,22,11,2,64,17,6,1,46,35]),([w9,0x0000ffffffaaffaa,w58,w64,w76,w101],[5,3,22,1,13,11,2,25,4,24,67,10,46,35]),([w43,w64,w76,w89,0xffffcccccc00cc00,w104],[2,10,3,65,68,12,13,16,34,69,241,52,73,499]),([w43,w58,w64,0xf0fc0000f0fcf0fc,w76,w101],[2,10,12,5,4,42,9,8,15,7,26,151,70,58,231,73]),([w43,w58,w64,0xffffcc00ff00ff00,w101],[5,9,94,3,10,1,27,20,16,6,7,17,23,15,11,319,401])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w20,w58,w64,w76,w89,w95],[24,5,1,3,2,10,12,38,22,31,43,74,54,51,107,59,85,131,46])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w2,w47,w64,w89,w99,w101],[1,3,2,17,22,13,11,139,147,38,24,148,89,56,70,8,206,263,0]),([w2,w15,w58,w64,w85,w101],[40,3,56,22,11,4,8,2,7,24,13,17,141,210,35,325]),([w9,w58,w64,w79,w81,w101],[5,25,26,2,110,3,22,40,4,64,233,13,67,10,76,103]),([w9,w20,w28,w58,w64,w76],[47,5,6,46,2,10,4,41,30,34,77,22,221,190,130,52]),([w9,w49,w64,w76,w101,w103],[5,3,13,10,25,11,24,70,52,30,451]),([w15,w43,w58,w64,w88,w101],[2,3,10,16,17,7,40,5,13,20,11,34,88,141,58,52,44])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w58,w64,w76,w81,w93,w101],[5,93,3,6,8,17,22,2,13,10,163,196,88,47,16]),([w2,w15,w58,w64,w86,w101],[40,3,56,22,4,11,8,17,2,7,31,24,13,141,210,35]),([w4,w30,w76,w81,w89,w101],[21,73,63,2,3,22,17,7,119,65,1,10,234,31,43]),([w4,w64,w76,w89,w103,w104],[71,10,2,24,3,90,242,65,38,67,107,5,52,34,86,59,85,57,62,31,43,131,46,12]),([w4,w64,w76,w89,w104,w106],[71,10,24,2,3,57,65,107,95,38,67,52,86,77,59,85,131,46,31,43,12]),([w29,w43,w76,w89,w99,w104],[2,10,3,98,57,65,13,121,104,200,16,69,139,38,86,55,123,262,125]),([w43,w64,w76,w89,0xffff3333cc000000,w104],[2,10,3,123,68,5,71,34,69,122,95,52,125,13,58,499]),([w9,w58,w64,w79,w82,w101],[5,25,4,103,40,82,26,2,22,3,64,44,124,67,10,76])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w9,w17,w58,w64,w81,w101],[22,56,6,25,2,26,3,40,4,64,16,7,46,35]),([w58,w64,w71,w76,w81,w101],[13,4,16,3,40,22,7,2,42,26,70,5,110,25,10,35]),([w9,w58,w64,w70,w81,w101],[13,2,8,33,4,35,6,9,64,16,38,106,1]),([w9,w58,w64,w67,w81,w101],[56,6,2,4,33,35,9,8,22,26,64,16,75]),([w2,w15,w58,w64,w92,w101],[40,22,56,82,11,3,4,2,46,13,25,17,35]),([w2,w58,w64,w84,w92,w101],[6,5,22,75,113,11,4,2,46,13,1,17,35]),([w9,w20,w58,w64,w77,w101],[2,5,3,11,13,25,10,4,12,34,70,74,52,30,46]),([w43,w58,0xf0f0c0c0f0ffc0cc,w76,w89,w101],[2,10,12,5,3,18,13,16,7,26,70,54,51,173,104,92,176,199,85,102,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_G5x11 : List StP := [([w47,w64,w81,w89,w95,w101],[1,3,8,56,2,13,97,74,110,69,124,309,311]),([w10,w58,w64,w81,w84,w101],[51,2,33,13,75,9,17,7,89,60,149,168,6,1,227,235,219]),([w47,w64,w76,w89,w95,w103],[1,3,5,10,24,2,58,54,51,122,95,59,85,62,131,46,31,43,12,311]),([w43,w64,w76,w89,w95,w104],[2,10,3,68,5,13,34,69,31,43,122,95,52,104,92,125,59,85,58,123,65,54,51,16]),([w43,w47,w64,w89,w95,w108],[2,1,5,44,10,3,95,34,31,43,62,54,51,175,58,52,203,94,59,85,16,311])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
noncomputable def stop_G5x12 : List StP := [([w2,w4,w47,w64,w89,w101],[22,71,2,45,17,118,3,1,11,38,67,31,43,24,65]),([w2,w9,w15,w58,w64,w101],[25,22,56,82,11,3,46,17,13,40,326]),([w2,w55,w58,w64,w76,w85],[3,11,1,4,22,35,5,46,204,17,66,313,343]),([w2,w9,w58,w64,w84,w101],[5,13,75,113,22,11,46,17,6,1,362]),([w64,w76,w89,w99,w103,w104],[10,3,2,24,13,55,87,52,104,92,243,34,86,57,62,253,139,147,67,12]),([w20,w34,w58,w64,w76,w85],[76,14,1,2,10,24,5,12,38,77,22,107,86,100,74,130]),([w64,w76,w89,w99,w104,w106],[10,3,13,24,2,55,87,57,52,104,92,200,86,77,123,139,147,67,12]),([w34,w43,w57,w64,w76,w85],[2,8,10,4,12,5,16,68,146,73,95,34,77,69,88,100,125,58,130,52,66])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x12_ok : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BN (BL stop_G5x3) (BL stop_G5x4)) (BL stop_G5x5))) (BL [])) (BL stop_G5x6)) (BN (BN (BL stop_G5x7) (BN (BL stop_G5x8) (BN (BL stop_G5x9) (BL stop_G5x10)))) (BN (BL stop_G5x11) (BL stop_G5x12))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x1_ok) (LL stop_B stop_W stop_I4 stop_G5x2_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x4_ok)) (LL stop_B stop_W stop_I4 stop_G5x5_ok))) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x6_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x7_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x9_ok) (LL stop_B stop_W stop_I4 stop_G5x10_ok)))) (LN (LL stop_B stop_W stop_I4 stop_G5x11_ok) (LL stop_B stop_W stop_I4 stop_G5x12_ok))))
noncomputable def stop_G6x0 : List StP := [([w2,w34,w58,w64,w76,w89,w101],[22,3,1,4,5,11,8,2,31,39,45,17,60,103,313,340,0]),([w24,w28,w58,w81,w89,w101],[5,19,22,73,143,111,26,63,13,10,2,16,21,18,313,304,367]),([w58,w64,w70,w76,w89,w101,w103],[6,10,8,3,24,2,4,13,15,47,9,90,108,67,1,59,62,46,43,12,305]),([w58,w64,w76,w89,w103,w104],[10,3,1,13,24,8,2,122,4,39,14,205,7,15,47,55,18,9,36,12,293,387,0]),([w36,w58,w64,w76,w89,w103],[1,13,32,18,3,21,15,24,4,14,39,36,6,7,9,47,12,401,409,387]),([0x33ff33ff22aa22aa,w58,w64,w76,w89,w101],[5,3,2,14,24,1,10,4,39,18,6,50,21,7,9,22,12,47,55,62,313]),([w25,w58,w64,w76,w89,w101,w103],[6,15,8,5,20,24,4,2,36,7,3,167,86,34,77,115,46,43,12]),([w58,w64,w67,w76,w89,w101,w103],[5,10,4,6,24,2,15,47,9,8,3,59,62,46,43,12,404,400,323]),([w1,w15,w58,w64,w89,w101,w103],[3,4,40,5,2,11,10,24,39,8,7,20,58,59,62,13,141,43,17,412]),([w58,w64,w68,w76,w89,w101,w103],[13,20,8,24,2,15,4,6,47,9,108,67,3,115,36,46,43,12]),([w48,w58,w64,w89,w101,w103],[1,13,32,18,3,15,4,21,24,6,8,39,7,9,62,47,17,401,387,426]),([w51,w58,w64,w76,w89,w101,w103],[1,3,10,4,24,2,50,128,13,5,8,108,59,62,46,43,12,401,400,293,360]),([w1,w58,w64,w84,w89,w101,w103],[5,8,3,13,2,47,4,15,24,9,129,20,115,36,6,1,46,43,17,431]),([w46,w58,w64,w76,w89,w101,w103],[1,10,8,24,2,50,4,39,40,7,13,86,77,59,62,43,12,365]),([w58,w64,0xf0fff0ffa0aaa0aa,w76,w89,w101],[21,3,39,12,1,18,14,7,10,50,4,22,313,435]),([w56,w58,w64,w76,w89,w101,w103],[3,10,8,11,1,24,39,2,4,7,25,13,59,43,12]),([w58,w64,w65,w76,w89,w101,w103],[5,15,4,11,6,3,47,9,8,24,2,13,25,115,46,43,41]),([w58,w64,w76,w89,w104,w106],[10,13,1,3,8,24,2,68,4,39,14,57,7,15,47,9,55,18,36,12,293,387,0]),([w36,0xbbffbbffaaaaaaaa,w58,w64,w76,w89],[1,13,18,32,3,21,15,24,4,14,39,36,7,9,6,12,47,401,409,387]),([w34,w43,w57,w64,w76,w89,w108],[2,1,4,57,3,12,5,36,68,102,16,95,34,69,31,81,51,80,66,10,273,560,457,481,0]),([w34,w43,w57,w64,w76,w89,w101],[2,3,1,10,4,8,11,5,13,95,34,26,481,299,382,273,560,442,0]),([w1,w27,w43,w58,w89,w101],[11,13,52,2,32,27,93,23,16,17,18,1,49,7,12,213,407,379,587]),([w58,w63,w76,w89,w101,w109],[5,3,14,1,24,4,22,2,39,6,21,7,41,18,63,10,17,313,299,561,377]),([w35,w43,w57,w64,w76,w89,w101],[2,3,1,11,4,12,8,10,16,34,26,31,36,80,44,30,299,300,382,560,607]),([w12,w35,w43,w64,w76,w101],[12,1,4,218,6,3,11,21,2,41,8,9,249,399,474,615,613])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w58,w64,w69,w76,w81,w89,w101],[5,3,1,4,6,22,2,8,17,16,10,60,69,31,39,42,299,288]),([w34,w58,w64,w81,w84,w89,w101],[2,4,75,22,164,8,28,5,9,17,13,16,67,79,1,31,69,357,322,345,0]),([w2,w28,w58,w64,w76,w89,w101],[22,5,8,13,11,3,4,2,53,31,47,17,6,60,35,313,377]),([w2,w58,w64,w76,w89,w100,w101],[5,3,1,13,2,17,18,45,63,14,55,24,54,60,22,4,333,299,0]),([w11,w58,w64,w76,w101,w103],[5,92,20,14,4,15,46,6,2,47,9,25,1,76,7,169,30,313]),([w54,w58,w64,w76,w89,w101,w103],[1,3,10,8,32,24,39,2,157,5,4,65,13,62,12,439]),([w57,w64,w76,w89,w101,w103],[5,3,10,1,8,6,4,24,2,14,11,21,15,55,87,18,47,9,36,12,293,299,0]),([w57,w58,w64,w76,w89,w101,w103],[1,3,10,8,11,24,2,4,5,39,107,38,67,59,46,43,12,443,341,0]),([w12,w58,w64,w76,w101,w103],[21,6,8,71,145,1,46,2,116,158,4,11,3,14,76,7,9,12,385,349,400,299]),([w43,w58,w64,0xfff3fff3ff00ff00,w89,w101],[19,1,11,23,154,2,15,27,6,8,28,7,9,22,101,299,401]),([w34,w43,w64,w70,w76,w89,w101],[2,10,8,13,97,100,5,6,9,15,126,124,82,65,16,31,108,1,248,51,59,81,106,0]),([w43,w47,w64,w79,w89,w101],[80,72,27,19,23,8,82,15,2,9,58,54,101,321,313]),([w34,w43,w51,w64,w76,w89,w101],[2,1,3,10,8,97,5,13,124,6,65,16,222,34,31,108,58,54,53,59,81,106,299,0]),([w34,w43,w58,w64,w84,w89,w108],[2,8,15,28,12,5,9,135,57,3,36,175,30,16,38,31,81,54,180,120,345]),([w34,w43,w58,w63,w76,w89,w108],[2,3,57,5,1,12,17,28,36,68,102,30,16,38,174,69,31,43,81,54,51,78,66,120,20,503,0]),([w57,w64,w76,w89,w101,w109],[5,3,14,1,24,4,11,2,6,21,9,87,18,47,10,45,313,299,444,0]),([w57,w58,w64,w76,w89,w101,w109],[1,8,3,11,24,4,2,39,67,77,10,46,43,45,313,299,444,0]),([w12,w58,w64,w76,w101,w109],[21,71,14,4,46,6,41,2,89,3,1,7,9,11,76,85,35,313,450,299]),([w12,w31,w43,w58,w76,w101],[8,6,1,165,3,21,12,2,179,61,4,399,619,583,617])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w27,w58,w76,w81,w89,w101],[13,1,93,17,3,21,28,63,2,18,16,7,52,299,367,379,283,0]),([w31,w58,w76,w81,w89,w101],[6,1,8,78,3,21,48,26,2,4,7,52,18,299,368,290,384]),([w9,w58,w64,w76,w80,w101],[25,5,6,30,3,22,35,11,2,9,8,4,17,302,358,292,0]),([w20,w58,w64,w73,w76,w89,w101],[24,4,2,10,6,3,39,7,15,12,8,138,22,43,100,5,195,1,47,59,402,0]),([w20,w23,w58,w64,w76,w89,w101],[24,8,2,10,4,39,7,1,12,6,77,22,43,5,3,70,195,130,86,59,299,387]),([w58,0xccffccff88aa88aa,w64,w76,w89,w101],[1,18,24,10,8,3,5,6,12,32,4,9,14,15,39,47,403,338,414]),([w1,w20,w58,w64,w89,w101],[13,25,4,21,2,182,87,1,10,14,50,55,7,9,18,6,22,12,293,386]),([w43,w58,w64,w70,w89,w101,w108],[2,6,8,44,10,3,11,4,9,13,101,15,38,31,62,81,74,1,94,85,16,305]),([w29,w43,w58,w76,w89,w104],[117,23,98,1,19,14,2,105,78,55,143,16,7,18,86,301,293,457,0]),([w29,w43,w58,w76,w89,w101],[23,55,61,18,1,143,8,72,4,37,78,73,7,98,14,293,504,368]),([w36,w43,w58,w64,w89,w108],[27,23,2,1,10,19,44,8,32,109,6,21,15,62,57,101,16,7,9,18,313]),([w43,w58,w64,w67,w89,w101,w108],[2,5,4,44,10,6,9,101,15,8,7,31,62,58,3,11,94,85,16,323,512]),([0x33333333cccccccc,w43,w64,w76,w89,w101],[5,3,10,4,14,79,6,2,1,230,32,25,21,15,80,290,542]),([w30,w43,w55,w76,w89,w101],[25,11,8,6,1,2,10,4,73,14,7,13,98,37,28,119,537,290,543]),([w12,w34,w43,w58,w64,w76,w108],[2,3,4,5,57,1,12,103,42,102,64,51,66,17,36,68,33,38,34,69,81,145,294,481]),([w43,w51,w58,w64,w89,w101,w108],[2,3,4,44,10,1,128,50,11,13,31,62,5,8,81,94,85,16,360,512,401]),([w9,w43,w58,w64,w74,w84,w101],[2,5,13,113,3,11,30,33,4,9,64,127,8,16,38,15,6,1,20,363]),([w43,w46,w58,w64,w89,w101,w108],[2,40,4,44,10,11,5,8,50,7,1,34,31,62,13,57,192,94,85,16,365,281]),([0x00ff00ffff00ff00,w43,w58,w64,w89,w101],[10,5,3,14,4,114,37,2,32,1,25,15,44,21,202,220,226,290,598]),([w43,w57,w64,w76,w87,w101],[4,1,6,12,3,21,10,2,61,8,48,15,29,399,293,505,0]),([w43,w57,w58,w64,w76,w87,w101],[2,10,4,12,1,3,11,8,38,67,34,26,88,24,5,17,84,66,33,609,524,500,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w6,w58,w64,w76,w81,w101],[51,6,8,71,16,93,63,2,17,14,4,26,7,12,3,10,284,271,285,283,286,0]),([w23,w34,w64,w76,w81,w89,w101],[8,22,2,28,1,4,5,6,17,13,100,67,79,70,110,258,16,164,34,125,10,60,69,31,300]),([w34,w47,w64,w81,w89,w101],[3,72,19,80,1,8,126,56,2,6,118,110,16,74,69,9,18,313,271,309,0]),([w26,w58,w76,w81,w89,w101],[70,21,1,3,93,16,22,2,28,183,7,4,12,17,63,26,18,10,322,271,329,330,331,283,0]),([w18,w58,w64,w81,w89,w101],[49,9,3,1,7,215,17,4,22,56,16,26,110,13,280,332,307,283,0]),([w58,w64,w81,w84,w89,w101,w105],[7,8,75,22,9,28,13,6,17,65,84,5,1,149,191,31,89,69,16,322,345,346,0]),([w30,w58,w76,w81,w89,w101],[6,1,3,22,8,73,4,28,2,37,14,13,7,63,10,98,18,17,290,271,322,347,0]),([w21,w58,w64,w81,w89,w101],[56,22,3,1,4,2,14,153,6,28,7,63,118,9,225,18,17,290,322,275,276]),([w58,w64,w79,w81,w89,w101],[40,28,2,21,22,110,8,196,19,1,3,7,13,9,10,26,17,321,276,322,0]),([w35,w64,w76,w81,w89,w101],[1,6,4,97,3,21,56,2,8,41,80,9,74,18,299,300,290,271]),([w20,w55,w58,w64,w76,w89,w101],[3,8,1,2,10,24,4,5,12,25,38,22,43,13,39,74,107,59,46,299,387]),([w43,w58,w64,w69,w76,w89,w108],[2,5,3,12,57,17,28,38,34,36,69,31,43,70,68,81,54,51,197,180,104,92,102,30,16,66,120,20,478,489,274]),([w23,w34,w43,w64,w76,w89,w108],[2,4,57,1,5,126,12,28,6,13,38,100,81,51,36,102,16,34,69,31,135,93,66,20]),([w34,w43,w64,w76,w89,w104],[117,10,23,19,1,14,2,5,13,80,15,126,55,16,9,69,18,293,470,499,300]),([w43,w58,w64,w89,0xffffff33ff00ff00,w101],[1,18,154,32,23,15,8,27,82,17,7,9,54,101,109,299,401,513,533]),([w43,w58,w64,w84,w89,w105,w108],[2,15,28,8,13,12,9,175,7,3,57,31,65,5,180,92,192,120,44,30]),([w43,w54,w58,w64,w89,w101,w108],[2,3,8,44,10,1,32,157,11,13,34,62,52,94,16,407]),([w31,w43,w57,w76,w89,w101],[19,11,23,73,1,27,2,48,6,150,26,18,21,457,299,293]),([w35,w43,w63,w76,w89,w101],[8,80,41,2,27,1,23,58,6,11,18,21,156,486,299,293]),([w12,w31,w43,w58,w64,w76,w101],[8,2,11,6,158,41,4,5,12,64,30,3,38,34,77,26,36,385,592])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w2,w58,w64,w73,w76,w89,w101],[22,4,2,45,6,3,40,7,17,11,31,24,100,5,82,8,1,60,291,292,293,0]),([w2,w23,w58,w64,w76,w89,w101],[22,8,2,53,4,7,17,1,6,45,11,34,31,24,5,3,70,82,135,60,291,0]),([w2,w58,w64,w76,w83,w89,w101],[1,3,8,2,17,45,7,22,4,11,31,24,5,159,13,60,315]),([w2,w15,w58,w64,w76,w89,w101],[3,8,40,2,45,17,7,4,31,13,22,5,160,56,299,291]),([w2,w58,w64,w76,w84,w89,w101],[5,4,2,53,6,8,9,17,13,31,75,1,22,35,299,291]),([w58,0xf0a0f0a0ffaaffaa,w64,w76,w89,w101],[21,3,63,1,11,29,136,2,7,4,17,45,313,361,304]),([w2,0xcccccccc00440044,w58,w64,w76,w89,w101],[22,3,8,1,11,5,45,17,4,2,25,7,67,31,24,13,60,288]),([w27,w58,w76,w89,w101,w103],[13,1,3,52,2,5,32,93,24,36,18,39,7,407,299,433]),([w31,w58,w76,w89,w101,w103],[5,3,52,1,8,6,4,86,2,11,140,14,21,150,18,7,12,293,384,299,0]),([w6,w43,w58,w64,w76,w101,w108],[2,51,4,3,6,93,11,12,7,66,41,166,26,36,44,20,16,465,457,460,286,285,462]),([w26,w43,w58,w76,w89,w101,w108],[2,70,3,4,1,21,11,12,7,26,166,36,212,44,20,48,16,486,457,330,329,492,460]),([w34,w43,w57,w64,w76,w89],[3,12,4,2,10,14,29,5,1,80,23,19,49,9,105,18,68,126,15,55,295,470]),([w31,w34,w43,w58,w76,w89,w108],[2,4,3,1,57,5,12,78,121,28,36,68,102,73,38,69,31,81,51,66,52,165,368,457,0]),([w31,w34,w43,w58,w76,w89,w101],[3,2,1,52,4,8,78,5,121,13,73,38,26,31,172,79,170,57,165,299,383,368,0]),([w31,w58,w76,w89,w101,w109],[5,3,14,1,86,4,48,2,11,6,21,7,18,52,78,313,299,384,0]),([w31,w35,w43,w64,w76,w89,w101],[6,2,74,8,41,5,11,4,12,3,232,34,77,26,31,36,240,30,607,444]),([w31,w35,w43,w58,w76,w89,w101],[3,2,1,173,4,78,12,8,121,52,38,26,31,36,30,299,383,313])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w2,w47,w58,w64,w89,w101],[3,1,2,17,13,11,4,8,45,63,7,18,6,9,24,56,313,315,0]),([w2,w15,w58,w64,w89,w101],[25,4,2,45,17,11,82,118,8,63,3,40,7,18,9,1,24,13,324,291,0]),([w2,w55,w58,w64,w76,w89,w101],[22,3,8,1,11,5,4,2,25,45,31,24,17,60,313,342,0]),([w50,w58,w64,w76,w89,w101],[5,3,2,14,19,17,1,22,45,6,21,7,9,10,18,24,63,69,313,271,0]),([w2,w58,w64,w84,w89,w101],[6,63,21,45,9,4,11,7,113,17,13,8,75,31,24,135,1,361,357,291,0]),([w2,w24,w58,w64,w89,w101],[5,2,1,17,4,8,11,45,63,40,9,18,6,21,7,24,75,313,370,369,0]),([w2,w58,w64,w76,w89,w108],[2,13,4,1,3,17,21,45,8,18,6,7,9,22,299,288]),([w2,w19,w58,w64,w76,w89],[13,25,4,21,1,2,14,182,45,17,9,22,18,6,266,24,7,11,288,299]),([w6,w58,w64,w76,w101,w103],[51,6,8,71,10,93,11,24,2,4,47,7,3,14,39,15,9,36,12,286,401,285,0]),([w26,w58,w76,w89,w101,w103],[70,21,1,3,10,93,11,24,2,39,18,4,183,7,32,36,12,330,416,400,329,0]),([w30,w58,w76,w89,w101,w103],[3,10,1,37,86,2,14,4,39,32,7,13,18,237,98,313,422]),([w58,w64,w79,w89,w101,w103],[40,21,39,32,15,198,18,1,82,8,4,9,7,44,399,401]),([w35,w64,w76,w89,w101,w103],[5,3,74,1,4,14,6,108,2,116,156,21,18,9,12,293,396,299]),([w20,w58,w64,w89,w101,w108],[2,5,3,1,14,4,10,12,6,50,7,9,18,21,48,55,41,24,293,387,0]),([w34,w43,w58,w64,w76,w87,w108],[2,1,57,4,5,3,12,17,36,68,102,16,38,34,69,88,81,51,78,66,20,42,316,0]),([w35,w64,w76,w89,w101,w109],[5,3,14,1,108,41,4,2,56,6,21,9,18,118,74,97,313,299,472,0]),([w31,w35,w43,w76,w89,w101],[23,27,2,14,41,19,1,172,61,48,6,21,125,313,399])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w17,w58,w64,w81,w89,w101],[29,9,6,14,4,56,22,3,17,40,2,16,7,26,267,28,280,276,279,0]),([w13,w58,w64,w81,w89,w101],[7,17,75,8,1,19,29,56,6,22,9,13,40,26,297,277,296,280,0]),([w58,w64,w70,w81,w89,w101],[7,4,28,6,17,19,22,72,1,26,304,303,305,0]),([w58,w64,w67,w81,w89,w101],[28,9,6,8,118,63,19,16,17,7,2,75,26,280,322,323,0]),([0x33223322ffaaffaa,w58,w64,w76,w89,w101],[5,3,14,17,2,4,11,1,49,63,6,21,7,18,313,304]),([w51,w58,w64,w81,w89,w101],[75,128,53,63,16,1,13,56,4,26,72,8,297,303,360,0]),([w46,w58,w64,w81,w89,w101],[7,4,28,1,17,19,18,13,304,281,280,365,297,0]),([w2,w58,0xccccccccffeeffee,w64,w76,w89,w101],[22,1,3,8,17,45,4,7,5,11,2,144,39,60,288,315]),([w30,w58,w64,w76,w89,w101,w103],[6,10,8,47,2,39,4,13,20,7,3,130,52,34,77,59,198,43,41]),([w20,w28,w58,w64,w76,w89,w101],[5,8,2,10,13,4,47,3,41,34,22,43,25,24,6,52,86,59,299,387,0]),([w43,w58,0xf0f0f0f0c000c000,w76,w89,w104],[117,19,28,12,14,105,23,1,2,7,10,13,73,501,293,503]),([w58,w64,w79,w82,w89,w101],[40,28,8,4,101,5,82,2,22,3,124,9,10,17,321,281,0]),([w34,w58,w64,w76,w89,w108,w109],[1,5,3,57,2,39,12,68,102,30,24,81,54,51,67,77,66,120,22,76,31,43,17,387,0]),([w27,w43,w58,w89,w101,w108],[23,13,52,32,99,27,213,1,2,18,239,7,109,16,299,407,577,550]),([w35,w58,w64,w76,w89,w101,w109],[3,4,1,22,39,12,8,2,56,67,77,60,50,43,17,313,353,472]),([w58,w64,w76,w87,w101,w109],[5,3,14,1,24,4,22,2,48,6,21,7,9,47,10,17,313,299,592,391,0]),([w57,0xeeeeeeeeeeaaeeaa,w64,w76,w89,w101],[3,11,4,16,1,55,95,14,209,15,49,5,133,12,29,602,290]),([w12,w43,w57,w64,w76,w101],[23,11,19,33,27,1,2,6,41,8,158,9,26,481,299,293]),([w35,w43,w64,w76,w87,w101],[1,19,99,2,27,58,23,6,11,8,41,9,74,48,465,299,293]),([w31,0xafafafafafaaafaa,w58,w76,w89,w101],[5,11,4,12,150,14,264,121,6,21,78,48,3,616,290])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w55,w64,w73,w76,w81,w89,w101],[4,100,40,22,2,5,26,16,45,6,13,209,8,28,1,67,51,10,60,31,273]),([w58,w64,w72,w76,w81,w89,w101],[5,3,40,6,4,22,2,26,16,51,29,10,60,31,33,287,288,289,283,0]),([w47,w55,w64,w81,w89,w101],[3,19,56,16,45,72,26,118,1,74,151,2,80,18,313,304,309]),([w11,w58,w64,w76,w81,w101],[5,30,4,2,13,53,14,92,1,22,26,9,7,25,301,293,348,349,304]),([w57,w64,w76,w81,w89,w101],[1,6,8,45,3,21,16,2,4,9,10,18,299,295,290]),([w12,w58,w64,w76,w81,w101],[8,1,6,35,21,3,12,4,89,2,26,42,7,9,85,299,294,283,349,293]),([w2,w58,w64,0xf0f0f0f0fffafffa,w76,w89,w101],[22,5,4,6,53,11,8,17,9,3,13,34,2,189,47,25,60,35,288]),([w34,w58,w64,w76,w89,w103,w108],[1,3,5,205,2,39,36,122,246,96,12,24,247,54,51,38,66,255,20,31,43,76,17,387,428,0]),([w20,w34,w58,w64,w76,w89,w101],[3,1,4,2,10,39,8,5,38,22,43,17,13,24,74,79,59,299,387,0]),([w31,w58,w64,w76,w89,w101,w103],[6,15,8,5,11,4,47,2,36,3,34,77,115,96,43,12,445,376]),([w43,w58,w64,0xfcfcfcfcfc00fc00,w76,w89,w101],[2,10,12,6,3,4,11,40,41,38,34,26,31,24,100,5,8,1,59,33,472,287,470,473,459,460]),([w43,w57,w64,w76,w89,w104],[117,23,10,19,1,14,2,12,13,29,105,15,55,49,9,18,5,293,478,273,499]),([w43,w58,0xf0f0f0f0f0fcf0fc,w76,w89,w101],[23,27,19,12,61,14,49,2,1,6,7,18,21,78,15,55,295,293]),([w43,0xccccccccccc0ccc0,w64,w76,w89,w101],[23,27,19,12,61,14,49,2,1,6,128,18,21,53,15,55,295,293]),([w43,0xcccccccc0c000c00,w64,w76,w89,w101],[27,142,10,19,1,12,14,2,6,29,61,21,15,55,49,9,18,293,478,273]),([w31,w58,w64,w76,w89,w101,w109],[6,8,5,11,47,4,12,2,67,77,15,30,43,53,299,313,473]),([w43,w57,w63,w76,w89,w101],[4,1,6,12,3,21,10,2,61,8,49,41,55,399,293,603,0]),([w43,w57,w58,w63,w76,w89,w101],[2,3,10,12,1,8,11,4,38,67,174,26,31,24,5,28,84,59,33,608,473,497,0]),([w12,w43,w58,w63,w76,w101],[6,19,33,2,23,1,27,145,11,42,8,12,7,85,586,299,293]),([w31,w43,w58,w76,w87,w101],[73,19,27,11,23,6,1,2,52,8,78,7,26,48,504,299,293]),([w43,w49,w64,w76,w89,w101],[3,12,14,6,1,21,29,26,49,295,399,635,505,634])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w9,w58,w64,w66,w76,w81,w101],[5,13,25,26,2,22,33,35,9,8,4,162,29,10,302]),([w9,w43,w58,w64,w76,0xfff0f0f0fff0fff0,w101],[2,5,11,15,4,30,8,9,13,33,6,64,16,38,26,25,171,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w58,w64,w76,w89,w102,w103],[21,71,10,229,24,2,14,76,20,39,1,3,7,18,15,47,9,32,313]),([0x000033ff00000000,w36,w43,w58,w64,w76],[13,1,23,2,20,15,4,30,14,42,27,19,7,9,6,16,35,401,294]),([w43,w58,w64,w76,0xffff0f0000000000,w101],[1,6,27,23,2,10,4,41,20,16,14,7,9,19,15,17,33,401,316])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w58,w64,w76,w81,w89,w98,w101],[5,1,3,4,2,22,16,26,67,13,84,10,283,334,287,288,0]),([w58,w64,w76,w81,w90,w101],[54,6,1,8,16,3,22,2,45,26,7,4,14,42,9,25,12,293,304,349,348]),([w43,w58,w64,w76,0xffffcc0000000000,w101],[1,6,27,23,2,10,4,12,20,29,14,7,9,19,15,17,33,401,316]),([0x33ff000000000000,w36,w43,w58,w64,w76],[1,13,23,2,20,15,4,12,14,29,27,19,7,9,6,33,17,401,316]),([w43,w47,w64,w76,w89,w98,w101],[2,1,3,65,5,10,13,12,16,95,34,181,58,68,159,510,505,0]),([w43,w58,w64,w76,w96,w101],[23,12,14,19,2,10,7,1,17,24,90,33,319,313,513,0]),([0x0f00ffff0f000f00,w43,w58,w64,w76,w101],[27,12,142,14,19,2,15,61,35,33,9,6,302,313])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w58,w64,w76,w90,w101,w103],[54,3,10,6,14,4,24,2,20,76,7,1,25,15,47,9,62,12,313]),([w58,w64,w76,w89,0xffff00ffaaaa00aa,w101],[6,1,3,10,2,5,24,8,32,12,50,4,7,39,9,47,407,387,402]),([w43,0xcc00ffffcc00cc00,w58,w64,w76,w101],[23,61,7,19,42,8,15,35,13,9,16,6,313,481]),([w9,w43,w58,w64,w76,0xfff00000fff0fff0,w101],[2,5,25,11,15,13,3,9,30,33,64,4,8,16,38,26,70]),([w9,w43,w58,w64,w76,w88,w101],[2,5,3,11,13,25,30,1,16,96,94,290,512,620])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w58,w64,w76,w94,w101,w103],[6,1,50,2,5,92,8,24,132,4,36,59,7,9,39,47,14,12,407,434,387]),([w10,w43,w58,w64,w76,w84,w101],[2,51,4,33,13,30,3,15,8,9,7,50,16,6,129,1,171,20,0]),([w43,w58,w64,w94,w101,w108],[27,252,2,61,59,6,12,8,15,132,101,212,7,9,36,16,313,407])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w55,w58,w64,w76,w81,w85,w101],[3,1,22,2,8,26,4,5,25,16,17,10,163,88,33,313,344,0]),([w9,w58,w64,w76,w103,w107],[5,25,20,190,116,2,4,15,6,9,11,41,24,7,46,76,3,313,397,437]),([w9,w30,w43,w58,w76,w101],[25,11,13,8,1,10,4,2,161,42,37,14,73,7,403,290,549]),([w43,w58,w64,w76,0xffff0000cccccccc,w101],[3,10,13,4,14,12,42,1,20,2,37,7,15,25,9,29,290,553,540,534]),([w43,w57,w64,w76,w85,w101],[5,3,10,4,1,14,2,6,12,29,61,15,9,33,290,505,604,0]),([w43,w57,w58,w64,w76,w85,w101],[2,10,1,3,4,12,11,8,38,67,34,26,88,24,5,17,84,66,33,606,344,0]),([w9,w35,w43,w64,w76,w101],[5,3,74,4,14,6,2,11,1,106,30,25,12,214,290,614,556,612])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w47,w64,w81,w89,w99,w101],[29,3,9,1,22,26,6,17,50,56,72,8,303,309,307,308,0]),([w47,w58,w64,w81,w85,w101],[3,16,1,17,19,2,7,8,56,22,50,69,33,313,303,317,0]),([w15,w58,w64,w81,w85,w101],[9,29,17,3,7,8,19,110,22,40,26,56,13,1,33,280,326,316,327,0]),([w2,w4,w58,w64,w76,w89,w101],[22,71,2,45,17,7,3,63,1,21,8,11,31,24,5,4,51,0]),([w43,w64,w76,w89,w99,w104],[9,68,29,55,3,105,12,1,123,501,499,498,307,0]),([w43,w58,w64,w76,w85,w104],[117,23,10,19,1,14,2,12,13,29,105,17,15,7,9,33,293,500,316]),([w1,w15,w43,w58,w64,w85,w101],[2,3,5,40,11,4,16,17,10,7,8,20,58,44,13,34,88,141,33,326,0]),([w43,w48,w58,w64,w85,w101],[1,13,11,23,2,4,27,17,15,29,20,8,7,9,19,6,33,401,316,0]),([w9,w31,w43,w58,w76,w101],[3,5,52,8,11,6,2,4,1,161,238,25,14,73,165,290,583,618]),([w43,w58,w64,w76,w88,w101],[5,3,11,4,6,30,14,29,1,2,25,7,9,17,290,316,565,620,0]),([w43,w56,w58,w64,w76,w85,w101],[2,10,3,4,12,11,8,7,17,1,25,34,26,88,24,13,66,33]),([w9,0x3300333333003300,w43,w64,w76,w101],[25,11,5,6,2,65,33,58,30,23,1,14,257,27,9,74,12,35,403,302])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w4,w47,w64,w81,w89,w101],[29,3,17,1,7,118,26,13,72,65,50,303,309,310,312,0]),([w2,w58,w64,w76,w89,w99,w101],[22,3,1,2,17,7,4,21,45,11,144,24,54,5,60,8,333,291,293,0]),([w2,w58,w64,w76,w85,w101],[5,3,11,1,14,4,22,2,7,24,17,35,313,361,358,0]),([w9,w28,w58,w64,w76,w103],[11,5,15,13,3,47,2,4,9,6,116,41,96,30,403,313,378,0]),([w9,w20,w58,w64,w76,w101],[5,3,14,4,30,6,76,2,10,25,1,50,24,7,9,22,313,449,402,0]),([w4,w43,w64,w76,w89,w104],[68,9,29,57,123,71,17,15,105,117,23,12,65,501,499,310,502,457,0]),([w9,w43,w58,w64,w79,w101],[82,25,11,2,27,15,4,94,42,8,20,23,19,7,9,1,40,44,103,401,558,313,556,0]),([w9,0x00aa00ff00aa00aa,w58,w64,w76,w101],[5,6,3,111,14,64,30,42,2,10,50,7,9,35,24,628,290,402])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w2,w58,w64,w76,w86,w101],[5,3,1,11,45,22,14,13,4,17,2,7,31,24,361,288,344,389,0]),([w2,w9,w58,w64,w76,w89,w101],[22,5,3,1,13,11,2,25,31,43,87,4,17,54,51,60,89,45,35,391,292]),([w43,w58,w64,w76,w89,0xffffccccff00cc00,w101],[2,10,12,21,3,4,1,11,48,38,34,26,31,24,54,5,84,59,8,472,287,453,489,524]),([w4,w30,w43,w76,w89,w101],[11,3,7,73,17,8,6,2,10,20,72,23,1,37,65,136,14,98,119,422,538,539,0]),([w30,w43,w58,w76,w85,w101],[3,10,6,8,1,2,20,4,73,17,14,7,13,37,98,42,290,538,548]),([w9,w44,w58,w64,w76,w84,w101],[5,13,3,15,25,2,30,33,64,162,9,4,216,24,6,129,1,20,363]),([w35,w43,w64,w76,w85,w101],[5,3,74,4,1,14,2,6,97,99,58,9,41,106,290,612,514,613])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w20,w58,w64,w76,w89,w99,w101],[24,3,1,2,10,7,50,4,87,12,21,22,18,54,5,177,155,8,417,0]),([w43,w58,w64,w76,w93,w101],[93,6,11,27,23,2,4,41,14,15,20,29,7,9,19,17,16,401,464,0]),([w31,w43,w58,w76,w85,w101],[5,3,52,8,2,1,6,73,11,4,12,14,7,78,30,504,290,617])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w9,w47,w58,w64,w81,w101],[25,42,19,35,22,8,26,7,13,16,56,50,6,9,297,313,0]),([w9,w15,w58,w64,w81,w101],[25,7,42,8,19,35,40,22,56,110,3,9,26,16,13,297,325,317,0]),([w34,w58,w64,w76,w81,w85,w101],[3,1,22,2,4,8,5,17,16,10,163,69,88,42,313,321,343]),([w9,w58,w64,w81,w84,w101],[5,2,13,75,22,8,19,33,35,9,164,26,259,6,42,16,7,1,363,346,297,294,0]),([w9,w24,w58,w64,w81,w101],[5,30,19,35,8,2,6,9,22,26,16,75,10,313,302,371]),([w2,w58,w64,w76,w92,w101],[13,25,11,5,3,22,8,45,17,4,1,31,6,144,189,2,46,288,292,358,0]),([w34,w58,w64,w76,w85,w103],[15,1,9,8,3,20,24,36,5,14,107,12,103,418,425,343,313,0]),([w9,w43,w58,w64,w76,w104],[61,25,42,19,7,14,15,35,13,9,1,37,16,30,481,293,294]),([w43,w58,w64,w79,w85,w101],[40,2,17,27,10,82,4,101,8,23,20,1,7,9,88,62,15,11,42,321,401]),([w9,w43,w48,w58,w64,w101],[11,13,25,2,27,1,4,35,15,42,20,23,19,8,7,9,6,16,401,294]),([w34,w43,w58,w64,w76,w85,w108],[2,1,8,57,5,3,12,17,4,36,68,16,38,34,69,88,78,66,20,42,313,343,0]),([w1,w9,w43,w58,w64,w84,w101],[2,5,3,13,113,11,4,9,35,33,15,20,30,64,8,16,38,6,1,564,363]),([0x0000ffffff00ff00,w43,w58,w64,w76,w101],[33,1,2,23,4,6,27,11,14,42,41,321,290,294])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w2,w58,w64,w76,w89,w92,w101],[5,3,22,1,13,11,17,45,25,18,31,2,87,54,51,60,89,4,292]),([w20,w58,w64,w76,w85,w101],[5,3,14,1,12,4,47,2,10,6,50,7,9,22,46,313,402,0]),([w9,w36,w43,w58,w64,w76],[13,25,2,33,20,15,4,1,27,14,30,23,19,7,9,6,16,42,35,401,294]),([w31,w43,w58,w76,w89,w99,w101],[2,3,52,12,1,78,7,173,4,121,26,144,86,54,21,5,199,8,48,489,0]),([0x0000ffffcccccccc,w43,w58,w64,w76,w101],[3,10,4,13,1,14,33,53,20,2,37,7,15,9,30,290,536,514,552]),([w9,w43,w57,w64,w76,w101],[3,11,4,5,30,14,33,1,2,6,15,16,9,35,481,290,605]),([w9,w43,w49,w64,w76,w101],[25,5,30,10,23,61,2,6,8,33,136,27,9,35,16,15,302,634,505,635,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w58,w64,w76,w81,w89,w95,w101],[5,1,3,8,2,22,17,67,13,79,10,69,283,336,299,288,337,0]),([w10,w58,w64,w76,w81,w101],[14,30,71,2,53,51,6,4,1,63,3,7,9,26,281,293,348,349,0]),([w58,w64,w76,w89,w95,w103],[1,18,5,32,15,8,3,24,39,9,36,54,47,14,12,419,337,418,0]),([w10,w58,w64,w76,w101,w103],[51,71,10,14,4,11,6,46,2,7,3,1,24,39,15,9,30,313,407]),([w43,w58,w64,w76,0xffff0000cc000000,w104],[117,23,10,19,1,14,2,12,13,29,105,17,15,7,9,33,293,500,316]),([0x0000ffff0000cc00,w43,w58,w64,w76,w104],[23,105,42,19,14,7,15,35,68,13,1,16,9,30,481,293,294]),([w43,w47,w64,w76,w89,w95,w101],[2,1,3,8,5,10,13,97,95,34,124,58,37,510,299,0]),([w43,w58,w64,w76,w89,w95,w108],[2,5,1,57,12,17,3,38,34,69,31,43,36,54,51,68,78,66,120,20,102,30,134,16,337,478,274,460,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w4,w64,w76,w81,w89,w101,w105],[71,63,2,119,17,21,3,22,7,1,65,5,10,69,31,43,51,16,310,289,0]),([w58,w64,w76,w97,w101,w103],[6,1,10,2,54,3,8,24,132,4,155,39,7,9,36,47,14,12,407,408,387]),([w47,w64,w76,w89,w99,w101,w103],[3,1,24,2,10,21,13,55,87,20,54,5,133,70,62,8,139,147,67,12,404,308,0]),([w15,w58,w64,w76,w85,w101,w103],[3,40,5,10,8,24,2,4,7,13,20,160,58,122,66,62,46,12,293,401,326,327]),([w58,w64,w76,w85,w103,w105],[3,10,1,122,2,14,76,20,7,107,24,47,5,15,9,103,46,313,423,424]),([w4,w43,w64,w76,w89,w101,w104],[2,71,10,13,8,21,11,3,38,65,5,34,26,133,52,176,211,123,16,499,504,502,0]),([w4,w43,w47,w64,w89,w101,w108],[2,71,21,44,13,10,11,3,1,38,65,133,34,31,43,62,20,52,203,94,59,85,16,465,312,0]),([w4,w43,w64,w76,w89,w105,w108],[2,71,17,57,12,123,13,119,7,3,68,65,5,34,69,31,251,98,78,250,44,20,51,502])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w9,w58,w64,w73,w76,w81,w101],[8,33,26,2,6,3,35,7,4,22,40,64,16,100,5,110,42,1,10,283,294,0]),([w9,w58,w64,w76,w81,w84,w101],[5,13,3,4,33,2,30,8,9,35,215,163,64,16,6,75,1,15,22,294]),([w4,w20,w58,w64,w76,w89,w101],[71,24,2,10,50,8,7,1,3,12,21,5,4,22,43,51,177,59,46,313,0]),([w53,w58,w64,w76,w89,w101,w103],[3,10,8,32,24,2,4,39,7,71,21,5,160,52,167,34,62,43,12]),([w9,w17,w43,w58,w64,w76,w101],[2,5,6,3,14,40,4,33,7,30,42,64,16,20,138,10,0]),([w9,w43,w58,w64,w70,w76,w101],[2,10,6,4,30,8,35,9,13,15,64,127,16,38,46,90,106,1,0]),([w43,w58,w64,w97,w101,w108],[178,23,2,61,10,6,44,132,8,1,15,109,7,9,62,16,313,407]),([w9,w43,w58,w64,w67,w76,w101],[2,5,6,10,4,30,35,9,15,8,64,127,16,7,46,3,460,0]),([w9,w43,w58,w64,w68,w76,w101],[2,11,13,15,4,30,8,9,6,33,35,64,20,16,38,106,3]),([w9,w43,w58,w64,w65,w76,w101],[2,5,11,15,4,35,8,33,9,13,6,64,16,38,26,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_G6x23 : List StP := [([w4,w47,w64,w76,w89,w101,w103],[71,21,10,13,8,1,24,2,3,90,65,67,20,51,133,59,62,46,43,12,411,312,0]),([w9,w58,w64,w76,w77,w101,w103],[5,3,1,13,11,46,96,2,25,4,450,403,452,0]),([w43,w64,w76,w89,w99,w101,w104],[2,10,3,21,13,65,11,34,26,133,52,70,176,211,8,54,68,16,499,498,504,500,505,0]),([w36,w43,w58,w64,w76,w85],[1,13,23,2,4,20,15,12,29,27,14,7,9,19,6,17,33,401,316]),([w43,w47,w64,w89,w99,w101,w108],[2,3,44,10,21,1,13,11,109,55,133,34,139,147,38,62,5,20,70,52,8,16,308]),([w43,w58,w60,w64,w66,w76,w101],[2,10,30,53,13,8,9,15,20,7,46,151,70,3,586])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x23_ok : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
noncomputable def stop_G6x24 : List StP := [([w9,w34,w58,w64,w76,w81,w101],[3,1,4,26,2,8,22,5,64,17,33,42,10,103,313,358,0]),([w9,w15,w43,w58,w64,w101,w108],[2,40,11,5,82,10,8,3,4,7,94,64,44,13,34,169,58,52,33,401,325,0]),([w9,w30,w43,w58,w64,w76,w101],[2,11,6,8,35,42,4,10,13,7,64,20,29,3,34,77,130,52]),([w9,w34,w43,w58,w64,w76,w108],[2,3,8,11,5,30,4,103,1,42,64,66,17,96,13,33,38,34,26,236,20,294,481]),([w9,w43,w58,w64,w84,w101,w108],[2,5,113,11,13,3,15,4,9,30,64,8,12,38,96,6,74,1,94,565,363]),([w9,w43,w58,w64,w76,w78,w101],[2,5,25,6,4,30,35,11,8,64,14,29,38,34,26,96,184,1,20,583,358])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x24_ok : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
noncomputable def stop_G6x25 : List StP := [([w9,w28,w58,w64,w76,w81,w101],[5,13,8,26,2,22,3,4,35,64,29,33,6,10,313,378]),([w58,w64,w76,w91,w101,w103],[5,6,1,59,8,3,11,24,2,4,39,18,7,25,47,9,155,30,387,446,349,348,388]),([w43,w58,w64,w71,w76,w101],[2,10,12,25,42,13,4,23,20,37,40,14,9,15,72,19,35,403,475,0]),([w9,w43,w58,w64,w76,w79,w101],[2,5,25,4,30,42,40,8,64,37,3,127,66,12,38,34,20,313,558,358,0]),([w9,w43,w58,w64,w76,0xfff0fffffff0fff0,w101],[2,13,3,11,15,30,8,9,33,5,25,162,4,29,38,26,70,1,20,481,556]),([w9,w28,w43,w58,w64,w76,w108],[2,5,4,41,11,3,30,35,13,116,29,96,171,94,33,38,34,26,6,214,20,378,313,477]),([w9,w31,w43,w58,w76,w89,w101],[3,2,5,52,11,25,13,48,4,73,121,70,92,104,38,26,31,43,140,54,51,170,179,30,383,561,618]),([w9,w31,w43,w58,w64,w76,w101],[2,11,15,6,5,8,35,4,30,64,29,3,38,34,77,26,96,358,348])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x25_ok : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
noncomputable def stop_G6x26 : List StP := [([w2,w9,w58,w64,w76,w101],[5,3,11,14,4,22,6,2,25,1,35,7,9,46,17,103,313,344,292,390,0]),([w58,w64,w76,w80,w89,w101],[21,3,48,1,63,6,11,8,28,18,7,4,361,288,297,338,394]),([w9,w23,w58,w64,w76,w101,w103],[11,10,1,6,8,4,46,2,76,7,24,5,3,70,130,77,30,405,403]),([w9,w15,w58,w64,w76,w101,w103],[3,10,5,40,8,4,46,2,76,7,127,24,13,20,160,58,169,30,317,325]),([w9,w58,w64,w76,w84,w101,w103],[5,13,3,15,25,4,96,46,2,8,9,127,24,6,129,1,20,30,432,363]),([w9,w20,w58,w64,w76,w89,w101],[5,3,2,10,13,25,87,48,4,24,34,22,31,43,70,54,51,52,104,92,59,85,46,299,387,402]),([w9,w43,w58,w64,w77,w84,w101],[2,13,3,11,15,5,113,30,33,127,9,216,4,208,12,38,6,74,129,1,363,477])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x26_ok : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL stop_G6x8)) (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11))) (BN (BN (BL stop_G6x12) (BN (BN (BN (BL stop_G6x13) (BL stop_G6x14)) (BL stop_G6x15)) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BL stop_G6x19))))) (BN (BL stop_G6x20) (BN (BN (BL stop_G6x21) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BL stop_G6x26))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LL stop_B stop_W stop_I5 stop_G6x11_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x13_ok) (LL stop_B stop_W stop_I5 stop_G6x14_ok)) (LL stop_B stop_W stop_I5 stop_G6x15_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LL stop_B stop_W stop_I5 stop_G6x19_ok))))) (LN (LL stop_B stop_W stop_I5 stop_G6x20_ok) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x22_ok) (LL stop_B stop_W stop_I5 stop_G6x23_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x24_ok) (LL stop_B stop_W stop_I5 stop_G6x25_ok)) (LL stop_B stop_W stop_I5 stop_G6x26_ok))))))
noncomputable def stop_G7x0 : List StP := [([w28,w58,w64,w76,w81,w89,w101],[5,4,2,41,13,53,14,22,26,7,25,3,10,45,301,272,375,295,271,304,0]),([w19,w58,w64,w76,w81,w89,w101],[5,3,14,2,1,12,4,6,21,48,26,16,22,41,10,153,313,299,338,281,0]),([w58,w64,w73,w76,w89,w101,w103],[18,10,8,24,40,6,3,39,32,36,37,4,1,14,12,403,397,282,387,399,0]),([w23,w58,w64,w76,w89,w101,w103],[15,11,8,47,9,39,7,6,4,1,37,14,36,83,18,12,397,298,403,387,399,293,398,406,0]),([w47,w58,w64,w76,w89,w101,w103],[3,24,2,14,1,4,10,13,39,6,7,18,5,20,90,15,47,9,55,62,12,313,404,314,275,395,400,396,0]),([w58,w64,w76,w83,w89,w101,w103],[1,18,8,24,3,5,32,50,4,39,36,37,90,13,47,9,10,14,12,403,320,387,395,275,299,0]),([w15,w58,w64,w76,w89,w101,w103],[40,4,39,5,2,47,3,10,8,37,7,1,21,18,13,20,58,15,9,55,12,399,401,387,395,400,293,396,324,275,0]),([w33,w58,w64,w76,w89,w101,w103],[83,4,18,24,14,11,50,13,36,39,1,9,5,10,6,58,47,12,403,415,387,395,0]),([w58,w64,w76,w84,w89,w101,w103],[39,3,13,21,83,91,18,4,24,9,50,8,7,1,12,399,397,396,357,401,293,364,0]),([w24,w58,w64,w76,w89,w101,w103],[5,24,2,14,4,15,1,36,39,40,21,18,3,50,7,47,9,91,12,313,395,404,366,396,400,433,0]),([w58,w64,w75,w76,w89,w101,w103],[1,5,8,18,3,6,32,15,24,14,37,4,25,9,39,47,11,36,62,17,403,387,386,398,414]),([w1,w58,w64,w76,w89,w101,w103],[5,3,1,4,14,2,11,24,6,39,36,7,47,9,153,18,17,293,407,387,404,338,396,395,0]),([w20,w58,w64,w76,w89,w101],[5,3,1,14,12,39,4,6,9,50,55,7,18,21,47,22,435,313,299,287,269,0]),([w36,w43,w58,w64,w76,w89,w101],[1,13,18,32,4,23,15,27,14,6,11,7,9,401,410,274,506,478,301,507,287,459,460,0]),([w43,w58,0xccffccff00000000,w64,w76,w89,w101],[1,13,11,4,23,18,14,27,12,15,6,9,22,36,41,48,401,421,274,455,287,489,453]),([0x000f000f00000000,w43,w58,w64,w76,w89,w101],[13,4,32,18,12,15,8,7,1,11,16,3,47,83,53,48,301,401,569,287,455,478]),([0x00ff00ff00f000f0,w43,w58,w64,w76,w89,w101],[1,4,6,53,9,3,14,10,20,48,15,7,398,399,301]),([w43,w58,w64,w76,w78,w89,w101],[5,4,12,6,2,8,53,26,184,20,48,301,399,564,570,287,561,0]),([w31,w43,w58,w64,w76,w89,w101],[21,48,18,91,4,6,7,61,53,3,8,29,301,564,561,287,455,478,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w34,w58,w64,w76,w81,w89,w101],[14,1,3,2,22,28,53,5,4,26,13,16,21,79,9,10,63,18,281,342,301,270,274,283,289,356,290,0]),([w55,w58,w64,w76,w89,w101,w103],[3,11,8,1,10,21,18,24,4,7,25,14,39,107,36,87,12,398,313,340,399,341,396,0]),([w0,w58,w64,w76,w89,w101,w103],[11,18,37,14,4,15,13,24,9,5,39,194,87,12,403,313,404,0]),([w34,w43,w47,w64,w76,w89,w101],[23,2,14,19,97,72,10,1,5,80,21,37,6,16,95,9,18,15,126,55,81,313,455,510,0]),([w43,w58,w64,w76,0xff33ff3300000000,w89,w101],[1,14,37,23,10,18,17,20,28,27,9,19,15,53,11,57,16,401,281,354,287,489,453]),([w18,w43,w58,w64,w76,w89,w101],[49,1,23,2,14,10,5,13,20,144,37,58,281,461,299,399,460,0]),([w30,w43,w58,w64,w76,w89,w101],[7,15,4,41,32,28,18,6,8,72,3,11,301,485,347,455,457,0]),([w19,w43,w58,w64,w76,w89,w105],[1,18,14,10,19,23,17,12,68,13,20,28,9,15,41,53,57,16,117,99,5,48,403,281]),([w21,w43,w58,w64,w76,w89,w101],[14,2,13,1,28,23,41,19,5,20,9,10,6,321,281,313,0]),([w43,w58,w64,w79,w89,w101],[23,20,19,154,27,40,8,28,82,15,9,101,32,11,18,21,354,455,398,299,281,0]),([w43,w58,w64,w76,w79,w89,w101],[14,99,1,2,23,5,19,37,41,9,82,13,28,20,321,281,354,287,399,444,0]),([w34,w43,w58,w64,w76,w89,w108],[14,1,2,57,17,23,5,28,12,19,53,99,9,105,18,68,41,48,16,27,81,281,407,274,295,545,0]),([0x00000000ffffff00,w43,w58,w64,w76,w89,w101],[91,21,3,18,1,13,7,11,12,17,24,33,290,565,407,590,388]),([w43,w58,w64,w76,w77,w89,w101],[28,9,1,3,6,21,11,268,7,12,26,299,564,460,481,455,339,287,399,401,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w58,w64,w76,w81,w89,w101,w107],[5,2,22,4,14,45,7,1,25,29,53,3,10,301,290,272,304,295,271,0]),([w58,w64,w76,w81,w89,w100,w101],[1,6,21,18,3,28,14,16,63,7,55,60,22,17,4,319,299,283,272,0]),([w58,w64,w76,w81,w89,w101,w108],[1,6,8,3,21,2,12,26,4,48,41,9,11,22,18,299,274,281,290,270,338,289,295,301,283,0]),([w43,w58,w64,w73,w76,w89,w101,w108],[2,4,11,12,6,3,7,40,41,138,26,31,36,100,5,82,8,1,66,44,20,30,16,470,457,299,282,454,453,274,471,463,474,0]),([w23,w28,w43,w58,w76,w89,w101],[4,11,37,1,73,3,53,32,23,111,152,19,5,10,8,78,70,16,143,403,301,347]),([w23,w43,w58,w64,w76,w89,w101,w108],[2,8,11,12,1,6,4,7,5,3,34,26,31,36,70,82,135,98,66,44,20,30,16,486,481,274,299,293,298,406,489,492,0]),([w19,w23,w43,w58,w64,w76,w89,w101],[2,14,4,12,10,37,83,20,1,7,6,11,16,3,34,31,36,98,114,30,398,313,298,406]),([w43,w58,w64,w76,w89,w101,w104],[23,10,72,19,2,1,14,37,61,7,9,68,5,15,293,274,481,443,470,497,301,500,287,472,453,459,460,0]),([w43,w47,w58,w64,w89,w101,w108],[23,2,72,44,19,10,1,11,8,6,15,109,55,26,7,9,18,62,5,20,81,101,16,313,470,314,412,512,455,0]),([w43,w58,w64,w76,w83,w89,w101,w107],[2,8,50,5,41,25,1,29,7,9,37,20,4,31,90,13,146,3,10,155,35,16,474,295,516]),([w15,w43,w58,w64,w89,w101,w108],[2,40,8,10,27,154,11,82,19,23,7,1,101,15,57,9,58,109,55,321,274,470,401,354,399,324,0]),([w43,w58,w64,w76,w89,w101,0xffffffff33003300],[1,32,72,23,19,12,37,14,2,50,9,36,79,5,48,16,403,293,274,287,269,455,459,460]),([w43,w55,w64,w76,w89,w101,w105],[10,13,1,21,4,25,14,2,37,68,15,119,9,38,28,16,401,290,541,457,273,0]),([w0,w34,w43,w64,w76,w89,w101],[23,72,32,1,21,19,2,37,79,14,80,38,28,16,398,293,300,290,0]),([w19,w34,w43,w58,w64,w76,w89],[14,1,23,12,5,19,20,10,28,17,99,27,80,57,68,114,398,281,410]),([w43,w58,w64,w84,w89,w101,w108],[9,4,6,101,91,11,8,5,7,3,135,50,13,1,44,48,16,399,564,431,357,401,369,0]),([w43,w58,w64,w76,w89,w101,0xfffffffffff0fff0],[27,2,3,15,19,12,14,61,1,21,48,7,18,47,53,91,20,16,301,293,455,459,460,478,561,0]),([w43,w58,w64,w76,w89,w101,0xffffffff0f000f00],[27,15,142,19,2,1,14,12,61,6,21,91,48,18,36,98,293,281,523,274,561,459,460,287,478,455,0]),([w43,w58,w64,0xf0fff0ff00000000,w76,w89,w101],[1,6,18,32,27,4,23,12,15,14,7,36,11,48,401,436,274,575,281,287,478,459,460]),([w24,w28,w43,w58,w76,w89,w101],[27,2,3,73,111,52,19,143,71,150,121,13,20,98,184,16,18,41,21,313,457,561,576,0]),([w24,w43,w58,w64,w89,w101,w108],[27,2,101,111,19,15,8,48,11,40,6,21,50,91,26,3,20,7,9,18,36,16,313,577,453,431,512,366,281,0]),([w27,w43,w58,w76,w89,w101],[18,21,28,1,32,13,23,12,93,7,576,380,457,379,460,299,586,474,0]),([w1,w43,w58,w64,w89,w100,w101],[13,2,25,91,49,32,27,17,23,7,11,1,20,12,61,407,565,274,295,0]),([w43,w58,w64,w75,w89,w101,w108],[27,61,19,10,14,2,37,9,44,15,32,62,113,12,109,16,403,293,398,0]),([w43,w58,w63,w76,w89,w101,w108],[18,23,21,1,48,11,7,14,26,4,36,44,20,16,313,564,299,473,486,561,0]),([w31,w43,w58,w76,w89,w101],[23,73,27,19,1,52,6,14,61,48,7,21,78,150,18,561,457,301,504,293,299,523,0]),([w1,w19,w43,w58,w64,w89,w101],[1,13,32,18,15,4,23,11,27,182,202,14,61,7,9,6,12,19,401,274,295,301,0]),([w43,w58,w64,0xf0fff0fff0f0f0f0,w76,w89,w101],[12,21,15,4,27,32,18,7,29,53,19,8,3,48,398,301,459,460]),([w9,w43,w58,w64,w74,w76,w101],[27,23,2,19,11,8,30,6,42,1,14,16,7,9,26,35,313,460,481,358,348,556,477,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w58,w64,w76,w81,w89,w101,w105],[2,3,1,22,8,28,53,13,37,4,63,84,5,9,10,18,16,290,281,270,289,301,274,283,0]),([w6,w43,w58,w64,w76,w101],[29,9,15,8,6,193,11,71,12,93,20,14,462,285,460,455,407,281,0]),([w43,w58,w64,w76,w89,w101,0xffffffff0c0c0c0c],[9,15,32,19,28,7,8,25,1,17,84,5,78,57,16,313,485,478,341,347,460]),([w43,w58,w64,w69,w76,w89,w101],[1,6,18,32,27,4,23,17,15,14,28,7,16,57,401,484,488,274,287,352,478,299,0]),([w23,w34,w43,w64,w76,w89,w101],[8,9,126,15,19,32,28,6,5,7,1,27,152,37,13,100,70,16,111,83,14,57,398,486,300,491,0]),([w43,w58,w64,w76,w89,w101,0xffffffff00cc00cc],[23,27,2,10,1,17,14,19,28,61,9,18,6,21,15,53,55,16,293,281,459,460,453,489]),([w26,w43,w58,w76,w89,w101],[49,18,32,1,112,23,70,12,10,4,11,183,492,329,455,301,486,407,460,0]),([w43,w55,w58,w64,w76,w89,w101,w108],[2,3,8,11,5,12,4,25,1,38,34,26,36,30,16,407,313,281,457,544,340,356,401,455,467]),([w43,w58,w64,w76,w84,w89,w101,w105],[2,8,15,3,17,13,4,7,9,6,50,53,31,39,84,5,129,1,20,115,42,16,489,345,547,0]),([w30,w43,w58,w76,w89,w101],[23,20,73,19,1,72,14,28,7,98,37,11,347,455,504,474,301,486,293,403,0]),([w43,w58,w64,w76,w89,w105,w108],[2,14,23,12,68,17,105,19,28,13,1,41,53,48,9,18,5,84,44,20,281,293,550,443,0]),([w43,w58,w64,0xf3f3f3f3f0f0f0f0,w76,w89,w101],[4,28,15,41,21,27,32,18,7,19,8,3,398,301]),([w34,w43,w58,w64,w76,w84,w89,w101],[2,4,3,15,83,8,17,5,9,53,13,16,38,31,39,74,79,129,1,20,115,42,299,345,357,455,0]),([w11,w43,w58,w64,w76,w101,w107],[27,20,2,19,15,45,29,9,13,1,25,146,92,33,301,293,457,581]),([w43,w57,w64,w76,w89,w101,w108],[27,23,2,14,19,12,11,1,6,21,48,26,41,44,10,16,313,399,472,444,603,457,505,481,0]),([w43,w57,w58,w64,w76,w89,w101,w108],[2,1,8,3,11,12,4,38,34,26,31,36,66,44,10,30,16,313,299,544,472,545,444,457,481,0]),([w35,w43,w64,w76,w89,w101],[27,58,80,23,19,1,41,14,6,9,74,156,21,18,11,444,455,611,403,300,299,293,0]),([w12,w43,w58,w64,w76,w101,w108],[27,23,2,14,19,48,11,1,99,21,6,26,41,44,145,33,313,399,471,592,481,474,621,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w36,w43,w58,w64,w76,w89],[16,20,27,23,19,1,28,14,6,18,21,15,12,32,410,274,401,301,506,478,507,0]),([w35,w43,w64,w76,w89,w101,w108],[27,23,2,14,19,12,1,11,6,21,48,26,41,44,58,80,313,399,444,470,472,610,612,474,0]),([w43,w58,w64,w76,w87,w101,w108],[9,3,21,1,48,11,7,19,14,26,36,44,20,16,313,564,299,524,465,592,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w2,w58,w64,w76,w89,w101],[13,25,11,4,21,2,45,63,17,1,14,3,18,7,9,6,24,313,361,269,287,0]),([w28,w43,w58,w76,w89,w101,w107],[21,11,4,18,41,32,25,27,71,142,13,29,146,19,23,45,73,301,401,457,579]),([w43,w58,w64,w89,w100,w101,w108],[9,6,91,3,32,109,7,11,1,36,4,44,16,407,299,564,550,0]),([w7,w43,w58,w64,w89,w101,w108],[2,109,27,55,6,23,32,1,91,11,26,66,20,7,9,4,36,41,16,321,407,281,459]),([w31,w43,w58,w76,w89,w101,w108],[23,27,2,14,19,41,1,11,48,6,7,26,36,44,52,73,313,321,523,399,561,457,0]),([w19,w43,w58,w64,w89,w101,w108],[1,19,13,2,99,10,32,11,207,14,44,34,15,48,114,403,299,398,269])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w58,w64,w73,w76,w81,w89,w101],[12,18,3,40,63,6,8,17,37,28,1,10,26,281,272,282,274,290,0]),([w23,w58,w64,w76,w81,w89,w101],[7,17,22,8,83,4,29,6,1,37,26,3,10,60,302,272,298,274,290,301,0]),([w47,w58,w64,w81,w89,w101],[1,3,4,16,13,28,8,63,9,26,56,50,7,17,314,274,303,301,297,271,275,0]),([w58,w64,w76,w81,w83,w89,w101],[7,17,3,8,1,14,21,37,29,256,22,13,9,50,302,321,275,0]),([w15,w58,w64,w81,w89,w101],[3,2,8,16,19,28,40,110,118,7,63,26,13,17,324,280,304,297,281,274,0]),([w15,w58,w64,w76,w81,w89,w101],[40,17,7,8,3,29,14,13,22,56,9,10,302,321,281,274,0]),([w58,w64,w81,w84,w89,w101],[6,28,9,8,29,19,22,13,164,5,75,26,7,1,17,272,357,304,345,274,0]),([w58,w64,w76,w81,w84,w89,w101],[6,8,29,9,21,28,83,3,4,7,1,15,17,345,299,272,274,0]),([w24,w58,w64,w81,w89,w101],[6,21,28,4,9,63,12,1,8,75,10,26,29,17,272,366,274,281,295,0]),([w34,w58,w64,w76,w89,w101,w103],[3,1,4,11,10,21,18,14,39,7,24,194,17,398,313,342,396,399,356,0]),([w58,w64,w76,w89,w101,w103,w107],[11,9,25,1,21,10,47,14,4,7,167,3,18,41,24,398,313,404,0]),([w58,w64,w76,w89,w101,w103,w108],[5,3,2,14,1,11,4,36,6,21,140,18,7,116,9,62,20,12,24,313,399,395,404,338,396,400,0]),([w17,w43,w58,w64,w76,w89,w101],[6,18,14,29,23,40,5,20,10,28,281,461,299,399,0]),([w43,w58,w64,w76,0xff0cff0cff0cff0c,w89,w101],[6,8,3,12,7,21,1,29,9,11,22,4,10,302,399,479,480]),([w13,w43,w58,w64,w76,w89,w101],[28,3,7,4,1,6,13,40,20,5,10,12,295,461,399,278,293,401,481,0]),([w43,w58,w64,w70,w76,w89,w101],[37,10,7,4,12,28,19,18,55,72,1,457,345,359,494,0]),([w43,w58,w64,w76,w89,w104],[117,23,105,19,16,14,7,28,13,15,29,443,274,481,501,301,470,0]),([w25,w43,w58,w64,w76,w89,w101],[15,8,9,29,12,6,5,32,1,3,111,19,11,302,486,515,489,480,0]),([w43,w58,w64,w67,w76,w89,w101],[18,12,50,14,40,6,28,5,138,4,3,29,281,461,277,489,460,401,293,0]),([w1,w15,w43,w58,w64,w89,w101],[3,7,17,4,10,29,82,11,27,40,8,23,9,20,15,59,44,13,302,315,281,324,412,0]),([w43,w58,w64,w68,w76,w89,w101],[20,7,4,6,12,28,19,11,18,32,457,345,455,518,519,0]),([w55,w58,0xeeeeeeeeaaaaaaaa,w64,w76,w89,w101],[11,4,25,7,16,14,10,12,181,3,39,84,49,457,401,295,356]),([w0,w43,w55,w64,w76,w89,w101],[11,4,25,32,7,21,12,49,13,72,23,19,27,84,79,457,401,295,269]),([w43,w48,w58,w64,w89,w101],[20,23,19,16,1,27,8,49,9,32,11,6,29,18,15,21,355,274,455,559,401,301,0]),([w43,w51,w58,w64,w76,w89,w101],[128,53,50,3,13,4,1,12,24,5,8,481,345,563,494,460,293,401,0]),([w1,w43,w58,w64,w84,w89,w101],[5,9,8,29,15,113,19,17,11,27,6,7,23,50,20,115,12,61,135,1,49,345,565,357,431,369,295,401,0]),([w43,w58,w64,w76,0xfff0fff000000000,w89,w101],[83,6,14,27,10,19,17,49,23,20,2,7,15,11,44,29,401,345,567,287,455,478]),([0x00000000fff0fff0,w43,w58,w64,w76,w89,w101],[27,23,9,15,1,19,17,14,49,61,21,29,7,18,91,293,345,459,460,478,455]),([w43,w46,w58,w64,w76,w89,w101],[9,12,14,50,1,29,111,4,13,281,461,481,572,457,0]),([w28,0xafafafafaaaaaaaa,w58,w64,w76,w89,w101],[11,4,6,10,53,13,14,5,260,45,457,397,301,582,401]),([w28,w43,w58,w64,w76,w89,w101,w108],[2,5,8,11,3,13,4,41,12,34,26,31,116,6,66,29,403,313,566,457,544,375,582,407,0]),([0x00cc00cccccccccc,w43,w58,w64,w76,w89,w101],[1,18,16,10,8,23,19,28,12,32,37,9,261,15,29,403,274,594,595,489]),([w43,w58,w64,w76,0xfff0fff0f0f0f0f0,w89,w101],[6,4,9,41,28,15,14,27,20,25,7,19,142,83,398,274,596,455,478]),([w31,w43,w58,w64,w76,w89,w101,w108],[2,6,8,5,11,41,4,12,38,34,26,31,36,44,15,30,29,299,564,544,561,457,313,0]),([w43,w56,w58,w64,w76,w89,w101],[3,12,61,2,8,29,15,23,9,19,25,13,281,481,622,0]),([w43,w58,w64,w65,w76,w89,w101],[9,6,91,41,4,27,28,61,7,14,19,13,25,565,489,568,274,478,455,0]),([w19,0xaaffaaffaaaaaaaa,w58,w64,w76,w89,w101],[1,5,14,18,6,3,4,12,10,20,99,207,24,114,48,403,398,414,544,448,387])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w55,w58,w64,w76,w81,w89,w101],[25,8,7,12,22,5,45,4,26,3,9,13,28,84,10,60,302,340,301,270,341,290,304,0]),([w0,w58,w64,w76,w81,w89,w101],[3,22,7,4,14,16,13,37,9,45,5,28,79,10,302,290,301,270,289,304,0]),([w58,w64,w76,w89,w101,w103,w105],[18,10,14,4,39,13,3,6,11,107,5,15,9,17,24,403,313,395,404,0]),([w28,w58,w64,w76,w89,w101,w103],[5,11,8,15,18,13,71,4,47,9,14,25,6,116,41,403,395,375,313,399,376,0]),([w58,w64,w76,w89,w100,w101,w103],[6,2,91,39,5,3,1,32,24,7,36,4,12,407,397,440,396,299,0]),([w7,w58,w64,w76,w89,w101,w103],[5,3,1,6,2,24,55,32,36,39,7,14,12,407,397,441,387,396,0]),([w19,w58,w64,w76,w89,w101,w103],[1,5,14,6,3,32,15,4,18,36,9,11,24,116,153,140,12,403,448,398,338,447,387,414]),([w43,w55,w64,w73,w76,w89,w101],[4,12,18,6,10,49,32,21,152,37,100,27,19,25,13,28,1,14,398,457,458,273,0]),([w43,w58,w64,w72,w76,w89,w101],[40,6,11,4,27,18,23,12,14,15,49,20,9,401,455,466,467,287,299,274,459,460,0]),([0x00000000fcfcfcfc,w43,w58,w64,w76,w89,w101],[32,23,18,1,49,7,13,12,37,8,5,14,293,469,455,299,274,460,290]),([0x0c0c0c0c00000000,w43,w58,w64,w76,w89,w101],[11,4,3,53,7,49,15,14,9,13,25,20,28,5,31,6,295,401,482,287,483]),([0x000000000c0c0c0c,w43,w58,w64,w76,w89,w101],[32,7,142,19,53,10,49,5,3,28,1,295,293,469,460]),([w23,w43,w55,w64,w76,w89,w101],[4,11,83,6,16,5,32,27,152,111,19,12,100,10,8,84,70,28,29,49,398,295,490]),([w43,w47,w55,w64,w76,w89,w101],[23,2,5,10,72,12,49,19,21,55,95,18,1,58,68,151,159,80,313,457,472,510,0]),([w43,w58,w64,w76,0xffccffcc00000000,w89,w101],[25,4,37,11,7,45,16,23,14,27,9,20,19,15,12,401,295,287,269,489,453]),([0x00000000ffccffcc,w43,w58,w64,w76,w89,w101],[23,20,7,5,19,45,16,14,1,6,12,9,18,21,50,32,293,295,459,460,453,489]),([0x00cc00cc00000000,w43,w58,w64,w76,w89,w101],[40,4,32,15,7,12,9,37,29,13,11,8,28,5,31,49,295,401,429,287,489,453]),([0x0000000000cc00cc,w43,w58,w64,w76,w89,w101],[23,7,5,10,19,12,14,49,61,1,20,28,9,18,6,21,15,29,55,295,293,453,460,459,472,489,0]),([w33,w43,w55,w64,w76,w89,w101],[83,4,11,14,16,18,12,13,5,23,74,58,27,72,9,6,1,37,10,19,80,29,49,403,273,457]),([w43,w58,w64,w76,0xff00ffccff00ffcc,w89,w101],[3,8,12,5,1,7,28,50,37,21,29,9,22,90,13,10,295,399,516,460,529]),([w43,w58,w64,0xfcfcfcfcf0f0f0f0,w76,w89,w101],[12,21,15,4,27,32,18,49,7,53,19,8,3,398,301,459,460]),([w43,w58,w64,w76,0xffccffccff00ff00,w89,w101],[23,7,4,16,21,11,1,37,8,29,9,26,159,13,20,14,321,302,472,287,399]),([w43,w58,w64,0xf0f0f0f0fcfcfcfc,w76,w89,w101],[12,13,10,4,18,32,49,3,8,53,25,15,403,301,487]),([w43,w58,w64,w76,0xff00ff00ffccffcc,w89,w101],[1,4,6,16,2,21,50,20,9,12,8,29,10,49,403,399,295]),([w34,w43,w58,w64,w76,w89,w101,w108],[2,3,4,1,11,5,8,12,38,34,26,28,313,407,545,544,299,295,342,455,488,401,0]),([w43,0xccccccccc0c0c0c0,w58,w64,w76,w89,w101],[25,4,53,11,128,49,32,5,19,10,13,1,398,295,578]),([w11,w43,w58,w64,w76,w101],[9,15,6,27,29,11,8,92,30,1,4,20,14,477,374,460,474,457,301,349,293,407,0]),([w43,0xc0c0c0c0cccccccc,w58,w64,w76,w89,w101],[53,10,4,1,23,49,18,32,9,19,12,5,8,15,403,295,460,459]),([w43,w54,w58,w64,w76,w89,w101],[157,3,28,32,1,13,34,10,12,295,494,585,460,407,293,0]),([w43,w58,w64,w76,w89,0xffffff0000000000,w101],[37,14,3,10,27,9,1,17,16,32,7,23,11,44,319,460,589,401,287,455,478]),([w58,w64,w76,w89,w101,w108,w109],[5,3,14,2,1,4,48,6,7,9,11,41,44,22,18,24,313,321,377,338,0]),([w43,w57,w64,w76,w89,w101],[27,23,19,16,1,10,6,2,61,14,21,12,49,472,457,481,295,603,505,293,299,0]),([w43,w57,w58,w64,w76,w89,w101],[3,4,7,10,12,61,1,49,5,28,84,295,457,481,472,443,287,341,293,0]),([w35,w43,w58,w64,w76,w89,w101,w108],[2,3,4,1,11,12,8,38,34,26,31,36,66,44,20,30,28,313,299,470,544,472,444,486,465,474,0]),([w12,w43,w58,w64,w76,w101],[19,145,33,27,23,1,6,2,14,158,41,11,9,592,460,474,481,621,294,299,349,293,407,0]),([w43,0xcc00cc00cccccccc,w58,w64,w76,w89,w101],[10,4,1,23,12,18,29,32,9,13,19,5,28,8,80,15,49,403,295,460,459,410]),([0x00ff00ff00ff0000,w43,w58,w64,w76,w89,w101],[49,6,18,1,4,23,27,7,10,14,20,28,32,299,580,401,478,455])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w43,w58,w64,w76,w89,w98,w101],[1,11,18,21,23,4,12,15,29,32,13,8,401,455,525,526,460,287,299,274,0]),([w43,w58,w64,w76,w89,w101,w102],[15,21,71,18,32,7,1,3,6,17,42,16,290,485,407,530,350,0]),([w43,w58,w64,w76,w90,w101],[178,23,20,19,42,6,1,7,12,14,11,351,457,460,555,556,407,293,349,0]),([w0,w43,w58,w64,w76,w90,w101],[20,7,3,19,12,49,10,2,54,25,42,13,79,457,293,295,540,522]),([w0,w43,w58,w64,w76,0xffff000033330000,w101],[23,20,7,19,55,49,5,17,12,1,79,295,293,469,351]),([w43,0xcccccccccccc0000,w58,w64,w76,w89,w101],[157,71,32,28,10,4,12,23,21,1,295,526,401,627]),([w9,w43,w52,w58,w64,w76,w101],[25,11,42,8,23,15,35,2,136,20,9,4,13,65,16,5,403,302,630]),([w9,w43,w58,w64,w66,w76,w101],[6,11,9,30,25,27,8,42,20,15,35,136,7,93,4,14,29,398,302,631,556,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([0x00000000ffffcccc,w43,w58,w64,w76,w89,w101],[13,25,10,2,1,21,20,7,49,12,24,33,407,290,469,527,351]),([w9,w43,w58,w60,w64,w76,w101],[25,10,42,4,23,30,2,19,20,9,265,13,8,11,17,5,15,35,403,302,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w43,w58,w64,w76,w97,w101],[178,23,132,19,16,1,6,14,2,15,29,9,12,439,460,274,496,478,495,301,0]),([w0,w43,w64,w76,w89,w99,w101],[3,12,2,10,32,21,29,112,23,6,5,119,72,8,302,469,407]),([w43,w55,w58,w64,w76,w85,w101],[25,11,2,4,5,14,12,1,15,29,7,9,22,88,17,84,33,401,430,313,526,344,321,514,0]),([w0,w43,w58,w64,w76,w85,w101],[1,10,4,2,14,25,13,12,37,15,5,17,9,24,79,33,403,290,546,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w58,w64,w76,w81,w89,w99,w101],[3,12,2,21,63,1,17,7,10,26,8,302,272,328,271,274,290,0]),([w58,w64,w76,w81,w85,w101],[6,29,5,1,3,22,8,17,12,2,4,14,26,7,10,33,272,344,316,321,290,349,348,0]),([w9,w58,w64,w76,w101,w103],[5,6,3,20,1,8,15,11,46,4,2,25,14,76,96,9,403,358,313,449,398,0]),([w43,w47,w64,w76,w89,w99,w101],[9,29,15,3,21,12,6,112,1,20,5,8,494,510,307,508,0]),([w43,w47,w58,w64,w76,w85,w101],[23,2,12,10,19,14,17,7,1,24,5,20,90,33,313,494,317,344,514,0]),([w43,w58,w64,w76,w83,w85,w101],[1,2,16,4,8,17,34,50,22,88,90,13,10,14,33,403,321,480]),([w15,w43,w58,w64,w76,w85,w101],[40,2,17,8,29,27,10,19,37,7,23,1,13,20,58,66,33,321,461,316,514,401,293,327,0]),([w33,w43,w58,w64,w76,w85,w101],[83,14,12,2,19,17,5,10,16,34,22,58,33,403,316,318,519,344]),([w4,w43,w58,w64,w76,w89,w101,w108],[2,71,11,12,21,8,7,3,1,5,4,34,26,36,51,44,20,16,512,465,457,293,335,528,462,0]),([w43,w58,w64,w75,w76,w85,w101],[1,5,2,4,23,10,17,14,37,22,88,24,25,11,12,44,33,403,599,597,316,344]),([w1,w43,w58,w64,w76,w85,w101],[27,23,2,19,1,13,17,14,61,16,20,12,7,114,33,293,565,316,624,344,514,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w0,w4,w43,w64,w76,w89,w101],[25,7,11,20,49,23,13,12,21,112,119,72,65,79,407,295,469]),([w43,w53,w58,w64,w76,w89,w101],[14,2,16,1,23,10,32,5,19,37,29,9,21,28,321,281,460,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w9,w58,w64,w76,w81,w101],[5,6,3,1,8,33,22,26,4,7,35,25,14,42,30,9,10,358,302,372,289,313,348,0]),([w0,w9,w43,w58,w64,w76,w101],[25,10,4,2,14,1,13,30,37,15,5,42,16,9,46,106,403,290,557,0]),([w34,w43,w58,w64,w76,w85,w101],[1,11,23,2,4,5,14,17,15,7,20,16,88,79,42,401,424,532,313,344,514,321,0]),([w43,w58,w64,w76,w89,0xffff00ff00000000,w101],[1,6,18,32,27,4,23,12,15,8,7,36,11,14,401,274,593,580,281,287,478,460]),([w9,w43,w58,w64,w76,w89,w101,w108],[2,5,3,11,1,13,25,48,4,38,34,26,140,109,20,49,512,471,544,338,588,358,348,481,474,477,0]),([w43,w58,w64,w76,w91,w101],[27,23,132,19,6,30,1,29,14,2,115,9,11,388,460,274,281,295,623,301,349,0]),([w1,w9,w43,w58,w64,w76,w101],[27,23,19,14,2,61,35,33,6,20,30,16,9,186,302,293,358,348,477,0]),([w19,w43,w58,w64,w76,w85,w101],[1,13,14,19,2,99,5,11,16,34,10,22,114,30,403,321,580,625,344])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w43,w58,w64,w76,w89,w95,w101],[1,18,21,32,23,17,15,8,27,13,79,57,401,532,531,465,460,274,287,299,0]),([w10,w43,w58,w64,w76,w101],[19,20,33,193,23,1,6,2,53,30,14,15,11,9,350,460,455,554,281,293,407,349,0]),([w43,w58,w64,w76,w94,w101],[9,6,29,27,14,12,15,132,92,1,574,573,281,460,274,295,0]),([w43,w52,w58,w64,w76,w89,w101],[28,10,1,23,12,18,14,9,20,13,136,5,4,65,15,29,403,295,351,630])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w58,w64,w76,w89,w99,w101,w103],[10,2,1,3,24,21,11,39,7,112,36,8,12,407,397,328,396,387,399,0]),([w58,w64,w76,w85,w101,w103],[6,15,5,11,1,3,24,2,14,4,7,36,46,12,397,313,344,403,348,349,0]),([w58,w64,w76,w89,w101,w103,w110],[15,11,3,5,1,14,18,4,87,39,7,48,313,397,401,348]),([w4,w43,w64,w76,w89,w101,w105],[11,7,3,119,21,9,15,53,20,13,112,72,37,5,23,1,16,407,485,455,535,310,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w9,w58,w64,w76,w81,w89,w101],[6,21,45,25,48,26,1,2,22,7,28,3,4,10,272,283,358,295,297,271,299,348,0]),([w9,w43,w58,w64,w73,w76,w101],[2,25,11,6,4,30,42,15,14,10,64,20,16,138,37,1,40,403,476,477,460,294,0]),([w9,w23,w43,w58,w64,w76,w101],[20,7,42,8,19,15,35,1,6,11,111,16,3,302,477,493,398,405,293,403,0]),([w9,w43,w47,w58,w64,w76,w101],[23,7,19,14,42,10,30,13,16,9,5,20,6,90,15,35,313,481,460,358,348,477,0]),([w9,w43,w58,w64,w76,w83,w101],[25,4,42,8,11,23,35,2,19,20,9,5,16,90,13,50,10,302,403]),([w9,w15,w43,w58,w64,w76,w101],[25,7,42,8,19,10,23,35,5,37,40,9,127,16,13,20,30,58,15,302,327,317,477,293,401,0]),([w9,w33,w43,w58,w64,w76,w101],[83,11,4,2,33,14,13,30,20,23,1,19,9,50,16,5,10,72,6,58,42,35,403,294,358,348,477,0]),([w43,w58,w64,w76,w85,w101,w105],[1,2,10,4,14,3,17,13,37,84,5,42,16,403,290,485,551,316,321,0]),([w9,w43,w58,w64,w76,w84,w101],[2,5,4,30,14,42,3,13,15,9,83,7,50,64,25,16,1,371,477,481,547,556,294,401,293,0]),([w9,w24,w43,w58,w64,w76,w101],[27,30,14,19,15,33,16,3,34,151,35,302,313,477,460,358,348,0]),([w43,w58,w64,w76,w89,w101,0xffffffff0000ff00],[6,11,3,27,9,1,32,12,7,55,4,99,23,30,407,564,274,592,287,281,478]),([w9,w43,w58,w64,w75,w76,w101],[37,3,14,25,27,19,20,9,10,35,42,7,16,23,1,11,30,94,398,294,358,348,556,481])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w4,w58,w64,w76,w89,w101,w103],[1,18,10,24,71,8,21,32,36,4,177,112,12,403,397,400,335,0]),([w43,w58,w64,w76,w89,w99,w101,w108],[2,3,11,12,21,4,1,7,34,26,36,54,5,44,20,8,16,512,470,299,328,520,481,523,521,274,459,0]),([w9,w43,w55,w58,w64,w76,w101],[25,11,4,23,8,5,19,20,27,30,33,16,13,42,10,188,398,302,358,348]),([w43,w58,w64,w76,w85,w101,w108],[9,3,27,19,14,11,12,1,7,26,36,44,20,30,16,313,564,601,344,321,514,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w58,w64,w76,w81,w89,w101,w110],[6,5,45,3,9,22,48,1,7,28,272,283,293,297,295,299,271,393,348]),([w9,w43,w58,w64,w76,w101,w105],[2,11,19,15,8,13,9,103,6,20,17,76,188,5,33,403,313,477,0]),([w9,w34,w43,w58,w64,w76,w101],[3,11,4,1,9,5,14,103,10,7,64,20,17,33,76,106,398,562,313,358,556,0]),([w9,w43,w58,w64,w76,w101,w107],[6,11,1,25,9,4,5,14,35,10,7,3,398,290,456,438,0]),([w9,w28,w43,w58,w64,w76,w101],[11,5,8,2,19,13,3,35,15,20,14,29,25,34,6,403,584,477,313,358,0]),([w9,w43,w58,w64,w76,w101,w108],[27,23,2,14,19,11,6,30,25,1,12,96,94,20,33,313,290,477,452,512,471,358,481,556,0]),([w9,w19,w43,w58,w64,w76,w101],[23,14,2,19,20,10,1,7,30,12,11,33,96,186,313,398,626,358]),([w9,w43,w58,w64,w76,w77,w101],[25,5,30,7,6,23,11,14,35,217,208,4,12,9,26,46,20,302,633,632,471,358,401,452,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w4,w58,w64,w76,w81,w89,w101],[3,7,63,17,1,49,21,26,8,4,10,295,272,335,290,283,0]),([w9,w58,w64,w76,w89,w101,w103],[1,5,11,6,18,3,15,25,4,87,140,48,403,397,400,358,399,387,349,0]),([w4,w43,w47,w64,w76,w89,w101],[9,29,3,17,21,10,13,72,112,90,65,23,1,20,44,494,510,310,511,0]),([w4,w33,w43,w64,w76,w89,w101],[83,156,16,18,21,50,8,12,13,23,112,5,72,65,17,10,136,49,403,519,310]),([w9,w44,w58,w64,w76,w101],[5,6,3,20,162,30,15,25,11,64,7,217,42,35,4,24,9,358,302,460,629,474,290,401,348,404,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL [])) (BL stop_G7x8)) (BN (BN (BL stop_G7x9) (BN (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BL stop_G7x12)) (BL stop_G7x13))) (BN (BL stop_G7x14) (BN (BN (BL stop_G7x15) (BN (BL stop_G7x16) (BL stop_G7x17))) (BN (BL stop_G7x18) (BL stop_G7x19))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LL stop_B stop_W stop_I6 stop_G7x13_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x16_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LL stop_B stop_W stop_I6 stop_G7x19_ok))))))
noncomputable def stop_G8x0 : List StP := [([w58,w64,w76,w89,w101,w103],[5,1,3,10,8,6,24,4,39,32,9,36,21,15,47,14,11,18,7,12,287,397,269,0]),([w34,w43,w58,w64,w76,w89,w101],[1,8,2,10,23,28,53,32,19,21,11,15,14,13,16,9,18,79,455,341,398,281,532,287,274,460,356,407,0]),([w28,w43,w58,w64,w76,w89,w101],[9,6,15,11,19,14,27,29,13,41,53,25,20,3,45,456,582,403,301,455,274,287,457,0]),([w7,w43,w58,w64,w76,w89,w101],[21,12,3,28,1,27,32,9,19,6,14,7,55,8,456,274,591,407,287,455,281,295,460,0]),([w19,w43,w58,w64,w76,w89,w101],[2,5,3,14,1,19,6,99,32,15,48,9,21,41,11,38,18,114,414,403,274,398,299,455,453,459,460,287,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w43,w58,w64,w76,w89,w101,w105],[2,10,1,8,23,17,28,6,32,19,11,15,53,14,9,18,37,84,5,16,455,352,485,403,281,293,453,474,274,459,460,420,0]),([w43,w58,w64,w76,w89,w101,w107],[9,6,15,27,19,32,29,14,7,41,25,1,53,11,3,45,456,373,301,457,293,398,455,274,0]),([w43,w58,w64,w76,w89,w100,w101],[9,6,29,91,27,3,32,12,1,456,460,381,474,274,299,481,455,0]),([w43,w58,w64,w76,w89,w101,w108],[2,5,3,4,1,61,99,6,14,48,7,9,18,21,41,44,20,338,564,274,321,293,455,460,287,453,414,459,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w58,w64,w76,w81,w89,w101],[5,1,3,8,16,6,22,4,28,9,14,12,21,29,63,26,7,10,18,17,287,272,274,269,0]),([w43,w58,w64,w73,w76,w89,w101],[18,10,12,3,28,40,8,6,14,11,138,22,37,1,456,455,454,281,274,403,0]),([w23,w43,w58,w64,w76,w89,w101],[28,32,12,15,19,152,14,9,7,83,37,11,29,456,406,295,455,274,486,0]),([w43,w47,w58,w64,w76,w89,w101],[3,12,14,72,1,28,19,9,15,7,5,90,274,276,494,481,301,455,287,275,460,459,0]),([w43,w58,w64,w76,w83,w89,w101],[2,16,1,8,23,20,37,19,12,28,14,50,21,29,32,11,9,18,90,10,455,413,480,274,299,403,275,460,0]),([w15,w43,w58,w64,w76,w89,w101],[2,3,8,16,40,27,10,19,37,28,12,14,21,7,34,58,275,281,481,457,517,274,455,509,460,299,0]),([w33,w43,w58,w64,w76,w89,w101],[83,14,12,2,23,28,19,32,6,29,5,10,9,50,18,58,11,274,455,306,519,301,474,287,460,0]),([w43,w58,w64,w76,w84,w89,w101],[9,6,28,12,19,14,27,15,13,7,3,83,50,456,364,457,274,299,345,455,0]),([w24,w43,w58,w64,w76,w89,w101],[21,12,111,28,19,91,2,6,7,8,3,40,50,29,456,274,571,295,281,287,455,0]),([w43,w58,w64,w75,w76,w89,w101],[37,25,14,16,21,2,20,19,23,1,49,15,29,38,9,18,11,12,32,44,274,447,597,281,295,401,287,455,301,460,414,0]),([w1,w43,w58,w64,w76,w89,w101],[5,3,14,16,1,2,61,19,6,7,9,17,21,29,20,12,114,49,274,339,302,565,281,301,287,455,460,459,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w43,w55,w58,w64,w76,w89,w101],[2,3,10,4,1,14,11,16,27,25,49,12,34,22,31,13,84,356,407,457,455,467,295,274,459,460,287,420,401,0]),([w0,w43,w58,w64,w76,w89,w101],[2,25,10,4,13,12,1,14,29,32,37,23,49,7,18,11,5,79,403,420,457,468,455,459,274,295,460,356,481,293,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w43,w58,w64,w76,w89,w99,w101],[9,15,29,4,1,21,3,12,32,11,8,456,455,520,460,407,274,281,0]),([w4,w43,w58,w64,w76,w89,w101],[7,20,17,3,112,1,12,10,11,4,16,34,456,460,528,295,455,274,407,0]),([w43,w58,w64,w76,w85,w101],[9,6,15,29,27,19,14,11,3,1,12,17,7,22,33,456,349,348,0]),([w43,w58,w64,w76,w89,w101,w110],[9,15,5,45,6,3,11,1,28,7,48,22,456,460,392,481,474,401,293,455,274,348,0]),([w9,w43,w58,w64,w76,w101],[2,5,3,20,6,19,33,14,1,11,15,25,7,9,30,42,35,348,477,460,459,0]),([w9,w43,w58,w64,w76,w89,w101],[6,11,9,45,27,25,15,28,48,3,20,4,7,456,460,348,302,474,287,455,274,401,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL []) (BN (BL stop_G8x2) (BL stop_G8x3)))) (BL [])) (BL [])) (BL stop_G8x4))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x4_ok))
noncomputable def stop_G9x0 : List StP := [([w43,w58,w64,w76,w89,w101],[2,5,3,10,4,12,1,28,14,6,32,7,9,18,21,15,29,11,269,456,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (17361588550007190442 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xf0f0c0ccf3aaf3aa
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨1, by decide⟩
    let r1 : Row := ⟨33, by decide⟩
    let r2 : Row := ⟨35, by decide⟩
    let r3 : Row := ⟨43, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [0,3]⟩,⟨.not, [5]⟩,⟨.and, [6,7]⟩,⟨.or, [1,4]⟩,⟨.and, [9,5]⟩,⟨.or, [8,10]⟩,⟨.and, [1,3]⟩,⟨.and, [4,5]⟩,⟨.or, [12,13]⟩,⟨.not, [14]⟩,⟨.or, [2,15]⟩,⟨.and, [16,11]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128701__k12

theorem PEqualNP.Outside.V_meta_128701__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588550007190442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588550007190442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128701__k12.LB.upper, PEqualNP.Outside.V_meta_128701__k12.LB.lower⟩
