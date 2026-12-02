import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126499__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf0f0f0f0ff00ff00f0f0f0f0ff00ff00f0f0f0f0ff00ff00f0f0f0f0ff00ff00
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff0000ff00ff00ffff0000ff00ff00ffff0000ff00ff00ffff0000ff00ff00
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xff881100ff881100ff881100ff881100ff881100ff881100ff881100ff881100
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5050505055005500505050505500550050505050550055005050505055005500
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x30f030f03300330030f030f03300330030f030f03300330030f030f033003300
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffff0000ff005500ffff0000ff005500ffff0000ff005500ffff0000ff005500
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff0f0ff00ff00fffff0f0ff00ff00fffff0f0ff00ff00fffff0f0ff00ff00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffff0000ff003300ffff0000ff003300ffff0000ff003300ffff0000ff003300
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1050105011001100105010501100110010501050110011001050105011001100
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffff505088880000ffff505088880000ffff505088880000ffff505088880000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffff0000ff881100ffff0000ff881100ffff0000ff881100ffff0000ff881100
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffff5050ff005500ffff5050ff005500ffff5050ff005500ffff5050ff005500
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffff30f0ff003300ffff30f0ff003300ffff30f0ff003300ffff30f0ff003300
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffff1050ff881100ffff1050ff881100ffff1050ff881100ffff1050ff881100
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (4, 36), (40, 8), (32, 36), (40, 44)]
def r1sG : List Nat := [0, 4, 4, 40, 32, 40]
def r2sG : List Nat := [8, 12, 36, 8, 36, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [44152935417864]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000022000000220101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

def isoMv_56 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 8), (3, 19), (9, 8), (10, 8), (9, 25), (10, 26), (11, 27), (16, 24), (17, 19), (17, 25), (18, 19), (18, 26)]
def r1sG : List Nat := [0, 3, 9, 10, 9, 10, 11, 16, 17, 17, 18, 18]
def r2sG : List Nat := [8, 19, 8, 8, 25, 26, 27, 24, 19, 25, 19, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057621512]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db16a5fbd6e39a061352543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fa0a0a0a0000f0ff0f0000f000f00c0c0c0c5050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68d466e446c46884
  | 5, 0, 0 => 0x68d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8335607ff8007cc6aca9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x50275200dff2afdd628ad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (4, 36), (9, 8), (40, 8), (13, 12), (32, 36), (37, 36), (40, 44), (45, 44)]
def r1sG : List Nat := [0, 4, 4, 9, 40, 13, 32, 37, 40, 45]
def r2sG : List Nat := [8, 12, 36, 8, 8, 12, 36, 36, 44, 44]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [49672052279304]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8ccd959580b37b3d7fefc1c27abd39526d6501a2
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cf0300000303000000000cccf03000000000cccc000000033000000330088880000888830300000303
  | 0, 1 => 0x333300003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8361436174261543241432104
  | 5, 0, 0 => 0x32614
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31ea60be80f4338aa159
  | 0, 1 => 0x3f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x313e60efc4f133b00019
  | 0, 1 => 0x3ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa90ba0d6a69388dd90d2d7506c932c223db6e974
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (4, 36), (6, 38), (10, 8), (40, 8), (14, 12), (32, 36), (34, 38), (46, 38), (40, 44), (46, 44)]
def r1sG : List Nat := [0, 4, 4, 6, 10, 40, 14, 32, 34, 46, 40, 46]
def r2sG : List Nat := [8, 12, 36, 38, 8, 8, 12, 36, 38, 38, 44, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775875651592]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 34
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe2ca5b1f29b3213f08516d7ec9d8a3dec70fbdde650e1fccd8c08c7c35f6814b50d7448b2642b4ba44de69e9eba379c98d551ea90721d768fddffb58f6b1d3b8842bb557bc1298c79d063e8662cfb12528307634a21cfc93a683008371afb2f3713f7913677dc1a2ba1c39619167b130f96984d0e8293550d54b17909b1b29b08a8b58606b7efe2
  | 5, 0 => 0xf007c948d97ab5ead9456f18d2ed3719c59b7b69c44c091aadd82a4b9eba379c9b4ce1c87bc1298c72c78a1561d03a915fba8dea528307633ed72c813743dafd3677dc1a17665aa412a8842b
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a111540001115402a8000002a850500000505aa000000aa0141400001555622200002222000000005555
  | 0, 1 => 0xaaa00000aaa1400000014002a8000000000505000000000aaaa0000aa01100000011002aa800000000555500000000
  | 0, 2 => 0x220000002200141400015556aaa80002800555500004444aaaa0000a0a141400001400088880000888850500000000
  | 0, 3 => 0x1515000015152aa200002aa2505000004040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c41419e20419c20441e25440c30443dc145b4e1441c2541b02041b58144302545a0ea448ce1441cc54184804188204
  | 4, 0, 1 => 0x40d8a440485440c364a8ce1440d444384a04a0d81440d91419d40440d81440ce6498d81440e41440e24441d45440c244
  | 4, 0, 2 => 0x40f01440cf74
  | 5, 0, 0 => 0x40f470a810338511919c2a819c2050206c0a206d38540818488878ce1540cec0aad0338540338408819c245a20670a810709500819d49340ce15
  | 5, 0, 1 => 0x2067705503384aa040cf14
  | 6, 0, 0 => 0x40ce14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa4ebdf18f5b1e70a5fb5805f
  | 0, 1 => 0xe7ea40e20a00ff0a50e20fa0
  | 0, 2 => 0x4205fffe0ff8feea404a75a0
  | 0, 3 => 0xb5ef78a48
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfce38c38c031c73fff308073
  | 0, 1 => 0xfffc42c00f8cfff000f8cf8c
  | 0, 2 => 0xc73073fcef8cfcefcecf7000
  | 0, 3 => 0xfcef7bf8c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9456f18cc5d2063c59b7b69c2e1b4959f194e239c87f46d9029312a8bedc36c73140e8517665aa4089b14a3
  | 5, 0 => 0xdd72ead4c28cd7a4ba375f731b93d660
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 8, 9)] (by decide +kernel) (by decide +kernel) low_56

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 32, 36)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_58 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_46

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 19), (4, 36), (6, 38), (7, 23), (16, 48), (17, 19), (17, 49), (18, 19), (18, 50), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (32, 36), (32, 48), (33, 49), (34, 38), (34, 50), (35, 51), (37, 36), (37, 53), (39, 38), (39, 55)]
def r1sG : List Nat := [3, 4, 6, 7, 16, 17, 17, 18, 18, 20, 21, 21, 22, 22, 32, 32, 33, 34, 34, 35, 37, 37, 39, 39]
def r2sG : List Nat := [19, 36, 38, 23, 48, 19, 49, 19, 50, 52, 23, 53, 23, 54, 36, 48, 49, 38, 50, 51, 36, 53, 38, 55]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [43049113887780]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000003ff0f03e0ece318df90c69
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeb56adbff9f27e0ece35ada91ce9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 8), (3, 19), (9, 8), (10, 8), (40, 8), (9, 25), (10, 26), (11, 27), (16, 24), (16, 48), (17, 19), (17, 25), (17, 49), (18, 19), (18, 26), (18, 50), (32, 48), (33, 49), (34, 50), (35, 51), (40, 56), (41, 57), (42, 58), (43, 59)]
def r1sG : List Nat := [0, 3, 9, 10, 40, 9, 10, 11, 16, 16, 17, 17, 17, 18, 18, 18, 32, 33, 34, 35, 40, 41, 42, 43]
def r2sG : List Nat := [8, 19, 8, 8, 8, 25, 26, 27, 24, 48, 19, 25, 49, 19, 26, 50, 48, 49, 50, 51, 56, 57, 58, 59]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [47464405534728]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 6
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe23171ba730a8292670c46a45cfaedf4518fca9731a80ded
  | 6, 0 => 0xff8168a2e4fac21bdf9b2bafb5f0be629113e5437d6da218771306257407ca1a5bafac8c
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c50505050505050500f000f000f000ff0f0f0f00000000f000f000f000f00a0a0a0a0a0a0a0a3030303030303030000f0f00000f0f
  | 0, 1 => 0xf0c0f0c0f0c0f0cf0f0a0a0f0f0a0af0f0f0f0f000000f0f0f000f0f0f00f0000000f000000f0c0c0c0f0c0c0cf0f00000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc837254ba725472505489325487655432105
  | 6, 0, 0 => 0x48372560437205483720648e372604872554d83726483a7264b837260483215
  | 7, 0, 0 => 0x483725
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcce0ca55e3590fff03ff0010f000fcaa1ca6331f35ff00ff
  | 0, 1 => 0xfce0feaaffa6ff0010f0fffc000000cce0ca00ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcce4c255c35d0fb602ff9200f049fdaa3ca2331b3d00001d
  | 0, 1 => 0xfcedffffffe2ffdbe0fffffff049e0fcede2ffffe2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 17
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf0dd32ccecb908c5d0fd74167c8c19e37c29bd067302874e641c84cb533c5b15511efd4444c40fa43dbfdf082f47939728a53d0b1c2b91e019e357940f63a6900f0260ba
  | 6, 0 => 0xebb17d13bc640ccdbb341e12a693b8829374a8b27d43f9b478f12a1a6ecbae436cb2dc48638b81de4638bc0343cbfcf33d562263104786800f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x26100e10021000003a10000010000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x21ecc69b22688
  | 6, 0 => 0x78000001e03
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 9, 25)] (by decide +kernel) (by decide +kernel) low_45

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 10, 26)] (by decide +kernel) (by decide +kernel) low_46

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 8), (3, 19), (4, 12), (4, 36), (6, 38), (7, 23), (9, 8), (10, 8), (40, 8), (9, 25), (10, 26), (11, 27), (13, 12), (14, 12), (13, 29), (14, 30), (15, 31), (16, 24), (16, 48), (17, 19), (17, 25), (17, 49), (18, 19), (18, 26), (18, 50), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (32, 36), (32, 48), (33, 49), (34, 38), (34, 50), (35, 51), (37, 36), (37, 53), (39, 38), (46, 38), (39, 55), (40, 44), (40, 56), (41, 57), (42, 58), (43, 59), (45, 44), (46, 44), (45, 61), (46, 62), (47, 63)]
def r1sG : List Nat := [0, 3, 4, 4, 6, 7, 9, 10, 40, 9, 10, 11, 13, 14, 13, 14, 15, 16, 16, 17, 17, 17, 18, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 32, 32, 33, 34, 34, 35, 37, 37, 39, 46, 39, 40, 40, 41, 42, 43, 45, 46, 45, 46, 47]
def r2sG : List Nat := [8, 19, 12, 36, 38, 23, 8, 8, 8, 25, 26, 27, 12, 12, 29, 30, 31, 24, 48, 19, 25, 49, 19, 26, 50, 28, 52, 23, 29, 53, 23, 30, 54, 36, 48, 49, 38, 50, 51, 36, 53, 38, 38, 55, 44, 56, 57, 58, 59, 44, 44, 61, 62, 63]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [51879699023880]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 9
  | 5 => 120
  | 6 => 741
  | 7 => 1443
  | 8 => 411
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeac921038e6334fa82d338236f878d916ccf5b982fc5c113261a862113da7f900e93a972
  | 5, 0 => 0x8cc16f068a7c399788551c89874bb82585c46d1c84d1312480b5c70d803cff7a7b4412a07a8b14e77761b22d763dd137712d8f636eb321426e9542aa693a3d096899e9ea667c8dac63b550a25e9fd3645b95ea7757f5302755981178547cc16c5086aeff5063d34d504fa1f84fba1e874c65335046f7f845427d57c93fe93f9a3e7e2b0f3e1243ff3d3d7a5f3b111b11391988be389f62c2366156c535c8d41f351342122df8a2a72bc293472ac6996d277fcc5722214b3c21e50496207208e81e28e8fb1d24b8421b12929115f0111015c60b6c146e86dd141e92b613e021691321048111bfeafe11aa12090c3dfa730a46e3a007ede7d105f9c31300df2f26
  | 5, 1 => 0xffd559effc9fe8dcf9ddcc9bf957bc40f7058ed7f6f3c518f5471072f4a99b9ef317b92ef1bb5ab3f0ebb2a1ef18329ceaeeda05e5358d28e266af7bdc461dbadb088395d93f7a80d8ff37f0d568c15fd467c4fbd341a181d066e33bcd0ee4facc56916acb7a6ec9c7b564eec6182cfcbf26f942bbfec185bb833a07bb1157c4b97d7fdcb9292043b8e2c61db83791b7b6eed59cb45b1c30b36d9415b04f129eae19033ead7e64f2ac40f21fab7db25aa7febe5da22682d79f5a76c79ef422c89cdf22829ace484b9a130aca959b50249532af4a8fca43388ef611028d9433d8
  | 6, 0 => 0x13810b82123931b211bacb9111a8411c11274d23108acbd81059603c0fbf249a0fabb5210f877a6a0efd143c0de1bbc50d9886b60d857c160d7bf7b10d719a460d5415650d3181ea0d19cac30d0cbbba0c78090f0bab6fc70ba2df290ba171a20b8389c90b7bf67c0aefd4120aa579860a3acbeb0a3aa7040a295acf09eb0fb8099110f00936ea7508d5d36f0867161e085db157081b3ca307e8fa6307a43f2c072df91f06f34a7b06e5e1ca06cf758c0696fdd2066d3f06061ec7a906071a81054fa6b3053bcdbb04b6f1df04ab5bb504a3163e04a06d3e044c50f703b34bc0033f839f02a1f4f20225d63b01fa43e6010382b3008b9c730081dde4003ec2fa
  | 6, 1 => 0x2bcc9c1a2b2b2b1b29d7a5d829968cba298bee03298154ce295ec900292d755f28b689b0287b697b27f5688926d2b8ef267ed98025f5b6ce259c0b72252fd65e2474326d241c727023d9ea2f2335d07722887f6e220c1d1321dc168d20e4314820b305612077c225206e35b72030adc8201dfd4320061bfa1ff2102c1fa04fcb1f61251f1ed12d901ecf345b1ea275ca1e7b54ec1e3308ee1db7f4151d44444a1d3085ee1cdbcbe31c749df01c08cbc21c07a01a1bb2c0b01b9a70681b74dbea1a9afe6a1a8b687719f5ce7a19504bf518af80cd17a2c2ba17998483177170ee1635aa3c1510404e14f36ae114a95a681481745013eb5b5213900b9513870e5d
  | 6, 2 => 0x4118c34a411327274107d88b40fa1b114070f15f3efccea83ead6bce3e83a7693e7d40b43e58abd83df09c783dd75b823dd719173d91aa253ce774a63ccc4f813cc700a13c8ebe7d3c0e76983be6efd13bd2c6a83bd1ad9f3ba4c3a53b7c0b563b3bdce83b154e283a30ea1139b487b6399231e4397740cb38fabd87386871c338128f1a379a7acf377c4b0136a7dcfd368022d53678e5a436782d93367178713655274436548c913628a5ab36214d0035a5ceb1356bb79a34c4a1d834702ab833a13f113338585432fc7e7c31e67857317bf99a2fdb59522fc4e7b92f93e9f02f41ef262f37218f2e0a474c2de9c1e72c8d664b2c89b8dd2c2e4ab62bedc5d1
  | 6, 3 => 0x53d84dea53b9ba09537879f752dc833052bf242451f84092512978205117af0651056b6550a3282a5049b71f4fc576124fc134884f5e957f4ef69f4d4ec0e3b74ea8cb5f4e84fbc74e151c2e4e0a0df84df8ac9f4debbefa4d71801b4c3e0f1d4bfc84614be63f9a4bc5479a4bbf790f4bab30e949f4bbfe49cb4c3a49b244c549ac6b2e49355c6f4930927b4916abbb48bd923e48abebed4802432547f5c41a47edf1f447c2009547c1f17e479a757c474e2a14467d00a84606896445c76e9b456dfb87456b3530456a220a44ca8535448e9c83441d10144411fb2c43cfd02243bbf47b4318d2bc430812c8428ac4014274edd6420bb5ee4205e9b541204cd8
  | 6, 4 => 0x6cda83706c93ea186be933226bd07f406b62b1816b44e4526b3c71466a0d4c9969f79ff269e0bca46894e25e6864e561683658a56831c8b467f2870367d0eb4d677ffdfb65f0242d65b68dbd659d86486543eb246541df2664fd10c264c2146d646880496409d91763d624c262eeea6962aa401161e2cd9c61da81d3607e2358602dec6e5f91f8575f493f855dec9f995d77f8b95d4066905af4b7775ad414f15ac2a8b85ab9dd095a85c6545a332ea45a04e52159fccb73595c3e6559356f4c591f80a6591f33c358a2d25557802a52574df47d57262f055665f95a56536a3355cf9c6255970e1f54fb8b7e54fa77a554a6dc71547cc16c5453b34653e4a4ec
  | 6, 5 => 0x80f4013080d3c62c80c4dd51806d92bf806cdaae805b5aca7fddb8997f74e7327f1c29d27e171a577dc0e8887d7a87857d6514a07d1e9e037cf9898b7ccf283a7c60ce3b7c1482d37bae8a877b9375787b8cafd87b7902c07b3832d67ae0a11d7aad26a67aa4bed67a819ad97a56c64c7a1102ba78e4d34078db0b1e78ceffee77d6571177c8fa8d7714195e7711543076e5387a76af90617576c4be752d407674cba3a674bc8bb8746125ee7421d1f9733ff5da7335d40d72e8791872afe01472ae08b571a25f3570b278a8706869f5706022ad70486e717039dd3970294bff6ff976476fbd13db6e9542aa6e7f1b1f6e05879b6daed7776d50b4c56d009556
  | 6, 6 => 0x94c75a87948420e2943f423793c6ec7c93963fee9329a46392a4c2c19255d721924822c491db2e5091aaa544910ff31c90a7cd3b8faa28298e8da95f8e8c97798e8935e98d7b2f838d60b39b8d58d5cf8d3ea8b88d26ad948d1fd5728d19fd948d0e12bb8cebb1a08c864e638c78e2518c57fe228c26b5b08be780e78ba946698b75c0ff8b396a198a95b1298a44b64989cfa1e889a720b08989ed4889260a3f8874d7d5885edf5e87d5446287d1b6a286ae77be868e6655861a9eeb85d1e72b85b632cc857f9743856a29a68523290083e49f9a83ac7e67838e15738373537b8359f320833bb76a82e425b18274c14a8272df2482404dee81cac5b1815738d8
  | 6, 7 => 0xad40f3b4ad3b22cfac2e15cfac004304abf8aaa8ab9ad4cfab7e0bbfab617f7fab605eefab583b78ab4572abab2870e2aaebf7c8aac73753aa1e81f6a9d3e3b6a9c359c0a98398f3a955eb3da784e10da65e8d11a6084a97a48b9cc4a397503ba173404aa08bf04ea07e6fc19f8e79029efabc8c9ef3bb919ea1adb49e4860619dfebe619dcfd3e29d13f6189ccb545c9c7227e79bb9506e9b99c4829b6f6d719b5bad729b1fa86a9ad6b7fd9a855bec9a64879f9a45627399f495169903ead498a241be98991c529897a3079801f1949801398397f2ed919785299697304a2c97301c4696e098e7967456b495cc4f4e959b50249511974f950d5b6094f4de52
  | 6, 8 => 0xc690f956c631e409c51fa9f3c3b60ae3c3404222c29fd9fbc2801008c10ee1edc085c045bfc07607bf4977a4bf27cfa1bf124768bed2c807be90b74ebd68f4d0bd2750a1bd1feb91bc4c1ab8bbc6b8debbc5fe62bb46d493bb390764bacc42f9ba346190ba3142cdba04a7adb9f4c667b9cb3a81b9b0e618b91e58dbb9181cffb8fd582ab8aa2dc9b8a03c6cb877bcf7b834fc82b6e03642b6b3a359b645b8beb63bd62eb61ca373b612a53db4c34ad7b3dac5eab3a8cc2ab398187db3979846b2dd7316b28ea75cb26f179ab233544cb219bac1b21336fab114986bb10a9eefb092519eb061798eb05fe547af7eed7faf3137e4aed0544caeb01ec5ae0f20a9
  | 6, 9 => 0xdcb2ffaedc836879dc208dbcdc02a0d6dbfa9133dafa1c1ddaec58beda17c0ebd9e0a6c1d9b8231fd94bf554d8752833d83c308dd7d799ded75cb28fd737e40fd71373f3d708d53cd696d06fd668ef51d6519e6dd5e455c8d5bf42e6d5a0b2d7d59e56b2d53f5651d4c88be7d467c4fbd4559a88d2ee56bad2dbcc45d237c3c6d1f6193ad1c5a1a2d15950bbd1159af4d114979bd0bc9dfad0a2e0aad0780121d070eebfd066e33bcfa1b6cacead6a36ce1921fdcdf34728cdd13985cc02db25cb41e915cb0f0c62caf4d69fcaeb9b70ca58b31cc992ed32c9694876c967551cc9213ca9c9111307c905bb4ec8bcd6f6c8b81a29c85246a6c7a0ca2fc6f476bc
  | 6, 10 => 0xf31a0380f30244c8f2d57ebff2beae2ff1750596f15cf9f4f1120c0af0ebb2a1f0e113eaf0aac9f2efb93415ef788fb2ef3f6504eeec3861eeae9954ee7edb5bee3f3b12edbea72bedbd1881ed7c939ced2150faec4904d6ec1bed4debc1c642eb76ffc3eb5f4fa5eb3a9d57eaf14d09ea925429e9ed97c2e9ae5719e928f3b2e8eaf6cde8cbb05ce7a30f45e74c990fe736159fe72d5d70e70eff48e6e6e5cae6b929bce59e7931e50099dce4f67d47e4d8efe8e497f464e3656ed7e34e74c9e2efdd52e263c512e22d262ae223f9dbe1d72a1de19789c2e134161fe11b0fc4e0b19fabe03fb521dff51ae1dedc68d7de12a9a4dd605718dcd7c593dccdfb91
  | 6, 11 => 0xff858147ff2a07e3fea53d3ffe93793efe46988cfdb4653bfd5d2c25fceeb9f1fcc012fafc56fc7dfbecacadfbe3fa4cfbcaf047fb05c95cfaaacbf4f994a3d3f93f023cf93e7204f908295ef8c50167f897ee73f82b2ae2f8093cbaf800463cf7cf2faaf7ab35bff79d8584f6efbcf5f6825feff5a0b63ef559a791f53e9f67f524d58ef48b4c47f458949af3b81648f3347d0c
  | 7, 0 => 0xae94c140ae4e73e0a9deb160a9cd3050a5c8d270a396b950a36433509ee5b9c092d9a5f09280bb20918ed4008e7c17a08c73dae089ef0bf088ec9d5086df8bb083f66fb0816162107fe25ca07cb813407650a630740f1640733969f0705884b06be7c2e06a471e5068d4b130672c3e8063c79fb061ec7a906094b0a05e596b505bbce9c05b329cf05b2eac505aa94bf05507aef0532d2370512b2b404fa6d9d044904a9043d33b903fd33a103b1e82a0371cc9a02c2c7cf02a36d9d028cb8b4025908930244bc38023034670229321f021dfac8020befd1020a34950207ae4701c0cf2f0188bf7201189fc60106332200fd20bf00af5a5c00a0b27c00053ce1
  | 7, 1 => 0x185e0ee1183ac68c181b6ec817e17fa417919cb6173ca74e1736d9ea16e3f63b1619d68b15f8679715e3d4b915c0800a158e7f8e15653d6815527e7c154ef3781530eee714d1b9a3148f3e3a1459d3131429475b138b29e313641c1c13602ce5133bd655132f6d1512c28da8128ede29128628ed1274662d11e476b41149d8ca10bc215b108dfb001082e40b10654a42105cb2960fcf05c80f549abe0f3c26be0f250b2c0f13c96a0e7fee610e5684bd0e2e43870e2423290de050250db684360d4b6ee40d2f75e70d0b29060cfdf2310cd48c5c0c49e55b0c3025590c1b94cd0c0be1630bdf37ef0b9db11b0b99db650b97e4e20b87a54f0b7770420b1c948a
  | 7, 2 => 0x21dc168d21da66e82176a616214525f52132c46a2118d8ca210a49bc20814bc42059c65c202b40b21ff7f4871fe54a321fc469311f14d9b71eda63d71ed9fed31e99e7201e93cd9d1e7778011e4df89f1e1b2e8b1e15d2121dfbcee61df5c4f81df400891df3a9141de93ccb1de5ae731de210981de04d2a1d9ebe2f1ce99b8f1cb356241ca711891c92c2ce1c6686f61bf4b44a1beeb5211bd24d9b1b67a0b01b13bb7c1af0de741abb734d1a916ccd1a5695661a2448241a0a201f19ed676819dd7b8f19bfab7f1989fff819729319196939d2192f3fd61923b1bc191c880719194c6218b26e221892709818917f9418889a7a1883ea011877b4071866712a
  | 7, 3 => 0x2d7c2ec62d4d54c12d1928f62d0b08af2cbfb75d2c6407552c12ac102c002f4b2bd49bf52b7e36a02b4b38f12b2189222af194632ae6ef722ad101ba2a81d2442a71ab6e2a4637d52a2da8412a20277c29bfe79b2996a85b292d555f290c466228e6e8b0287de6d128508030282ec36b27e89eff27ab9f4b273c4f3c2739c30527121d6526eb1c2526df5c3926541c3f26144d3626099ed525e91c8225a2fee725651281255cb14a249f87db248f9c02246a0b8a243c804623fa7d6423e1233a23b3984c23b0b50723a58060238ec6a0237396c423450ca4231e048e22f8f26722b12ef022b0f35f229a9049226fc5be22670883220099e721f0ebfc21e10023
  | 7, 4 => 0x381129013811164c3809d1e037fd769b37cf236537c82cde37c6110237c36f5d37c10e64374100aa36c90eb03622fc1e360fa01235db239335ccf2f835c6f3cf35afbee43583222d358231293574f688350e8d4334f4acae34824e4b34678be93403b3df3402387733e9102333bc2613338c9ad2338b1457333fecef333a7aef32d4864e32a1d489328aacd0327f1b883249bc693224325831c3c3e1319a2cef3122624030e462f9303adb3b303247ff2fa60ebd2f4888ea2f434f702f3d7c162f2f81752f15a1f92ed3da532ed106232ec65bc62e930c742e5afc922e5969022e57a0d32e396d7e2e1f778a2e160d0c2df9d4d02dca65fb2dbee73e2d7eac95
  | 7, 5 => 0x44637b7c442d00d14421a80f441ced8e440b9df843ff470e43f8662a43cfd02243c2fb0343a70ae54366279842f9159c42e4851042e11d4e4242dd0841eec1fc41592d8b40f0f54f40d524be40a1669c4093d2db408d440640791442400269673fe1dd833fd2a7f93fd23ec33faa646c3f85f35b3f29abe03f1cfa913ebf5c103e6edb873e3ebb453e209aba3dca78633db3cd263d71fd593d58c6c63d51cce33d10b9f73d051bed3c9b41913c7c441f3c7bdb083c10696e3bcc4b8e3bb9a0ba3b97b0ca3b9622c53ae45aa93add98ba3aa5591d3a99cd023a987e5d3a8e31643a5377493a1a85c339f7320a39efb40439bb472c38de45a83899aedb3820348c
  | 7, 6 => 0x4ffb3acc4f968dac4f5b60db4f5a6fd74f3f67de4f09552f4ed927454eb1e7524e7421054e68e09d4e5a8cf94e2e2ce84e089b954dbdc7b54da41fa04d96a5834d64dad34d5aaba94d19e5974d054ea84cacc4fc4c7de44c4bfbeabe4bf9df2a4b5cc0de4b59e9114b3060ba4afc9a304ae934054abb17904a9f577c4a51eb444a46619c4a07ce474a058ddf49ffafd249cba355494f19304910e1cf4906e25f48f220d548bad07348b2d4b048ae4b264897f058486b9cc54819470e47e1c9e347d9b37e478a6e5d478064a1473a6d92472aea9146b099304697f60b465ee988461fe4234600690545d63c9845bd00e645a23f7344c58ca5448e9c83447f5f9c
  | 7, 7 => 0x5a8e64465a79a54a5a757c235a75721d5a6bdfcf5a39c8685a2e99a55a2b544f59d8d2e559b750da59a93699595387ac58c7185158bd7e3858ab8d10589ceb6e58039e4a578e7901578a7e97574a3c0756f51c3656f3bf4256f2aec856df73bf56d3c25556cabf7a56abf8c156a696df565e118d55ddc9fa55cf56fe5522f61054dec25554a144df549473ae5478803b545cd2795431b23f53fd63be53f6003c53d8282e53b9ba09539bb88d5378f211533d603a5302965c52ef0eca5281bc6d527f44e152751fef5271f78f523ac82c520b52db52084b2c51d54e5151c24eaa51c02e4f51bb968e5134061f50fd86fd50da5c005051ca7b5047705c502cc6e8
  | 7, 8 => 0x655c4e5a652bc5bd650660486504981964ef0a7e64c0e55664b5915964a6cc166493563e6455f2216429262163c6203c62d8cb5d62d0549d62b0a60762adb27b629b960b626f64636262777d62626a1b62415fa36214293461c762736160a756615ea2ed60f8d64660f6988460b1b39260a9d91760a07002609ba3ab6088d7de60867eb160431aed6021fb86601407685ffed7895fae7b465f9ac98d5f90e2c85f4dc09b5ef7b5895e86d97f5e7bfcba5e4828855e053f7f5dfc82eb5dfc34645de14e8e5dd2db925da183575d98136b5d05c6aa5d0113855ce246e95cc01deb5c8704475c7c04cf5c6f0df45c64fbb55b6d297d5af14ec55aa18cce5a9e49cd
  | 7, 9 => 0x6fea62536f987e2f6f4576b16f36b6b86f309df76eec8df16e9f0d0f6e77cd116e550da16e4849ec6e27620a6e09f0ed6dcf6dbf6d043ea96cc649a76c873f416c6b07056c693c1d6c60c26e6c5e9d666c55ce416c3019736c11f35b6bf75fd76bcd14fa6b7aa4ea6b6f4ef26b5844706b3af8516b3017626b253aa76b031d5d6ac4e77d6ac103f16ab0f7fc6a69c1dd6a6356dd6a161b4269d2fab169cae70769bc6b2669548d24693e3acd6920e92d6903905d68fa1d1868f7254168b75ff2689eda7668832f4968631d326805512f67e8562f676ea3176742a7d36722c01366d5e2bb66ae5133667d23046620cb6065fe36fe65df9c0165b5e2c8658388bb
  | 7, 10 => 0x7aeaecf37a98c0657a8096417a5716df79e743ee79c81d307968422b796641d978e9f11878d0df7878b596cc788cb79c7860e63978204d0577e5c57477d2564377b45ddb7779a3c0773a3b4c77260b8876dd9dd8765f42f57655fd2f764ee39e75e68e4475acfccc75923e317563c628753745407519eab6751006ec74f972b174dc14e974a69c937480d247741e67b873e5a4f873b111937394462073921489737e297e7379ba847371dd967365dee3735d3d7c734c9f767333b5067306a1f1728a2c6b727e079d72285f1a71d3a02871c312f17164bd977162bd457114903f70d7310d70cd5ae47084376f70827fab70696ce17026e8ed7008d5c370065eca
  | 7, 11 => 0x86489b97864345b3860c2be68608582185dd836685b6fcdc85ae6d3f856958398534d0798502412484f31fa78444c72a84439cc9841371a88406f47e8394a9d48374dae98342e145831ec89d82be7ae082b2a860829f10148285a5d882771924825d3a7f81f9f34981e71ca881a390aa81a2966481957b35816d22cc812282b08119fa02811163688101041180fcaa6180f5fc9980df133980bb9d71803b48608015343d800315897f7cb5047f6227847f348d087e9acbe47e82a5507e81ed3f7e62c7897e5268327e1f7e6e7dfebfe97da35fb77d4a419d7d42df457cd892447c85f1297c810c2f7c4f3aef7c16de0a7bf44a8f7bd6da417b3657e27b04d49e
  | 7, 12 => 0x94872291948511e69400e2b093d933dd9350940a934ff48a9336a7449277c3599270e19092646ea39241c9b4923924e79238ce4391ea2446916040ff911fadd9908ca3269050defa9021167190115c5b8ff7c7b28ff516208fa6d0d78f9f0b0e8f6eb9328f1475508f0596a88ee001eb8ead3fb68e902fad8e6302838e5910f58e46ca478e42f68a8e29d7d78d7aed198d3e1d918ccda0508cc365cc8ca1dd548c839dfd8c3afb688c120b358bd60d088ba1dbf28b7e8f3a8b6866ad8b1cc7a28a7a9db889fb74e68998ffc988e7509e88d4431e888a4536888486d18856635b87e29fff8738119c87276c6e8709a3c9870567128701134586dc7d5786d960d4
  | 7, 13 => 0x9f219ef39f14d9419f0c24059f03282d9eb146729e99c5e79e7a94da9e5912e49e0214fd9df4f9a79debb0569d3e8f329cd8daec9cd8cde89cc727419cc2af719ca75a479c87a5cf9c73ed129c6d66999c6b6d939c5d72f29c14133a9c0945a09ba8ca2e9b6fbc599b6f9ad19b6f6d719b53791e9b1e61149ad44bbd9a67f3379a4cbdd79a4707359a399e5499f8de6899f4b2f699eeacab998e521e993a663299357d919933b1f79904fb0b98cfe07398b9ce0b98a20661989a6e7d9859555f97fd6b5a97f03e0497e9fd589752bd699728c2da96d01321965c95899652eef8965176999600d769959ee8589561d3b5955cb4e89541a22594d07ba6949a1183
  | 7, 14 => 0xaad1f4a3aa439ad8aa0d975eaa02edbea987160ea9744f92a946f7e0a931235fa929c3cca929b3f7a8d0e661a8a71a1aa8417749a82101fba7c8dcf2a78974f5a76b4f4da73ab329a73369e3a72b3a68a6d1c606a6b4cb06a6839a74a6768364a66962e6a5f87e3ba5ef34eaa5ae4bb6a5695ebba5607d3fa54714f0a543a8c3a54213c6a53f07c9a4fd14e2a4caabd5a4586718a4151595a4011212a3971464a37340eda3731f65a34a1e4ca33be304a317fe4ba2b12677a29fd1a3a2906beaa1e7ef97a1908e8da14856ffa13deac6a0c9df3ca0ba2447a0a58af5a093d74aa0855b69a028cb9ca0037b9c9fa66f5c9f7c5e859f67cab99f6457389f52f388
  | 7, 15 => 0xb5e1844eb5dc167cb5c7e6b8b5ac1927b596df42b591592ab57ac8adb5627960b556e661b53fc94db52bb7ccb501fe01b47971a3b46067c3b413d836b40181b5b3c5e788b3c24a54b3aebd22b34fb490b34d471eb33e346cb33c0441b333087eb30f35e5b2d6c33fb296ff79b28f99edb28b9fb9b2536222b1fdac51b18017d5b177d426b0c810ccb061798eafedb434afd5efccaf821051af7e5c2daf1ec88daea45c1eae7a07f8ae43e66cadf7ea0aad9210a8ad916a6aad7796d4ad5c62cbad4fc582ad400959ad09eef0acf145b3acb0fcbaac75ed0fac64da7bac5bebacac2a5629abbb8f22ab7e2dacab387fadab377bdcab2984efaafd309caade6832
  | 7, 16 => 0xc129af56c0922250c03c173ec0324461c00e3379bffceedebfc27170bf604482bf397df7bf1f539ebeee1fccbec4b84bbeab9042be4929dbbde508e2bd4e52ffbcf03cf9bcc92f26bcbad1d2bcaf6157bc90b0a3bc878051bc5ae0bebc45cd57bc3f83edbc323848bbecc5edbb887e76bb7b7f1abb49c479bb047345bae435a9baa42b16ba88103fba506113b98d4c4eb9839c69b97b98a3b95c1f28b94d0b18b927d0a7b9238bb6b89f0619b88ab25bb8750d6ab864fe22b85f3f6eb85e0dceb8448a1db8409481b80431b8b7da53abb7d97460b7adfb57b7a27342b7962072b78c0014b732b815b6be395cb6b0ba99b6a525bcb692d7a4b645a547b6231270
  | 7, 17 => 0xcc5e9a47cc1cd73dcc06253ecbc7409bcb8c3f13cb6cf6becb69ce5ecb5012d4cb349801cae3ff00caa8f2f0ca1d97a0c9fb379ac9e39e8ac9dffe42c9d81675c9d0be27c949a14ac85246a6c7cf9c77c76ab8eac72eeda1c722d832c71fc81ac7183362c6d9a3e1c6af14d6c6568818c62baf42c5e8f7aac5cd3b79c572457ac56d87d6c50fba8ac4fb3bfec4f3c18dc4cc83fec4aa3351c47ed87dc46caf09c45e3e13c45b15b3c423096bc3f04a81c3ebcccbc358794fc3404222c33f8a11c33f7afac3167bebc2e7ba3dc2e577f9c2a76d91c2a56e5cc23b429cc23ae89fc23643aac20f561cc1c7035ec1a1f633c1940aacc18412e0c17f1d37c1438dfb
  | 7, 18 => 0xd8f58235d8df48fdd8bdf00cd8835026d85a9eb2d8410c19d81b11ffd7f5b952d7e28531d7539f65d751d736d74112a8d72a81e3d6f40b33d6968a6fd6827ea1d668ef51d65e32c6d5d51448d55cd284d534da56d5220327d5207e7ed4f171c4d4cef92dd4604eedd45296d2d4138bfad3e6bbecd3d3e2c2d36d52f2d360703fd2d954e0d2c7c583d23889ebd2310868d21f9782d2098388d1efac84d1b1b30ed147e76fd130e37ad10ff778d0b2fbe9d09eaf9ccfe55288cf8adf10cf6baa89cf5c53c4cf4e52a2cf2707bcced1b316ce8368cace4e19d9ce48ed0cce3cada0ce027b8bcd3fd826cd3ae17acd2585cccd197cd1ccce8c07ccadb7e5cc67d89b
  | 7, 19 => 0xe56f5d9ae54da510e5465ba0e542f83be5419b8be50cd6afe4c791c3e3e359c6e34e74c9e3156161e30df211e2d452cfe2c0314fe299bff7e2785dd5e239ef13e1f1d1f9e1e47322e1d5d790e1476a84e11b0fc4e07a9a3edffb111edfd37b9ddfa88eb9df99d6a4df96d62fdf4a8428def54073dec9210cdebc3eecde91cd35de8ede08de85660ede6c73e5de5925cfde3eec65de2e2f83de21acd5dd838215dd7d82ecdd7d567fdd71a4dadd580b4fdd2587bbdc9485bfdc56894adc2af9bedc080ac1dc03037edbff3966dbd7e2b5dba90328db5f4acddb3dab48db37e26adaaaa38eda413bedda0681d2d9e0ee8ed9aa3c93d98f9349d95b6233d9137c0c
  | 7, 20 => 0xf100029ef0faafcef0ec13fff0d999e6f0c49457f0b9eb6ff07522b8f0492d22f019cc81efae4555ef901e62ef8b2bfcef335fc1ef1a9296ef0d7a60eee27d5cee74cc72ee6efb64ee4e8528ee2d6990ee2ae944ee062d9aedf34286ede6a26eed105b43ed06a106ece046c1ecdc901dec5fcf85ec55144bec1a7a9bebaef547eb9fe688eb9e1840eb413746eb222eefea9b142dea94d34aea8b3a97ea762c75ea580527ea18a4d3e9fca49be9f4609de99d5fc0e99966ece9877a69e9840b59e967877be9435bdae8a7455ee8538ae5e7e58adae79d5b38e7986ca0e75621b1e74e08bce6e4ee01e6d3c175e6b9fac2e669c3c7e6341ff9e61c5f1fe59a9d45
  | 7, 21 => 0xfb6c0be2fb6b568bfb2abd33fab6ff8cfa99b34efa6c0f0efa5d4e62fa287ca6fa11d0d1fa086b3df994a3d3f98630cef964d1c6f956e2e6f9008fb6f8f99c2bf8dbc959f8bd7003f896582af7f54a0af7de38b0f7b1c9e9f7a500cdf7153a95f711eff8f710fef4f6da13f8f6b5bc52f6a9e624f68f2ba7f64a1ac2f642186cf62f3c0af61f6178f61649e1f6111c16f5ff2455f5ed84a4f5e7bc4bf5b7100ff59b1712f545a6acf4d13dc0f488d54ef467878cf4635419f42bd9dcf40a6ed4f4081177f3f65f4df3dbc5eff38d6f6cf37d4792f3733036f367d1f7f3087430f3031826f2f55546f2962ebaf21c2967f1de31ecf1bbfcddf1af66a1f1195156
  | 7, 22 => 0xff874267ff640b3dff123350ff0402b5ff00cb24fefe038cfea6267efe270f63fe24198cfdf307a1fdc30601fdba94a3fd484f2dfd1ef78bfd0404b6fd03f230fcef67f9fcd7b509fccb74fdfcb40c74fc732874fc3926edfc170a47fbfba3a5fbfa800afbd8e446fbc1bc8dfbbcb1d0fba57992fba0aebcfb98a968fb8746a9fb870272fb7bd62efb77b89b
  | 8, 0 => 0x26c74c0626b60929268e2ccc2547379b24f1d90e24c4815c248349f2241a19e722b3913a224f4f8221f40ce0212bd5322085ba6f1fd5f0941eb180c41d3ebfa81c3bd1d81c1a73291c1160c61c02e4e51b9b06e31ae554351a4bcaee1a2ecfee196939d218ed5c081844b0bd180f157b17c0281516ed45d516ed244d14c25be714b7efae141f8fdd140ddc3212ccf87010af5719108a262d0ecd7e060e9187990de1f81f0db6ae630db3a33c0b203b970a9f6c030a4a180909d69a7108bba70d0801277907f0d02406940e5504be9b5d0499b2c10451cc9a0406a80e0402104d03e572760320d5bf025a06d3020fff7e01dd076b01c0cf2f019bcd0d0185e19d
  | 8, 1 => 0x482cc71147e562174716cec646e757da46cd9c50452bb7f644aae862449d41de43cfd02243cb072843a4cbbe414c634940f62fdf409f8ab4408d44064027bccd3ff1a89f3fd89f2f3eca17bc3d41059b3d0bb5b13cc117773bcc4b8e3b6b92a33a9cdd1a3a2919be3889bf72386dc675382614fb376a4f6936aa157735db239335895b04352b3a5934f9221f34bd92e334bca48e34a3b43e33c0c90033ac49493357dd27327c9e7a31c32ec3315f0dca30a9414830452eee2f1583e82ea7d59d2dbb214e2d7c3bfb2d6782ad2d2b64b72cfda1512cc710002c9d909e2c8995d12bdf030a2b53794829ac83962900b4f728a5bcb427f3768b273fec7026dddbc7
  | 8, 2 => 0x7d57e2b57a98c0657a51c3047a076bf2773a3b4c75a337077585f4b9752fd481747725a773e927a172f58c2c7278be207134998b70e422b06f36b6b86f014b916ee55b736e85fdac6e13b8366e04382c6d6ed5cb6c96dad26c3774eb6b3d020a6b2bced16a8b03dc6952e2d9684ad96a67dd59016716b4736608c41365962e4f63e033f761c88a1060c081b7608a602b5f938c875e0ed8325d017f515b1760205ac80da45a9a33625a0f56b158bcfd23555e780a53fb90b353ebb6ee538ed0be51e678cd51529dc4509f8ca34fddd8694f2308104eb1e7524def43ed4d2f3c8a4d2e4be94cae6cf64c8d80f44bba97004acbdc1e49dfd61949d837ae48a30f48
  | 8, 3 => 0xa51431d7a4c9dd97a45e67e1a3ac4ce7a38fee89a32013a5a28fa6e1a1d1a5bba156df12a039bc459f2309dc9e9b8e0a9e60f45a9df24a1a9de491ff9c6b500d9bca8518991cda3d97e41072979476b89790a9e0966e67f096608734956af0e4955b050b95546bd094acc9529492ddb292bd460990c13cd390761323902d5b0c900cc7b68ee1a5988ea1b5b78d8425078d29a2818ca877188c0b847c8969c355895dd9a1893a84f288c8f8608899f1fd87a34c4387052ecb86bb2776861b4d85861a5c8185b3ccb18513d73f84362643836cb1a683490ab082fc9636816c4ed8811277058077f719801c3ae380067e947e6350fc7dd6920f7db3707d7db0481d
  | 8, 4 => 0xc638f60bc634e73dc58557c3c5825014c52d073fc4cca2acc3753fb4c2d474bfc242cba7c2157f87c182a07dc026c9e4c02126d4bf942fc8bf75efa6be769f18be620e8cbdc06684bd4946fdbcc844cbbc34d55bbb5f66ffbb553d6fbab4727aba11faf3b8b93da7b806c79fb800f691b7f96484b7794bf6b749d50ab6c414e4b6b375dab65b2236b4d33273b40748eeb399a266b34cace1b3439a7eb25ec8e9b158ad0fb14a7c74b1447d4bb141b29aaf8e44b8af0a244eae1f5e05ae08364cadcd7c31adb8d1c0ad7136f2ad1f9a1cab4015eaaaea7c7eaabb0592aa70fe3da99d0106a8fc3611a888922ba7e190d1a77db8c7a7787976a64e8b36a5c3c151
  | 8, 5 => 0xea57a2c0e9877a69e8a9e5dbe85619d1e72b167be6f82e66e680a6d9e3e0a6aee382daabe183f5d5e0404e8fe010dfbadfcb65f5df5c7d15df0b1436de2570bcdd91b2b0dd44ebefdc742200dc06615adbdd221adb7c6105db2c04c2dabcacbbda025fd3d982c8fbd87e9d01d82f9641d7a32b09d753c3f4d6494dafd5f72ec6d5e9694bd41a74ead3bd1fd5d35f5289d304bc80d2c7c583d271ba71d1c37e0ed15b5376d14ce07ad05c4bd1d03a22d3cff609b7cf7791e2cee4c42bcdef810bcdef7705cddc3d11cd52d7cdcb78c448cb41d630cad8ea57cad7f953ca5896e9c9d81675c9123a57c8f91191c88323f1c82a4e78c7fd48dcc7abb727c77768a6
  | 8, 6 => 0xfffdfc59ff123350fdf4a2a0fd76da79fc4e4806fbcfa734fab21684f8efc2edf87f3071f8037aa5f61649e1f28c5bebf1dccc71f1cc6d1af0715766ef2e9b0feeca28f2ee9a4055ee12c54dece24713ece046c1ec9f0221ec4ae460ec01c0ebebeba476eb8687baeab44034
  | 9, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e1879595c9546a8f8b65ae77cbd18269904ec962a89ff75d017f51575aab9646d957713ef2c9303e51fe3b3ba45360358f846f26bd9f66
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff8cff8cff88ff88efefefefeeeeeeeeffccffccffccffccefafefafeeaaeeaaffffffff00000000ffff0000ffff0000ffafffafffaaffaaefccefcceecceecc
  | 0, 1 => 0xcc8ccc8ccc88cc88cc88cc88cc88cc88cccccc00cccccc00afafafafaaaaaaaacf8fcf8fcc88cc88aaaaaaaaaaaaaaaaffffffffff00ff00cccccccccccccccc
  | 0, 2 => 0xffffffff3333333333333333f0f0f0f0ffffffffeeaaeeaaeeaaeeaaff00ff0000ff00fff0f0f0f0f0f0f0f00000ffff0000ffffcfcfcf0fcccccc00
  | 0, 3 => 0xf0f0f0f00000000ffffffffcc88cc88ffffffffffccffccfafafafafafafafacc33cc33cc33cc335555555555555555505050505555555500ff00ff00ff00ff
  | 0, 4 => 0xf0f0f0f0f000f000f0f0f0f000000000ff00f000ff00f000aaaaaaafaaaaaaafeeaaeeaaee88ee88ffaf0000ffaa0000ff00ff00ff00ff001155115511551155
  | 0, 5 => 0xf0f0f0f0f0f0f0ffa05fa05fa05fa050000000000ff00ffffffffffccccccccfefafefafefafefa0033003300330033ffffffffaa00aa00afafafafaeaaaeaa
  | 0, 6 => 0xcf0fcf0fcc00cc00ffffffff00330033ffaaffaaffaaffaaefef0000eeee00008c8c8c8c8888888800ff0ff000ff0ff0ffccffcc000000000000000033333333
  | 0, 7 => 0xffffffffeeaaeeaaffffffffcc00cc0000000000ffccffccfffff0f000000f0fcccccccc33333333cc00cc00cc33cc33ccccccccffccffccf0f0f0f0c0c0c0c0
  | 0, 8 => 0xfafafafa05050505aaaaafafaaaaaeaefffff0f0fffff0f0ffffffff00000f0faaaaafafaaaaaaaaf0f0f0f0f0fff0ffffaaffaacc88cc88eeeeeeeeeeeeeeee
  | 0, 9 => 0xffffffff888888880000000000330033f0f0f0f0f3f3f3f3ffffffffaaaaaaaaff00f00fff00f00fcc00cc00cc00cc00ffffff00ffffff00af00af00aa00aa00
  | 0, 10 => 0xfafafafac8c8c8c8ff00ff0000000000fffafffafffafffafa00fa00fa00fa00ff00ff00ff000000cc00cc00ffffffffff00ff00cc00cc00f0f0f0f0f0c0f0c0
  | 0, 11 => 0xccccccccccccccffffffffffff00f00000000000fffffff0fffffffff0f0f0f0ccffccffccffccff3333333333223322f0f0f0f0e0e0e0e00005000500050005
  | 0, 12 => 0xffffccffccccccccfafafafa00fa00faffff0f0fffff000000000f0f00000f0ff0f0f0f0fffffff0f0f0f0f000f000f00f0f0f0f000f000ff0f0f0f0f0f0ffff
  | 0, 13 => 0xafaaafaaafaaafaa0505050505050505fffffff0fffffff0fffffff000000000fffff0f000000000ccffccffccccccccffffafafffffaaaa00000000ff00ff00
  | 0, 14 => 0x33323332333233320f0f0f0f0f0a0f0a00000f0f00000000fffffffffffff0f03322332233223322fffffffffc00fc000000000003ff03ff0000000033ff33ff
  | 0, 15 => 0xff00ff00000000ffff0000ffff00550f0f0f0f0a0a0a0a05050505000000000f0f0f0f0f0f0c0cff33ff33ff00ff0000000f0f00ff0fffccddccddccddccdd
  | 1, 0 => 0xf0f0f0f0c0c0c0cf0f0f0f0f3fff3ffffff0000ffcc0000fcfcfcfcfcfcfcfcc8c8c8c8c8c8c8c8fafafafafffafffaccccccc0ccccccc0ffffffff00ff00ff
  | 1, 1 => 0xfafafafafaaafaaafc00fc00fc00fc00aaaaaaaaaa88aa880f0f0f0f0f0f0f00fff0fff0fff0fff0ffffccccffffccccfffff0f0ff00f0000f0f0f0f0c000c00
  | 1, 2 => 0xfafffafffafffaff00fa00fa00fa00fa0f0f0f0f0f000f00fffff0f000ff00f0ffffff00ffff0000ccccccffccccccffffffff0000000000ccffccff00000000
  | 1, 3 => 0xfefefefefefefefefffff0f0fffff000cccdcccdcccdcccdffff0f0fffff0f00ffffff00cccccc00333333003333330000cc00cc00cc00ccf0f0f0f0f5f5f5f5
  | 1, 4 => 0xf0f0f0f0f0f5f0f5ffff0f00ffff0f00030f030f030f030fccc0ccc0ccc0ccc0fafafafafafffafffffffff0ff00ff000f0f0f0f0f0c0f0ceeeeeeeeaaaaaaaa
  | 1, 5 => 0xfafafafaaafaaafaffffffffff00fc00fffff0f0fffff0ffff00ff00ff00f000fcf0fcf0fcf0fcf0fffff0f0ffff0000ccccccc0cccccc00fffff0f0ccccc0c0
  | 1, 6 => 0xfcf0fcf000000000f0f0f0f0f0f00000aaabaaabaaabaaabaaafaaafaaafaaafcccccccccc00cc000505050555555555fffffcfcfffffcfcffaaffaaeeaaeeaa
  | 1, 7 => 0xfafafafa0000000000000f0f00000f000f0f0f0f0f0f0000000000ff0000ffffff00ff00aa00aa000055005500550055f0f0f0f0fff0fff0ff00ff00fa00fa00
  | 1, 8 => 0x3333333333333300fffff0f0ffff00f0ee00ee00ee00ee00cccccccc8888888800cc00cc00ff00ff0505050504040404ffeeffeeffeeffeefffffffffafafafa
  | 1, 9 => 0x505050505000500fffff0fffffff0ff00ff00f000ff00f0fafafafafa00fa00f0f0f0f0c000c000f0f0f0f0fefefefecccccccccc88cc880000000011ff11ff
  | 1, 10 => 0xfffff0f0ffccf0c0cc88cc88fffffffffffff0f0fffffff0ffff0000ffff0033f0f0f0f0fffcfffcffff0000ffff11110000000000ff0fffccc8ccc8ccc8ccc8
  | 1, 11 => 0xf0f0f0f0ff00ff00000f000f000f000fcccccccccccccc00cccccccc00000000eeffeeffccccccccff00ff0fff00ff00f0f0f0f0fcfcfcfcfafafafaaaaaaaaa
  | 1, 12 => 0xf0f0f0f0f0f0f0ff00ff00ff00cc00cc0000f0f00000fffff0f0f0f0fffafffaf0f0f0f0f0f0c0c000000f0f00000c0cffffff00ffffcc00fafafafaeaeaeaea
  | 1, 13 => 0x550055555555550f0f0f0f0e0e0e0ef0fff0fff0fff0ffffaaffaa00000000555455545554555433ff33ff00ff00ffaaa8aaa8aaa8aaa8cccccccfcccccccf
  | 1, 14 => 0x5ff05ffaaaaaaaaaabbaabbf0f0f0f00000ffff0000000000000f0fffffffff000000ffff00fc00ff00fc0000ff0fff00ff0ffffafafafafefefefe
  | 1, 15 => 0xffaaffaaaaaaaaaa1111111111111111f0f0f0f0f0a0f0a0cdcdcdcdccccccccf0f0f0f0f0f0f0003377337733773377fffcfffcfffcfffcf0f0f0f055555555
  | 2, 0 => 0xffffff00fffff0f0ffffc0c055555555554455440000ffff0000ffcc33ff33ff3333333300000f0f0000ffffccccccccccddccddff05ff05ff00ff00
  | 2, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0f1f1f1f1cccccfcfccccccccffff0f0fffff0c0cf0f0f0f000c000c0eeeeeeee000000000f0f0f0f03030303f0f0f0f000ff00ff
  | 2, 2 => 0xfef0fef0fef0fef0fffffffffffffcfc3333333033333330ff00ff0fff00ff0f00000f0000000f00fffff0f0fffff3f3fffffff0ffffff00ff00f000ff000000
  | 2, 3 => 0xafafafafaeaeaeaefafafafafbfbfbfbf0f0f0f0f0f3f0f3ffffffff0000000f00000f0f33333f3faaaaaaaaaaaaaaff3300330033333333f0f0f0f033333333
  | 2, 4 => 0xafafafafafaaafaa0000000f0000000fffff000fffff000ffffffffffa00fa00f0f0f0f0f0f0f3f30000000005050505fcf0fcf0cc00cc00fcf8fcf8fcf8fcf8
  | 2, 5 => 0xfffffffffcfcfcfcffffffffffffccccffffffffffffff00c0ccc0ccc0ccc0cc000000ff000000fffffffffffcf0fcf0ffccffccccccccccf3f0f3f0f3f0f3f0
  | 2, 6 => 0x88cc88cc88cc88ccfff0fff0fff0f0f0ffccffccff00ff00ccccccccccffccff3300330000000000ffffffff33003300aaffaaffaaffaaffffeeffeeeeeeeeee
  | 2, 7 => 0xffffffffffffffeeffeeffffffffeeeeeeee3330333033303330ffffffffffff0000ffff00ffffff00fffffffc00fffffc00ffff0000ffff3333
  | 2, 8 => 0xfffffffffffcfffc00000000000000ff3333333322222222ffffffffee00ee0003030303030303033333333333003300ffffffffffaaffaaffffffccffffffcc
  | 2, 9 => 0xff00ff00ff0000aabbaabbaabbaabbfff0fff0aaa0aaa000fc00fc00fc00fcfffffffffff0fff0ffff0000ffffff00fffffffffffffff0cccccccc00cc00cc
  | 2, 10 => 0xff00ff00aa00aafffafffaff00ff003333333300000000fffffffffffafffafff0fff0ccc0ccc0fffffcfccccccccc00000000555555553300330033003300
  | 2, 11 => 0xffaaffaaffccffccffcc0000ccccccccddddddddccccccccccccffff00000000000f000f0003000300030003bbaabbaabbaabbaa0000000000003333
  | 2, 12 => 0xcccccfcfcccccfcff0f0f0fff0f0f0ffffff00ff00000000f0fcf0fcf0fcf0fc0000003300000033ffccffccaa88aa88f0f3f0f3f0f3f0f30500050005000500
  | 2, 13 => 0xff00ff00ffccffcc0000000003030303fffffcfcffffccccff00ff00ff33ff3300000000cccccccc00000000fffff0f0aaaaaaaaffaaffaabbbbbbbbaaaaaaaa
  | 2, 14 => 0xffc8ffc8ffc8ffc8aaaaaaaaaaffaaffaaeeaaeeaaeeaaeeffff00ffffff0000ffffffffc8c8c8c8ffff0033ffff00330000000011111111ffffffccffffcccc
  | 2, 15 => 0xffffffffffffffccfffffffcfffffffcffffffff00550055ffffffff00cc00ccaaaaaaaabbbbbbbbaaffaaff00000000fff0fff0faf0faf0fffefffefffefffe
  | 3, 0 => 0x550055fff0fff0fcf0fcf000000000fafafafaf0f5f0f5f0f5f0f5aaffaaffaaaaaaaa0033003300ff00ffffccf0c0ffccf0c0fffffffffefefefe
  | 3, 1 => 0xffeeffeeffaaffaaffffffff000f000f00000000eeeeeeeefffffff0fffff0f0ff00ff00ff00ffff0000030300000303ffccffccffccccccfffafffaffaaffaa
  | 3, 2 => 0xee00ee00ee00eefff0fff0fff00000cccfcccfcccfcccfff00ff00ff55ff550033003333333333fffafffafafafafaaaaaaaaaeeeeeeeeffccfcccffccfccc
  | 3, 3 => 0xffccffcceecceeccffff0000ffff00ff0011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4808200a4048081e0c4048081c0c4048081a0c404808160a40480808084018080e064018080a0440180802004
  | 5, 0, 0 => 0xe80c04270a28080a260a05d406080606022a0301094102450e80c041211a8243c0209051406221082018a1d0180824205048081c0a0fa87804120a06143a030107028a0301048361a50102032180ba808261205059406020285428a130902014115
  | 5, 0, 1 => 0xe80862120a2824041507029412020905060a0916008282f501808420d06280c042e04029406021082c14a2c01048282d5048b0042b0a280c0412100a9406020e05054a09010541a0a514808420806280c040c0b061412020a85010a030108410285
  | 5, 0, 2 => 0x104828390ba87406021c051406021306c14a03010146e0a501014282f0ba80c04210783140405158502ea1d01808241451b00c04120a2824043504031406211a02018a03010840c33501808420e06280c04210c859406020402864a031082032115
  | 5, 0, 3 => 0x480882122028080a150a05d43a3f0104828a0901084181650180810190c28f80421040a143a030109828a091082018115018084200062824043704029404130e02014a02090502e3d51e0084208052808243b05061406020905054a0301048740a5
  | 5, 0, 4 => 0x101438140ba80842470402947c021082018a03010841046522808260805280c041b050bd404210e0ec14a0210820182d522008420821a80c04260a0a94122c0109c28a0301084181650104c8408052824580209081404130902034a091600838145
  | 5, 0, 5 => 0x10849a3b05280842190b05d43a4c0104828a0901020181850e80c041417a808241b0505d406022582014a030108486165018080a4a062874060215851412490102018a030101c100c501084243b0d280c042108029406020082090a020284840175
  | 5, 0, 6 => 0x1048282a0ba80c04120a0f540405090502ea0901004100c50480842080ca93c0421040314122c010e028a03108302c115018080a140fa80c0414178a943a02090502ea0901020940c501808100c0c280c042b0a0a94122c0104828a0301048284e5
  | 5, 0, 7 => 0x48081a0a0fa824580213051406020410c30a0301084080850480c041211a82404140407d43a030114028a0301070360a5
  | 6, 0, 0 => 0x2f00842120505988a0210820145d60497004120a0218120209848100a61600c04210a0bd806020916c1c0a601808421205169806022c8201418601808a8080516180421130501017601084ae080505d812022b0481c0a601154a8080505d8120229898100a6010481052050618124501144100a6
  | 6, 0, 1 => 0x18084c4a050a98066901084100c6048b004272502980412068282e68604808ac1c0505980667010481418601808cc080506180602108541c0a601994420805191806021098c100a601808c4080d06180602108482830601808100a30861806270402830116018084260040298060210848be0a6
  | 6, 0, 2 => 0x480c04260a0218584c01084241463a1ac0421050598042109028e617639084240805045804210902014716048086a1504029804210e02014706010844c0d0505d8060210848d41a6018084208379b9806021305010186369b00425040298bc6b01084100a601808ae0805061806123502830116
  | 6, 0, 3 => 0x4000824080d1fd8067e10848100a601808100a3e8618060204028f8186018084208051ed81221040283e11601808f4120d05983a030108424146018084208051e58060210898f00a6090282c180885d80602108481477604970041206829806021082014766018084e0a0b06180602108282c756
  | 6, 0, 4 => 0x1f00842860402980685108e0100a6018086a21040318060210908101a60108508830505d87c020e0201418604808420a0b07d8042109020145d60480c0426068298060209028e6186048fc04120a0218120210820180a6018084282040298122c01048941a6019ac042140829806021303414186
  | 6, 0, 5 => 0x2f0084208051918120301048948d6010844c0e0505d9006b01084100a61600842120a05d8060210820148c60122ca8080505d8068a01084100c62e224042104029804050e128141760180842080522183a03010481c0a61085414160885d80412070282e68601808100a43861806021082018196
  | 6, 0, 6 => 0x4808a2380402980621040292a11601a5004210402980421090203470604a4c041205059812022984814166018084212490298125c010481c0a60180908830506192202108981a0a61600824900506180602478201418601808420806121804560e020142d604808ac120d0598068b4702014116
  | 6, 0, 7 => 0xc04050908140602108282c9560180842120a0a980003010143814501808385b0526581203010981c0a6019940408050618122c0180824146018084281051918060210934101a6018093008050618060213038141861600c04120a06180421268282c1760180842150d059806024b82014966
  | 6, 0, 8 => 0x10853e830505d88a0210a0414176010282c2f0c05d8bc45010201418601a7804210505980602108713a0a6048b004350910183a0301048280a601084100a0f8b587c02090203418601a7004210402983a0301128142f604a6c0412040299004501020147f601808420a4d0bd8100a1786022176
  | 6, 0, 9 => 0x19154c21040298045609020342d60000c04120d8294d802108481a0a601084100a5285d89802091a8141860e93004122502980602028d4802f60108508a40505d8060210a8c100a601a880425040298060209038142a601808420805285858021a88424a0601a14422604029804050912834176
  | 6, 0, 10 => 0x10844c1a0b05d87c0210820141f65400842080505d8060245894141660180842a7040298060209128144e6018093e8305061812210a8201411601914048105061804211585010176498082408050b58045309020142d60002404210403140602040683e18604914045605059898030101424146
  | 6, 0, 11 => 0x18095e0805061804210a0205e1765711404210402980602108201816601ab40421040298120229820142f604808a2260402980602040294a186018080a3509051806024229014186018084208219918d60210ab0100a6011588408050b583a0301048948d6012ac100a0c05d806aa01085520a6
  | 6, 0, 12 => 0x108424810505d83a022b049660a604808424d0402980602130682c1860180842420402980602108dc100a601aa004080506180602090282c18601084100a5905d806021585010186362c404210402981202108541416601084243b050c18120258048100a604808ac08051b9806020916c34996
  | 6, 0, 13 => 0x18082414050a9806025b0282c1860492404080507d806020a0205e18601084240829069806021084810b5601808940a178a9806021087010b460e8b006020905183a02091281417655008420a0b05d8bc8901084100a601a240421050598060209050102d601084240a4d05d81203010ac28086
  | 6, 0, 14 => 0x4809762604029806020284880ba601808422649029806020902934186018084278050bd842b904028221760180824810506180602040283075604809701c040298e86b01020141860480c0414040bd806020402964186018096e080506180421068285e176018080a4a0507d806020284828176
  | 6, 0, 15 => 0x18084260050598060210934100a601809820509051980025f820141860108456080505d80602068285e186048b0043825029806021082014be601884a0080504588a022b020142d6010146a122005d806aa010282c18601808420a0b2f58060209034142d6048082408052f1806380402830116
  | 6, 1, 0 => 0x1808240a0b30d812510902014116018097e0a0b0618060210ae4101a60f0086a210905185803010843814604808100a0f86180602208842440601808700a0b06180442040283017601808420805309804215c8282c1760480c040d050bd8001d01808241450493004120a02180602028844c146
  | 6, 1, 1 => 0x4808a212050598042165020141761600c0435093158042109324141760122d1c080505d80421070285e1760108424080532182a0805060221760180856080506190003010481a0a60180842120531d804210a820142d601b180408050618122c010498a0a61600c042109081804210931014306
  | 6, 1, 2 => 0x1f00842150402980602093241418604808104a0507d812020905010176018081c0a17861812022b020146460108598080505d806026582014186018082a080d06183a0301140940a60180842080d21d804120a0203017601808240e050b580415050583017601048940a1505d8060209128143d6
  | 6, 1, 3 => 0x180842d30402980621050583e11601b48421204029804120682830176048b004262502988a021082014d160108438d00505d8041309020142d601808100a4a861806021082014cf601b3804080533580421090211a1760108424400705d81245012b0100a60480c040e050bd80421091e014176
  | 6, 1, 4 => 0x180842124e829806d701084100a601808420c0505980602090211a1860108424d6070298069e010201418601808244007061812025d84814166010842a140405d9aa0210820141760000c04120a0a94120209034141764000c041207029806d410848100a604808ac1264829806026602014186
  | 6, 1, 5 => 0x11442408050b5812022b048108d636008422504029806020936c14186048084208051f5806026d0201464601084261204029804d9040283017601085b00a0b05d8060202854940a604808accc040298124901054100a60180838d0050618068510820142f60480c0412200398048b1282014176
  | 6, 1, 6 => 0x2f1b40425040298066d010941416601809c008050618042604068301760480842df04029806022a02014de60108434161785d804210937414176010844c08051c18060245814241460101424c50505d8580210935b80a601808420805185858020931014186010842a0d0505d806620402830116
  | 6, 1, 7 => 0x3611404210505987c0210820148860480842080521d806020e1a8141860e80c041c250298042105058dc17601808c40a0b061812e101048100a6010481c0a0c05d9120210820141760000842080c85d404210902014d1601884246a050458120228820142f648808422605059806026c0282c186
  | 6, 1, 8 => 0x19b40425408298041c050583017640048100a3f84580421558203417601808240d051a180421720201417601808421c041bd81291010481a0a601808420604031806020d0585e1860180824dd050618064901084100c601809c60805061806021082014e2604808240e0505d812020a82014186
  | 6, 1, 9 => 0x1084c6080505d80621210201411636114042140829812022b049ba0a601808240a750598042109021d217601049b80a0c0c18064501085d00a60180842e7040298060205058dc18601808245b05399804bb09020142d61f0084c080506195402040283017601a24040805061806021082014e56
  | 6, 1, 10 => 0x49940421040298128901158100a604809d81207029806450108410246018084212043ad80602558203418604808429804029812025d820142f64288424080505d83a030109c940a6018084292050bd90002090282c7f6018080a2115851804210a83814176010144c4a0505d8122c0108424146
  | 6, 1, 11 => 0x18084208053b980602138203418616224042104029804b904028301760108438140405d8d802108481416601808c008050618060202884282f60180842420505981256090282c11601808240874861806027682014966048082a082502980602108201818601808100a5e861800031082018115
  | 6, 1, 12 => 0xc0405130514060210900100c6018084c5b0526580602091a8341860e80c0412250698122c010481c0a6018842a0a0b045806020903814686019b40408053c5806022802014186019ac040a0b0618042109020401760000c04210605940685090201418601085e0080505d812020902014ef6
  | 6, 1, 13 => 0x4808a627040298060209020401860104834160c05d8d80210849020a604a14ac1204029804350931410176018083814040618060210a60100a601808421274029804214302014706019b404f204029806020e128142a6018849a080504580421092cc143060180824c5042e9804214102014176
  | 6, 1, 14 => 0x18084212043d98ac1204028222d601a144250040298060210bd4100a60108424920505d8d6021082014f4616008244a050b58042105058c817601808424d050599e60210898100a60480c0412040818060210848102460180842082503183a0901808241460480842080d07d812030107028086
  | 6, 1, 15 => 0xe8086212250298d80210820146460101442120a05d8120209128143061600c04211c051806020505830646048b004120a029806027c8142414601820141f0c0458060210be0100a60108424a0050c19006b0102014186010843808053dd812030109c28086010842a1a0b05d8122c01128142f6
  | 6, 2, 0 => 0x368084a080505d806027d820141860180814160f86180602108203495601808244a0d0a9806a6108201464601084240a7d05d80645011a81418601158240a0b0b580421558201417601a50040805061806020403014186018080a3109051898023d048141661089814160885d804210934014176
  | 6, 2, 1 => 0x18080a35093f98060200884100c6018080a120d82980405090381417601809fa08050618120301014241460189814160c0458060210bf0146e60180842860402988a0205058301760180824d0050618060210898147360e80c043509101812030109c1a0a601360100a0c05d8e44501084100a6
  | 6, 2, 2 => 0xe808a2126e02980421658201470601808421280829812030104814fa6488084c08050618060280020146e6018091c0805379806020906c142a600008261204029404210e3701430601020342f0c05d85802092cc1418601809da0805335812027f8481416601084100a179c18060209029f4186
  | 6, 2, 3 => 0x1c1804080506185803010844c1461f008100a178618d602108201430601808246a05061806023d048101a6048088212040298060210848110560180842140407d8d84501020141861b00c04122502980408051b83017601884240805411806020902a0618601808420a0b409804216c82034176
  | 6, 2, 4 => 0x1084250a050c18060210870147761600824a005061804210402a1217601014940a1785d8120210854101a6018857208050458060210834141f61f009960805061804212102014176018080a21040318060210c20100a6010844c080541d804120505830176018844e0a0b045812030109c1c0a6
  | 6, 2, 5 => 0x36008240805061804210937034306013fc2408050b5800030101456145018088408050618060210c38100a601808430d051918060210ae414166018084a080537980009160082414504808a21c040298070c01084100a60180a160805061806021a848802a61f8b0042109051804050905014176
  | 6, 2, 6 => 0xc04050a0bd406022d8285e99604809d8120505980421090501017601854100a0c0458d60210944100a601884100a4384583a0301014241461600842121d82983a03010e0940a60f0082408050618000301020181850180842080506580602108282c7d601808420a0b1f1806851089c100a6
  | 6, 2, 7 => 0x1808420e0507d806028a0201513604808a22704029804215c82034176048780412070298041204028307060108424140705d8071201084100a61600838dc050618120229ad8100a60f008240e05061812022b108100a6010849a080505d8071101440100a601048724a0505d812025dc3c100a6
  | 6, 2, 8 => 0x18082414070618040805060c81760000842121d829404218b82014176018084208060cd812027f848800868b1ac042104029812030104828086048086a080507d80602268201418604a440412050598064501084151560e80c041262829806020a8282c1860180870080d06180602108282c876
  | 6, 2, 9 => 0x1054101a0c05d8b80301014241460180842080546d8060210848111a604808a212040698042126b7014306018080a2109081806020902a3218601054100a0c0b58120301048280e601048940a0b8f58060210c60100a6018080a210e05183c021a88424406161ac0408050618060210848f00a6
  | 6, 2, 10 => 0x13b02408050b5804210902014f760180842260526984c080506022176108282c2f0885d8062131020141160480976270402980602108223e0a60180842150a0218060210c78100a601b54042104029858020942814186019940421050598060210c74100a68e1140421040298060210a6014166
  | 6, 2, 11 => 0x2f114042105059804219003814176010857e08054898060210848360a61600824dc0d0618042169820141760180842120545580002028482817501048b60a4c85d806026c82014186018080a120a0a983a0301098940a6220084208051d580421908201417604808ac1206829804219002014176
  | 6, 2, 12 => 0x180824c5050a98064592884100a6018080a35131018120210980100a6920083808050619220209020142d60180a42080506180602900201418601808432304029804210402a04176018084208061b98060a0b0bc301160109814160c05d80602108541a0a6048084208052f58060210828e62f6
  | 6, 2, 13 => 0x480c052007029806020402831026018084208938298e88901084100a6048b0041c25029900020e020147f68e0084212040298060212820152660180a400e0506180602108682c1f601a24042104029804050a928141760000c04210406547e03010142414601808f41c0505980602878282c186
  | 6, 2, 14 => 0x4120a0202e6860180842e40402985803010845614601084100a3085d9120210958100a6
  | 7, 0, 0 => 0x10843808250282ee0301048112c05061c060210898100a95b80c041204370341879500c04210902014e0001aa8040805061806210916c100a08b80006021082014bd60480c0421090282ce03014a4421204069c060202884940a17b9d0064501084141670000c041c0505830c0301086501204029c00030108556080d300c920210834142f7
  | 7, 0, 1 => 0x18084226044c414e0210848100a4c85dc066d01084240a0b380c053010848100a7018086a211382014f2f01808421205059c06020e16c100a0c3cb8042109020141779680c04211382014e0301085301204029c066b01084100a0c380c043509020142a71600c04210916c14e030101442120a029c58021094424dc05380c8a021095814167
  | 7, 0, 2 => 0x180842511302014e000180870080506180003010844e080d31300421090282c1770000c04051312814c000108572080505d8064501084100a16b80c053510870100a79200c04210902014e0301084253404029c060210848141699b82404212b048141679900c04210902014e000180842600402980602028d4240e053824580228848100a7
  | 7, 0, 3 => 0xc04bf0402830c039c008421204029c066d358084208053808421204068301770180838082502830e09018084e0805061c04840902014180bb800066b0108414166018082408054dc30e030108556080505dc060210848b60a0b380c053610848100a7010144215040282ee0345008422704029c06021094c100a17b97006021084834167
  | 7, 0, 4 => 0x48084212040682ee030101442120d059c120301070104a053cb8060209020141879700c04217182014e039d008422604029c068b10848141608b80c0421090282cba701ce404210902014e0916008421c04029c06025808424080538f80421090201470701808425604028dce2c4500842120505dc062176848100a08b80c04210e02014687
  | 7, 0, 5 => 0x1808ac1c0402830e0001084241a0b05d80621090201411183824060209020149972f00c04210902014e4c01808240a0b061c066d010842481053cec060210ad814167018082408050619ae0001808421c0a021806020e3b4100a0c38b00621040285e1172f11404210902014e0322aa0042104029c04351084814160bb874120301048940a7
  | 7, 0, 6 => 0x6000c04210e0282ce0301084240a0b4f1c040510848800a0bb8b00602108e0800a7000082a08050602ec2c01a28041205061c04211302014160bb80c048b1084810e973a00c0421090282cf3b010842408050b5c064901084100a0fba00064501084100a70180842ed090282ce0004808a21204029806450102014183fb80006021084810206
  | 7, 0, 7 => 0x48b004211382014e0301085762604029c060210820142f9fbcf8060210848100a70180842120505860e0301084380805379c0003010d424c504300d140210848142a70180842970e02014e74229ac042104029c06021a84814160c38b0060213020141870180842b80e02014e2c01808420a0b0bde7a03010861e0805382406020902034187
  | 7, 0, 8 => 0x248084212068282ee0301084240a0b509c12030109c104a05387406210902014117018084212040285ae0210aac24080505dc06021082014183238842408050442e6870180842260402854f41018084208050bdc1203010d4240a0b38000602090682c1860180842120402978e03a0008422604029e760901084100a17b8247c0210848100a7
  | 7, 0, 9 => 0xb004126e02830c0301048b6080d061c060202848800a0c380842120402a861774000c0408050bc30e03010d44240040bdc120301084100a32380c0426040282c18701808aa210934014e0202884244a0505dc580301084704a05380c8a0294884100a70f0086a210902014e03013e40a1225029c06120402830110bb80842120412834177
  | 7, 0, 10 => 0x180a6a210902034e7201808421204029c1202948842408053824b821090201411701084ac12040285ae0324808422605059c5803010843883053d1c060210848100a7018080a310912814e2c26008421205059c060210848100aa3393006021084828087a080c04210932414f3b01048100a0c1fdc060210848100aa2bd10060210848100a7
  | 7, 0, 11 => 0xc04210924814d4b01808240805061cb80322808420a0b3d28042109020141770180956120402830e030104814160c05de92032280842080538740602108481416701aa004210902014e021084814160b9a1c060210820141f0c380c04120452014187019b4042104028c8e0001808420a0b1918000310820141f08b0780435108481c0a7
  | 7, 0, 12 => 0x18080a216c02014e0301084240a0b4adc8a021082014180bb8b00602108498a0a7048b004210902034e0301534421204029c048b10a10100a0bb800060210820180a601884a2120402822e030108424080d1a1c06b135808420805380012025d848100a601084a612040282ee0301048100a0c531c060209020941a0c380c92020903414187
  | 7, 0, 13 => 0x842d8040282ec09018844c0805045e76090114c24080538248a02108201417701809da120406830e0301084b608050bdc00030108414160fb024060202848940a70180842120453814e092e008421205059c120301048104a0d38240649010481a0a70180824080550c30e0310898100a0c045c06021a8842414043824060210849920a7
  | 7, 0, 14 => 0x1048100a0c05c5ae6d2280842080505dc000310898141608b00c040510820342f7018084251090282ce0022808420a0b05d8060209020141873380c0421040285eba7018084240040283ee03010d442120a039c06022b048101a0c38b0421204028221770480c0421040292ae00018080a2109051806021084a620a0b382404ff10848100a7
  | 7, 0, 15 => 0x1600e0c021082014e7401808420805191c12030114c2408053809f22109020141772600c0408050bc30e020288438080505dc0602108701416a83808421204029fc1779680c04210903414e030108424080553dc06021089814160c380c048b42020141870480c04216602014e0349808240805061c043510820142f0bb970060210820146e7
  | 7, 1, 0 => 0x180842120a0202ee0001809b008050618060210958100a32380c04210902034de701d488a021082014e2c01808422620029c0003368084a08053024060210848108d70480c8a020402830e0901a78042104029d140210820142f0bb80c042113020155170480c0421130282ce039d008421205059c0602028d44c080538000421040685e176
  | 7, 1, 1 => 0x18086a08050bc30e0001084100a3705da820210848100a0bb80c042104028dc7c7019b48a020402830e0001808c40805061806450108558080538000645010282c1860180824900402830e03010717e0805061c06021a848100a16b8b0061204028301172e00c041c0402830e0301084104a0507dc060202884100a3738b00421090282c177
  | 7, 1, 2 => 0x1914045b0402830e09018086a08050bdc000301020342f0c300c428e090201411701809f2120402830e2c01808422625029c060210820142f18380c04050e02014187018082408053f830e03010842440042e9c060210848100a39b80c04214c0201551701084a812040282ee0310848100a15045e9203010842408053800d84501084100a6
  | 7, 1, 3 => 0x2600c0421878282ce0301084240d0505dc124901158240805380c043509020155073a1140421040282ee030122c421268029c00020e02014180bb00c045510950100a701ac4042104028c8e2c01808240a0b061c060210848100a91380d1402040285e1879d80c0421130282ce0210848100a0c05dd00020902014180bb8086a210910010177
  | 7, 1, 4 => 0xc047a090282cc80018086a1204029c584c01084100a17b80842840e020141770000c0408051b830c0301084240a0b0a9c0602a98842408053d04060209020141879d82404120402830e030122c42ab04029c06020902014189fb80c042604028309970180842bb090282ce03010c4240805061c003e01084100a17b00c0421091e014ba7
  | 7, 1, 5 => 0xb004210928014c0901808a81204029e820276084240805380c043509100101870192404210a82014e1d018084208050bdc066b01014420805380c048b10820154372600842120402860e5c010842408050b5c003e010859608053024584501084100a7368084212040282ee03010d4432004029c00021084814160bb00c8a021082014687
  | 7, 1, 6 => 0x191404560402830e03450080a2113029c12030108424dd05380c0421040285f2b7018086a219003814e0901808240805061c1203010d42440043cb4060210ad8100a701084245b040282ee7401914040805061cbc45010844a08053d50060210848100a7019140421128282ce00048b004122502980645013b4100a0c3801000209020147f6
  | 7, 1, 7 => 0xe80c04050912814e03010841131050bdc00092b048100a08b00c04f91084810e970480d12021082014f2f01808240805061c040510848101a0bb8000602090282c1861600c04211c02034e0301084241a0b541c06020902015550c3a2c42120402822177010842408052e82ee0301210380805061d624501084100a0bbd0412022b048100a7
  | 7, 1, 8 => 0x1914042104029bce0301048100a0c55dc0003010142414053170060209020341871600c04212682014e0301084a208050bdc98020902014180bb80c055610870100a7018086a210928010e1d26008421204029c000301014940a17b00c42120505830117018084226040285ae0322809162504029c000301084840805300cda020902014187
  | 7, 1, 9 => 0x1ac48a020402830e0245884240a0b05dc06021084ab80805380c042130020153f70000c42150402822c0210bb424080505dc060210848100aadb80dc20210848100a70180842120402ab4e00019ac040805061a822c010842408053cf4060210849880a70180842120456414e0901884240a0b045c060210848100aac3800000301084100c5
  | 7, 1, 10 => 0x180842260402aa0e0016008421c6e02983a0301084240846b80d2202108481a0a7010d42408050602ee0301085da0805379c060202848101a0c3b0004210e02014177018084212070282ee0301084240805139c000901158240a0b300d161204028301170180842150402830e039d0084208050bdc06028a084100a3239707c0210848100a7
  | 7, 1, 11 => 0x450082408050602ee0301084240a0b545c12021a848100a0bb80004120406830176018080a35090282ce0301084255d04029d800301084100a373824580210848100a700008421204028e0c0301086501205059c0421090201417183824045609100100a79d80c04b60402830e5c01808420805191c06021a884700805382406020902014ba7
  | 7, 1, 12 => 0x18080a2104028c8e0901808422704069c042142048101a0bb8267a0210848100a70180916120505830e7401808240805061c0421040282c2f0bb9240412040282e68701808421c050582ee03010844a1205059c980301084100a3eba00060210898100a70000c04210a8282cc000180842380406980602af084240805380c8a8901084100a7
  | 7, 1, 13 => 0x248084226040282ee0301084380805581e760301084100a5ebac4042109020141770180842120402abee2c01808100a17861d800301070100a0c3cc8060210848141670180842152002014e0001808424d040298060202884384a053824980210898100a7018084212044c574e0901a14421204029c7c03010844c08053d2c060210870100a7
  | 7, 1, 14 => 0x6000c0421090282ce5c018080a1225029c060210820142f1538740421090201417701d000421040285ee092e124041204029c060276084240e053800586b01084100a60180843610902014e034500a522109029c060210aec100a17b80cd60210894100a70180824080506060e0001084100a3205d804214f870100a0bb80c04c1108481c0a7
  | 7, 1, 15 => 0x1f8f804210902014e0210848100a9585dc060242048101a0c38007c020902014186010843808418282ee03010842a0825029c076501048100a0c380c0564090201418701808100a0b0bc30e021a8842a080505dc880301084100a32380c040510820141f70180842120402ac6e0301588421204029e760301084c008053808421c04028dc177
  | 7, 2, 0 => 0xc040805060c8c030127c380805061c0003010862e0805300c0a211302014117450084215040282ee450101442080505dc064901098100a0c38b098020902014187019240421050585ee0358808240805061c064901084249205380004210a8203417601884ac120505822e09010d5d81204029c064501084100a78b80c04351084814737
  | 7, 2, 1 => 0x1914d602108282ce5c01914040805061c060245884241404380c421204028222d70108424c5040282ee0001014244a0505d806022a884240e053824064901098100a70e80c04120402830e020902014180b9a1c060210848100a77b80c040509128142a70191404217902014e021084811310505dc060210d9824080538b0060210898101a7
  | 7, 2, 2 => 0x18084212b40282ce0301070108305061c060210848720805380d120210848100a7160086a210937014e0210898100a0c05dc04210e04814160bb80d9c4501084100a7019140421b382014e0301085080805191c00211302014110bb0245802108e0100a70180a6a350902014e0301070100a37061c064901085f60805380842510902014177
  | 7, 2, 3 => 0x480c4208050bc22e09018082408054adc060202884240846b80c8a020282014187000b004210937034c03010d42408051a1c000301020141f0c300c040510898141679d0084212040282ee4501084100a0bda9c125c01048100a0c380c040529848100a700008ac12040285ad4101808430f04029c042109022d20a0bb80c4208050bc30117
  | 7, 2, 4 => 0xc420a0b0bc22c03015b0421204029c00450102014180bb0000421130282c1761600c04210e0282ce4c01808429804029c0412040283017b5b80c0421090282c2d79680c04211302014e1d04808ac1204029e543e01084240805380c0421878201418701808aa210e0282ce030108424085a029c06027c884380805382458021a848100a7
  | 7, 2, 5 => 0x1848100a0c1fc22e02b788424080505dc1203010498a08053800060210c84100a60180842120402adcf4b01808421204069c9291010844c0805380c041c090282c18701808420a0b0bc30e0301084241a0b05dc580301084240aa8380edaaa01084100a70180916210903414e0001898100a0c04585803550084208053824060209022620a7
  | 7, 2, 6 => 0x480c0421050585ee000000c040509051406021a8844c0e05380006020916c1499601808421204068fee03010146a08050bdc0003010861e0a0b300012027f848100a601808422504028c8e450108508080505dd000310848100a08b80c0421090282d4570480c04510902014e0301014421225069c012401084380805300842262002014177
  | 7, 2, 7 => 0x1808aa215f82014e03010842408055c5c12039d00824080538080a2109020141770180842122002860e0301084c01204029c0602091a8100a0c3a0006020e0201418701dc004210902014e0209020940a0b9a1e7a0301084b2080538b0041204028301770192404211382014e2c018084240050bdc120301098100a0c380c0421040285f517
  | 7, 2, 8 => 0x9e80c04211c02014e8001808421205059e5c0901084240805380c041205058307f70e80d0a210902014e0210898104a0505dc042109020142a0bb8b006021095c100a70000c04210402a04d400108424080505dc04215d848100a0bb80e4a0210848100a7019140421040299af410180842fd04029c00030109814160c300c042109020143d7
  | 7, 2, 9 => 0x9d80c04260402830f2f01808421c04029e760301084141617b80c04262d8201418701dc804210902014e020902014160c05dc06021084ace08053874060210940100a70191404840402830e092e008240825029c072910848100a08b8b0060210928142f70180916214202034e0210a3824080505dc064501084100a93380c04262002014187
  | 7, 2, 10 => 0xa080c04211382014f3b04808422704029c060202848100a0c380c04051a848800872600c050f0402830e4901084240a0b05dc1203010855608053914042112820141770480842560e02014e0322808420a0b191c060210848940a18380d620245884100a7a080c04bb0902014e032280842080544dc580301084241405382498021084814167
  | 7, 2, 11 => 0x48b004211302014e0001048100a0c05d8060294884240a0b39700621090282c1170000c42270402822c0210848100a0bc1dc060213020940a0c380c041204028302a7b980c04210e02014e03a0008240805061c122c45008421205380c04210e16c100a701808100a1786132e1d01808421220029c122c0108424b30539300421090282d557
  | 7, 2, 12 => 0x192404120505830e03228084a0805061c0003010844c14043024060247048100a70000c04212b82014c03013e4421204069c060202884240a7f380c04c110898100a710848100a0c0442ee0001808aa54040298060245884240e053824060213020940a71613004210912814e80010842408050b5c1203012ec240805380c04211382014187
  | 7, 2, 13 => 0x180862210902034e0901924041205059c1203228084a0805380c0412045d4141870000c0421138282cc0301085080805379c04210a82014160bb80ee80209020141870108424400505ed6e6c24808421204029c580301084241a0b380d140202884142f7048842408050442ee0901014ac1204029c060210848d40a0c3874060210848940a7
  | 7, 2, 14 => 0x180aee210e02014e03013fc421205059e9603228084208053800060210ae4100a60180916210e0282ce0301084240805335c580301084100a43b80042120505822176019140421050582ee030108438ed04029c06022a88508080539b4d84501084100a701808421205058e6e021084810c40505dc0602108481176053a0006020902014997
  | 7, 2, 15 => 0x18080a2109021d2e0901084240a0b05dd000301048101a0c38080a3509020141779700c04215b02014e03010d4240a0b541c064501084100aa1b80c042109020152670000c042104028fac2c26008430f04029c066d228084a0805380c040510854100a7018080a120402974e0301084100a178b5c0602bc084380805380842120505830177
  | 7, 3, 0 => 0xc240a0b06022c1d01808a21204029c060209021880a0c380c0412045e8141870122c2408050602ee00018084212051cd8042112848100a0bbcb40602108481416701808421205058c8e0901848100a0c045e7a2c0108424dc05380c04051a8842440701808421c0402860e00018084226068298580210848800a0bb80c057910848100a7
  | 7, 3, 1 => 0x480c04120505830e03010842492054adc060210848117b05382404212b048101a7160084212250282ee0335808420805191e7a03010844c08053930042109020142d7010842440050582ef2f01808421204069c060220884240805380c04210402aa02f70180842120406aaae0301014425004029c060210820146e0bb8007c0210870100a6
  | 7, 3, 2 => 0x18083808050602ee0301084100a321d5c060210848b6080d3825260210848100a71600c04122d82830e1d01808421c04029c000301054100a0c3008421c040282e6874000c0421040285ee000180842080521d812030108484080538b0060209100141870180842123c02014e030916c100a0c045c0602090201418a8bcec0421090282c177
  | 7, 3, 3 => 0x180824400505830e09018086a2704029efa030108424080539b4d80210848100a70180842122d82854e4901084100a1785dc1203010942408053cb80602108e0100a7be00c04120402830e4501084240a0b05dc060213022620a0c3808240805061321770180842122002854e09260084208050bdc7c0301084100a17b80c04120505aaa187
  | 7, 3, 4 => 0x1bb424080506022e091600c041225029c04210e0201417b5b930041204028307f7019b404250902014ec001808240805061e76030104814160c380c8a027c884100a7018084212ac8282ce2c0180842d804029c06020916c14160c38f8060210b2c100a7048b042120402822e2c01808244a05061c125c01084380805380c42120402822687
  | 7, 3, 5 => 0xc04211303814c030122c42120d059c065609020141808b8005803010842414601914042104029e8e3e26008421204029c060210bb424080d3a28040510848141770000c048b2a02014c0301084a21c04029c580345008423805380e74021302014187019240412040285ae0210a7c24080505dc060210848940a153800060202870940a6
  | 7, 3, 6 => 0x1808421204029cce2c01084240805545c3a03010844e080538b0060210820342f7048b00421090282ce090180842120a021c0421090282c1718380c0a21040285e11701808421205058d0e02028844c080505dc042109020146e0bb800060210a60100a6019240408050bc30e03010844c0a0b541c077e22808420805380c8a02090282c187
  | 7, 3, 7 => 0x480842120402a7ee8001914040805061c06027684814160c380c04210e0201458716008421c040282ee030108424080d0c1c06021a88424087f380c04c110848141670480c9202040285ee0210848100e0505dc042109020141716b80842120420c1417701808aa214f82014e00019940421040298045510870100a0bb80e940210848100a7
  | 7, 3, 8 => 0x18080a510902014e2c018084208051b9c06022b04814160c380d140202848141870180842bb8782014e0310848100a6f045c06024f848100a0c38083812040283017701084100a178602ee03013b0421205059c7c021a884240805380c045510820146e7018080a218782014e0010820142f0885d8060202848113105380c8a6b0102014187
  | 7, 3, 9 => 0x180824084182830e0901808421206829ce80922808420805380c04550e02014187010843808050582ee8001924041204029f000301084380805380c041c0402830967018080a260402830e0301048100a37061c06021094d6c08053dfc060210848100a7018080a21050585ee001f008421204069806024b870100a0c380c04210903414187
  | 7, 3, 10 => 0xc100a1786022c03010842408051c1c0421090203417343930060202848940a7000084c08050602ec2c01808380805061c124501084ac080538000421050585e1760191405811082014e0301048100e05061c060209020141816b80842120402aa01772600c04210932414e002f114042104029a5a0301084100a17bcbc064501084100a7
  | 7, 3, 11 => 0x18086a21070285ee03010d442080507dc060210870100a15380d540210c40100a701a440421090282ce0210900100a1785dd000210848100a0bb80cda02108481a0a70191404212d82014e0997808421204029c06022a884240a0b38240602090201c0a72e00c04215582014e0301048101a0c05dc06021084814166f3874060210848101a7
  | 7, 3, 12 => 0x4808ac12040285ae03010146a1225029c077e010842408053800060210820341f69700c04211302014e4501084100a3205dc125c0108424080d380c041c040282c18701808421204029e8e0301084240805609c06021a88424c90538f8042109020141770480c0408050bc30e03013fc421220021c580354008420805380006028782014186
  | 7, 3, 13 => 0x18088008050bc30e0301084a21204069c000210aac100a0bb000060202848941a601084104a050bc2ee4c01808422605059c0421090203417b5b800060210a7d060a6018084208051902ee0001808141617861a7a0301084240a0b3802480210848100a601a280421040283ee0351114042104029c584535808420805380c042121048100a7
  | 7, 3, 14 => 0x493004120402830e030104a620a0b061e5a030114c240805380c8a0245884141679d80c0408050bc30e2c01a28042113029c7c0301048100a0c3cec120210ad8100a70180824400506132e03010856c08054fdc064501085da0805380c045b040285e187a080c04210903814e03010844c080d061c000301084100a52b00842120a02014177
  | 7, 3, 15 => 0x28842408050442ee0301084240e05061c06021a88424400738b006211c02014117018086a21130282ce0336ac4042104029c060210e10240805380c043510848f00a7018082408c182830e0301048104a050b5c92020902014180bb824060210898101a701914040805060c8e0301014422704029c580210848100a16b80c04212682014307
  | 7, 4, 0 => 0xc0421130682cc0301084ac1206829c0602090201418a7b8249202090201417701808104a050bc30e03228080a2504029c064501084100a183800bc0210848100a60000d50021082014c7404808421204029c060210ad8100a0c3874580301048940a701808430f0402aa2e0001808422b0a0218580210848101a0bb80c9202108e0100a7
  | 7, 4, 1 => 0x2404560e02014c0901808104a050bdc073a0104814160c380c048b10a7c100a70180824140402830e024588438080505dc122c01084100a17b80c0529090201418704b0004210e02014e5c01848100a0c045c0602c088424080538240602108481c0a7018080a12250282ee0001809560805061804210e0201417c2b8b0980210849880a7
  | 7, 4, 2 => 0x10144212050582ee1d010c4421204029c580301084700a0b3800060210ad8141660000c04210a0205ec03010849a1204029c060245884100a37380c040510898800a701808421c0505830e0901808241404029c04210902034160bb824042109020143070180b0c210902014e03013044208050bdc060210848100aabb80842120429014177
  | 7, 4, 3 => 0x19140408050602ee1d01914042104029c8a021082014173439700602090282c1870180916214229014e0901aa8042104029c00030109c100a0c3000e86b01084100a60000c04210402964d2d0108424080505dc120301084380a0b38b0041204028307f7010842408051902ee2c0180824080d061c060509020141808b80d54021082014187
  | 7, 4, 4 => 0xd5402108282cc0926008240825029c060209021480a0c380c04210903814ba7018080a211312814e021084810b30505dc060260814244a05380006211c02014116248084215040282ee03013fc240805061c0602108701416aab80c042109020342a70192404211303414e00018084212052698060245870100a0c380024080506022176
  | 7, 4, 5 => 0x49708a021082014e0901048100a0c05dc0602c4085b00805380c0405090282c1871600c042104028c8e021a884240e0505dc060210848100ac3bca8060210aac100a70480c42270402822e2142048100a0885dc014401084240805300c0412040682c1879200c04210e02014e0301084700805061c000301048d40a0c30003a0301048940a6
  | 7, 4, 6 => 0x191404212882014e000180842380505980002090282c180bb00c058910848100a79680c04210937414e0301084240d054ade5a0301048100a0c380c041205058302a70180842120402a78e03015e0421204029c0602090201418323801800210afc100a60180842bf0402830e2c01808421c25029c0072010842408053000060210834142f6
  | 7, 4, 7 => 0x1a1024080506022e000180842bf050598060210848100aa138000602028d4244060180842560903814e0901808422705059c04214204814160bb808244004028301779e80c0421040285ee0301070100a0c265c060209021660a0c380c042129898100a701809f2210929014e03010144a1204029c000901084100a0fb00c04210902014307
  | 7, 4, 8 => 0x480c04350903814e2c2280842080505dc06024588424810538d8060210848100a79682404560902014e0010854100a0885d8b8030108424140438000602108ac100a6048b092020902014e03248082408051a1c0602108492408053cec041204028301777980c04210902014e0924a44041204029c06021a8481c0a0c3808245b0402830177
  | 7, 4, 9 => 0x4a2804560902014e1d01808421204029c00090115824080d300c04350916c100a70180a52210910014e0901158240859829c060210958380a0b380824082502830177018084208050583ee4501048100a0c05dc048b10848101a0bb80c0408988285e1870191405141082014e2c018844c0805045c12021a958240805380842150402830177
  | 7, 4, 10 => 0x842120a0202ec03014d4240805061c04ed0902014180bb80004210a8282c176018086a210a82014e026088424080505de2c0322808420805380c058b10848100a70002526020902014c0901048104a0505dc00090114c24080534b5220210848100a70191404210402b14e0301084241a0b061c06024204814160c380e22aa01084100a7
  | 7, 4, 11 => 0xc048b4702014c0210848100a0bd7dc0003010841c0a17b00d140210854100a7010842a40040282ee0301154421c68029c078c2280842080538b0042109370141870000c04210a82034c2c01808421204235c580322808100a0c380e7402040285e1872e00c04210903414e2c01808422605059c060210870100a16b82406021084834167
  | 7, 4, 12 => 0x493004218782014e0301084100a37581e960310848100a08b80c04211c020143070180824a00402830e0301086ce0805191c0621090282c110bb824580209020141870191404210402854f4101808422604029e7609010844c080538080a21040285e1770180842260402a7ee03010841416a80bdc0602108483416aab80c048b0902034187
  | 7, 4, 13 => 0x188424080550c22e3f0180842120a021c00030104828080c300c04210e02015507018842408051fc22e03010842408b4829c1203010851e08053a0006021302014187018086a211310010e2c01808421225069c000301084100a4ab000060209128142a60180982120402830e0322808428e04029c0421090201417c6b8f8048b10848100a7
  | 7, 4, 14 => 0x4000c04210e02014e0301014100a17861c060210848100a2c380c041c04028307f70002406020905010c000180842cc04029b1c0301084240805380c8a0210820156a72200c8a021082014e022a88424080505dc060245884100a3238000421090341417601809d8120402830e0336808428404029c04210a820940a0bb808421204029bc177
  | 7, 4, 15 => 0x191405901082014e0301084240a0b1fdc068b10a10100a08b8000408050bc301760180b1e210902014f3d0108424080505dc3a030108470080538f8060210870100a70000c0421091e014c03010844e08050b5e960301084240a0b380c051410848100a701808240805062d6e2c0180842e004029c06020902034184cb8b09802108e0100a7
  | 7, 5, 0 => 0x180916050912814e021a848100a0b9a1c000210b64100a0bb00d22020902014187010842408c88282ee0301154240805061c060210898b608053c58060210848100a70000c04120682830c021084872080505df0003010842408053800060210871a00a6018082408050612ce039d0842408054adc060210848100ac5380d54021082015027
  | 7, 5, 1 => 0x108572080505cd0e0301084a61205059c000922808ac080534b8060210820142f70180842260402974e030107010dc05061c0412044c414180bb9700602108481c0a70180842d80402830e450122c42080505dc000901808240d05300c052910870100a7019b404211282014e1d018086a1204029c580301048100a0c380c04212b04834167
  | 7, 5, 2 => 0x497004350902014e0926009761204029c980301098100a0c3800060245894100a6018084212040685ae0301084a23804029c980301084141617b80d9c4501020141879e80c04120402830e090180842d804029c060210848100a15380c8a02108282c187010d44226040282ee030122c428405059c069301084240a0b380c040510898101a7
  | 7, 5, 3 => 0x180b28210902014e030108424080564dc124c010844e08053970060210870141670180842080d0bc30e0210870a8080505dc580210849b80a183800060210b6014166018080a215b02014e8a010844c080505dc580301084240a7f38240645010841416701be442120402822e0301084100a3244dc000210898101a0bb00c059210870100a7
  | 7, 5, 4 => 0x18086a21050585ee0301084380805489c068a01084240a18382404210902015517019b48a02108282ce090180842080d0bdc0421090282d500bb808421c0402830177018c442120402822e0301658421204029c0002108481c0a0bb00c8a0245820141872200c04210902014e0301084259504029c580345008420a17bce804120402830177
  | 7, 5, 5 => 0x1f80c04210902014e034d808421204029c000301048100a0c300c042113020143070000c04050931414c030108424080d541c060210820146e0c382404210e02014177018080a210e0282ce030108424080541dc0009010842a080530084212040282e3d7018084242040285ae03010d44c0805061c0602090201418cbb824580210848800a7
  | 7, 5, 6 => 0x180824080d060fee0301070a80805061c120301084100a373a00061204028301172600c04215582014e03450084c0805061c0602c80842408053cb4060210bec100a70480c04351302014e00018084c080d061806023d084240a0b38000602108682c2f601aa804051082014e0901158240805059c1202108481416aab80c04f91084814167
  | 7, 5, 7 => 0x480c041c2a02014e03010481416a8061c06021084814169fb80c040510900142f70000c04120702830c0916008421225029c07990108424080538007c0210898100a6018086221090282ce005500842080505d80003448084208053200060210848101a70e8b004210937014e2c018086a2109101c060210848100acc380004210e0282c176
  | 7, 5, 8 => 0x18080a211c02014e2c26008422604029c060210854100a0b380c920210848149a70e80c0421092cc14e0960008421204029c000301084141637350406021084814167010142408050602ee030104a140805061c06021a88424d005380c059a10848100a71600c04380402830f3b04808421205059c0003012d8100a0c30f8060210848101a7
  | 7, 5, 9 => 0x4000c04120505830e1d01808422604029c06021a88424400b380c04351084814fa72f00c8a021082014f2f01884240805045c06021a885560805380c043510bf4100a70480c041c0402830e000480c0412070298066d22808428105382406490109c100a70000842126e02860c0322808100a0c335ea803010843808053874068a01084240a7
  | 7, 5, 10 => 0x30101442bf04029c12212b048100a08b80c0421090282c187
  | 8, 0, 0 => 0xc0421091001416701914042109020141889d824060210848100a80480c042109100100a80000c0421090282d5570000c048b09020141870000c04210e020141770000c042112848100a79d80c0421090201418800000060210854100a6000b0060210848800a701808421220020141880000c0421090201551700024060210848141670192404212b048100a80000c04051a848100a7
  | 8, 0, 1 => 0xd140202884240a70000c04214f848100a700008421c09020141770000c8a6b01084100a7018080a210e048100a801924042109020152b80000c920210820142f7019b48a0210848100a80000c8a0210848141670000c041204028309970000c425609020141170480c042109020940a80480c8a0210848100a800300060210848100a7004ec06021084814167000b0060210848940a7
  | 8, 0, 2 => 0x1a28042109020141783a00c8a0210848100a80000c041c09020141870000c0421040285e1870000c04210902034177000000621040285e1160000004211302014176000b0060210870100a70000c042109020142d7018086a2109020141780000c045510870100a73a4ec060210848100a801808425609100100a80000c040510898100a70000c042109020146e70000c04212b04814167
  | 8, 0, 3 => 0x4ec060210820142f7000f8060210848100a701ac48a0210848100a801924040510848100a80000c042120020142f700200060210848100a7018086aec10848100a80000c041204028307f701809823510848100a80000006021302014186000000602108282c2f60000c042109020155072e00c920210848100a80000c04210e0201416700024060210820142f70e824060210848100a8
  | 8, 0, 4 => 0x2e00c04210902014188018080a3110848100a80000c0412043701418701808aa3510848100a80000c042109050100a70000c052910848100a700170062109020141179e930060210848100a800000060210aac100a60000c042104128142f701809f20510848100a816130060210848100a800124042109020141770000c8a02108201464700024980210848100a701d00920210848100a8
  | 8, 0, 5 => 0xc04ff10848100a70480c040510848100a80000c048b10870100a70000042120402822176018086a2109020141680000c8a02108201417701924042142048100a8001700602108481416700024064901048100a7018080a210902014188000b0060210848101a70000c0a2109020141170000c920209020141876000c04210e048100a81600c043510848100a82600c04210902014168
  | 8, 0, 6 => 0x18084212040282c1780000c4284090201411700008421220020141779d80c040510848100a82e00c042109020940a80000006120402830116000000421090282c176018080a2109100100a8004b4060210848100a70000c0421090201464700024042109020141770000c0405108481416701809f22142048100a80000c042109020341672e00c042109100100a80000842120402830177
  | 8, 0, 7 => 0x18080a212b048100a80000c04122d820141879780c042142048100a80000c042142048141670000c041220020141870000842120412814177001140421090201417701809162109021480a8000000602090282c1862600c048b10848100a80480c042142048100a801914040510848100a80180842840902014188004ec0421090201417700024060209020141870000c0435108481c0a7
  | 8, 0, 8 => 0x60210848280860000c04ed09020141870000c04c110848100a700024060209020940a70000c042109280100a700024580210848100a70000c042109020146870000c0412041281418701a28048b10848100a80000c8a0209020141870000c048b10848101a79d80c042142048100a8000b0064501084100a701809163510848100a80000c053510848100a7004ec06020902014187
  | 8, 0, 9 => 0x480c042109020142d800130060210898100a7000000602040285e186004f4060210848100a701ac4042142048100a80000c04210e021b80a7000b0060210848100a70000c045510848100a7000000602108481a0a601914042112848100a80000c04210902014de7000000421040285e1760000c040510820142f79e8b0060210848100a80e80c040510848100a80000c04560902014187
  | 8, 0, 10 => 0xc0421090282d5070000c04210e02014187000000602108481c0a6018080a2109020142a801d00040510848100a80000e740209020141870000c04210e150100a71600c048b10848100a80000d140210898100a700000060210898101a601808aa8b10848100a80180916210902014de80000c043510898100a72e00c040510848100a80000c0412044c4141870000c8a0245884100a7
  | 8, 0, 11 => 0x2600c042109020141880000004120402830176018080a2142048100a8a0930060210848100a80000c040509020141870000c042109021b81a70000006aa01084100a69680c920210848100a80000006021087014166970b0060210848100a8018086a2109021b80a8001700602090201418700024060210870100a70180916210902014168000080a210902014177000b00602108e0100a7
  | 8, 0, 12 => 0xc042109020341870000c0484090201418796824060210848100a80000c04212b070100a7018086a21090201418800130060210848141671600c04210e048100a8019240421090201417801808aa210e048100a8004b8060210848100a7a080c043510848100a804930060210848100a800000060210afc100a60000c04210e020940a70002406021089c100a70000842840902014177
  | 8, 0, 13 => 0xc040510848800a70000c0421130201416701808421204028301780000c4212040282217796cec060210848100a82600c042109020940a800000060210848341660480d140210848100a80000c04351084814167000b0060210898100a700024060210848101a70480c042109021660a80000004210a82014176000b0068a01084240a701a28042109020141880480c043510848100a8
  | 8, 0, 14 => 0xc04212b048101a7018086a212b048100a80000c042109020154371600c920210848100a801808421220020141780000c040510848940a701925220210848100a80000c042109020941a70000c9202108481a0a70052c060210848100a70000c042155848100a70000c0421090282c177018086a2109020940a80191404210902014648018086a210902014ba800000580210849b80a6
  | 8, 0, 15 => 0x64501084141661600c042109020141880000c04210e2fc100a7000b006210902014117a580c048b10848100a800170060210870100a700000060210b60100a600024064501084100a701809822109100100a800130060210820142f70000c8a0210820141870000c048b10a10100a70000d260210848100a701808421204128141780000c042129848100a701a2804212b048100a8
  | 8, 1, 0 => 0x4ec120210848100a71600c042109100100a80000c042109020153f70480c042109020141680000004210e02014176978b0060210848100a8000b006021084814167018084212040282c1880000d140210820142f700000060210820342f60000c04f910848100a70000c040510870100a70000c04210902014fe7048b0060210848100a80000c043510820142f70000cda4501084100a7
  | 8, 1, 1 => 0x2600c040510848100a80000c042142070100a70000c8a0210958100a700024060210848100a71600c8a0210848100a8001d0064501084100a70000006020e0201418601924048b10848100a80000c0421090201418700200060209020141870000c043510848800879e80c042109100100a89d8b0060210848100a80000c04212a048100a700000060210820146e600504060210848100a7
  | 8, 1, 2 => 0xc04210902014ba70000d624501084100a71600c04210902014308018080a3510848100a800000066b01084100a60000c04210916c100a72e00d140210848100a800170060210848101a700130042109020141770002404212b048100a72e00c043510848100a82600c04215d848100a80000cda0210848100a7004bc060210848100a7000000602108481416601809f28b10848100a8
  | 8, 1, 3 => 0xe8b0060210848100a8019b4048b10848100a80000c048b1084814167001d0060210848100a72600c042142048100a80000c042176848100a7002280421090201417700000042109020341760480c048b10848100a80013006020902014187004ec060210ad8100a7000086a210902014177018084256090201416801809162109020141880000c040510848101a70000d16210902014117
  | 8, 1, 4 => 0x7c0210848100a62600c042109020155180000c0421040282c2f70000d14020902014187018086a2142048100a80002406021a848100a700000060209020341869d80c048b10848100a80000c042109020143072600c042109021880a8018084212040283099801809162109100100a80000c04350902014187018080a210902014178000b0060210820142f700300060210870100a7
  | 8, 1, 5 => 0xc04210e021060a70000c04210e020146e700170064501084100a70000c04120402830177974ec060210848100a800074060210848100a7000084212040282e68701809820510848100a800000060210820146460000c04214f870100a70000c920210898100a7000b0980210848100a70000d620210848100a71600c042128848100a801809162109020940a80000c042142048101a7
  | 8, 1, 6 => 0xc042113020141870000c04210e0481416700000062113020141160000c042128848100a7000008a0210820141760000c042109314100a700000060202848940a6000084212040282f6b70480c04210e048100a80000c042109022620a70000c8a0202884100a700000060210820141f600024b80210848100a701808421c090201418860130060210848100a80000c042109020152b7
  | 8, 1, 7 => 0x130060210c3c100a7000b0060209020141870180842120437014188004ec060210898100a7000084212040282c1770000c8a0210a10100a70000c042113100100a700000064501020141860000006021089814166000b00421090201417700024060210898100a70000e740210848100a7a5824060210848100a801808421204028307f82e00c042109020141681600c040510848100a8
  | 8, 1, 8 => 0x19b4920210848100a80000c920210848141670000c8a0210894100a79d80c042129848100a80000c0412040282c1870000c042147048100a70480c920210848100a800000042109020141760000c042113020940a70000c042109020142a71600c042142048100a80000e800210848100a70000c04215d848100a70192404210902014188018086a21090201c0a80000c040510848100a7
  | 8, 1, 9 => 0x9d80c042109020153f80000c0421090282c187000000621090282c1160000012022b048100a600009162109020141770480c04210902014188000240621090201411701809160510848100a8a0824060210848100a80000c421204028301170000006020902014186
  | 9, 0, 0 => 0xc42120402822c0324808421204029c06021084810dc053800060210898100a601808421c0902014e030122c421204029c000301084240805300c042109020141671600c04210902014e00019140421040298060210848100a0bb80d140210848100a70000c04210902034c03010d4421204029c9803010842408053800060210870100a6
  | 9, 0, 1 => 0x60210a10240805380006020902014186000084212040282ec0301014421204029cb803010842408053800060210820142f60180842560902014e0301084240825029c0645010842408053cec060210848100a70180842122002014e00018084212050598120301084240805380c04210902014187
  | 10, 0, 0 => 0x60210848100a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9c00007ff8bffffff9f9fff2fff9c70707ffcbffffe3839ffe2fffff80000040000001fffe0000fffff8e0e7ff8bffe71c1c1fff2
  | 0, 1 => 0xd639c00006b28b58e400001aca2d610070706b202bfbfe38395b62d7f9f80006b68ab4bc838395a62fffff80007ff0358e71c1c1acb2
  | 0, 2 => 0x7fffffbfca718e3e3e534df83e07fffffbfffcfc83839fee2ffd007fff804ffe0f81fe01f03cfffff80007ffff5f47fc1c1ad80
  | 0, 3 => 0x7c1f800000403ffffe0001ada2ffffff0707ffcbf4fc9fe39fa7ed61638f8feb2354b437c7c6a59d5010071f1a927400bfffffe003f
  | 0, 4 => 0xf83e000007c003e0f8000000000f810000007c002b4bfe38395a63ff3f200007fb880000038380000ffd0000007ff0003037c7c6011d
  | 0, 5 => 0x7c1f807f83f0ff443601c7fa41000007fff800fffffffc1c1adb2ff3f27f8e7fbf80018e3e3e000dfffff800056d02bfbfe38395fe2
  | 0, 6 => 0xd7d1f80006b603ffffe3e3e010dffff20e0e7ff8800001f9f800008629c0000420881fb81fffe0ffcfff9c000000400000003e3e524d
  | 0, 7 => 0xfffff8e0e7ff8bffffe0001ad800000070707fbcbe0f8000000ec3d639c0f8f94937584003e3fac8dd639c70707fbcbe0f81c001a030
  | 0, 8 => 0xfd3f2007181206bfbfe38395fe2f83e07ffffc0f3ffffe00000fc3afeff8e0e56d8be0f81fffff03fffff200006b68bfcff9f9f9fef2
  | 0, 9 => 0xfffff800042488000003e3e000df83e07f8ffc9f7ffffe38395b62f811f80007c00f584000001ac80ffd007ffffff02bf00000015b40
  | 0, 10 => 0xfd3f270006a0cbff40000000100ffff27f8e7fffbf44000001fa40ffd0000000040358401fffffeffffd0000006b603e0f81c001f030
  | 0, 11 => 0xd639c70706b2ffffffe0001f100000007fffffbf3ffffffe01f13cd63ffffffeb2fca718e38385340f83e07e007c0c00003601c60001
  | 0, 12 => 0xd63fff0706b2cbf4fc9fe38003e07c1fffff804001f07e00000fc3f83e07fffffbf3e0f81fe00003c07c1f807f8040fe0f81fe01feff
  | 0, 13 => 0xafef20e0e57f880b03601c60581fffe07fffffff3fff8000000100f83e000000000358fffc1c1acb2afeffffffd6d88000000001fec0
  | 0, 14 => 0x29c620f8e14d301f07e00380fc207c1f800000403ffffffffff13c29c620e0e14d03ffffe0001fd80000007fff809fc00001fffe527f
  | 0, 15 => 0x2ff80000000000001fffe001d07c1f800e02d080b0360000010007c1f807f8360bff58e0001ffc007c1fffff83fff58e77c7c7acbf
  | 1, 0 => 0x7c1f80700360be0f81fffff27f00000707000003f8ff1ffc1fcbed439070006a0cbf4fc9fe39fefed638070706b2c3ffffffffe013f
  | 1, 1 => 0xfd3f20e0e7e98bf84000001fc80ad2f20000569881f07e01fe0fc0fffe07f807fff358e71ffffacb2f83e000007c0001f07e00000d80
  | 1, 2 => 0xfd3fffffffe9fc00bc9fe38003e07c1f800003f03e0f81fffe003cffd007fff8040358fffc1c1acbfffd0000000040358ffe00000000
  | 1, 3 => 0xff3fe7ffe7fbfbe0f81fffff000d639df071eb2cc1f07ffffe0fc0ffd0070706b600a70003e3e53400029c7070000cbe0f81ffc7f4bd
  | 1, 4 => 0xf83e07ff1fc0f41f001fffe0fc001c1f807f80d0f58e01c001acb0fd3f27ffffe9fffff800001ffc007c1f807003f0bfcff838395a62
  | 1, 5 => 0xfd3f27f8e569fbffffe0001fd80f83e07ffffc0ffff4000001f100fe3e07f807f2f3e0f81fffe0000d638070706b203e0f81c1c1a030
  | 1, 6 => 0xfe3e0000000003e0f81fe000000ad2f38e0fd698eb4bfe39ff5a63d639c00006b2000b037c7c6a59dfe3fc7fffff2fbfffc83839ffe2
  | 1, 7 => 0xfd3f20000000001f07e00000fc007c1f807f8040000bfe0001feffffd00000056d0000037c7c6001df83e07f807fbf3ff4000001fb40
  | 1, 8 => 0x29c638f8f94d03e0f81fffe003cff10000007fb0358e70000108220029c7fff800fc0b03601c00580ffffe7e7e7ffcbffffffe39fb7e
  | 1, 9 => 0x2c0d800001603e0ffffffff03f002e07fff800f3f4fc80001fa40f83e0000068003e0f81fff9fefed639c00006b28800001fffe003f
  | 1, 10 => 0xf83e070707c0c358e41fffffefff83e07fffffbf000001fffe000df83e07ff07fbf800001fffe000d000007fff83bff58e41c001acb2
  | 1, 11 => 0xf83e000007fb000007e01fe0003d639c70706b20358e7000000000ff3fff0706b2cbff47e0001ffc0f83e07ff07f2fbf4fc838395a62
  | 1, 12 => 0xf83e07f807c0fc00bffc1c00032f83e000007fbffe0f81fe39fefef83e07f80680c01f07e00000d82ffd007fffeb603f4fc9f839fa72
  | 1, 13 => 0xdf1f1a92741f07e01f80fc2f83fffffffc0fffffc80000010052d0c71f029670a7bfffffe013fad2f00e005698b58e7fc1c1acb3
  | 1, 14 => 0x7fff812feb4bc83e3f5a6ff83e000007fbfc0000000000ec3fffff8000004fff84000001fc8007effffff83ffff4fc9fff9fefe
  | 1, 15 => 0xffff20e0e56d88030060606010df83e00e007c0835be77c1c1adb2f83e07f807c000a71bffffe535dffffc7ff07fffbe0f81c7c6a49d
  | 2, 0 => 0x7fffffb03e0f81ffffa03052d0df07029643ffffe0001fff229eff8f8f94d341f07e0001ffffd639c71f1eb2ffff4360001ffc0
  | 2, 1 => 0xf83e00e0054083e0f81fe07f03dd7f9ff0706b6c81f07ffffe0d82f83e07000000c3fcff80000000007c1f800f80d07e0f81fffe003f
  | 2, 2 => 0xff3e07f807fbf3ffffffffffdbe29c600f8f94d33ff47e0001ffc307c00000003f03e0f81fffff27dfffe07ffffff03e040000000000
  | 2, 3 => 0xafeff8e7e57f8bf4fc9fe3ffa7ff83e07f8ffc0f7ffffe0000010307c1f8f8f97f3eb4bc838395a7f29c000f8f94d37e0f803e3e524d
  | 2, 4 => 0xafeff8e0e57f880007e000000030001fffff8000fffffe0001fb40f83e07f807c9f40000001c60481fe3e000006b203f8fc1fe01fcbe
  | 2, 5 => 0xffffffff07f6fbfffffffffadb2ffffffffffff0340e71c1c1a032002ff8000000ffffffffe01fdbcfff9c70706b6cbe7f81fe01f37c
  | 2, 6 => 0x8429c7070420cbfff81fe01f13cfff9c00007ff0358e71ffffacbf29c00000000403ffffe00005340ad2ffffffd69ffffff9f9f9fff2
  | 2, 7 => 0x7fbffffffff9f9fff2ffffffe7e7ffc8a71803e00534cfffffffff8040000bfffffe003ffe1007fffff20000001fffe524d
  | 2, 8 => 0xffffffff07fff8000000000003f29c638e0e14d03ffffe0001ffc001c03800f80d04a718e00005340fffff8e0e7ff8bffe71fffffff2
  | 2, 9 => 0x2ffffff80002b4bce3e3f5a6ffffe00e0056d8000bf1ffc0003efffffff807fff000001fffffec0fffffffffffff358e71c1c00032
  | 2, 10 => 0x2ff8e0e0008bfffc80001ffc029c63800000403ffffffe39fffefffe070006b6c3f8ff1c1c1acb20000071f1a9274a700000005340
  | 2, 11 => 0xe0e7fb8bffe71c1c00100d639c71f1eb2ff58e71c1c1feff00000007f8000c0000e003e0001adef20e0e56d88000000000524d
  | 2, 12 => 0xd7f9ff0706bfcfe0ffffe01f03f002ff800000003e0ff1ffc1f03e00063800000037ffe7000015b62f83e3ff8ffc0f40b00000000580
  | 2, 13 => 0xffd0070707ffc800000003e0241fe3fc7fffeb2cbff4003e3fffcd0000070706b2c800001fffff03cad2f20e0e7fb8ab7bce38395b62
  | 2, 14 => 0xfff9070007ffcab4bc9ffff5a7fad2fe7e7e569c800bfffffe0000ffffff0006a4c80018ffffe000d00000018180037ffe71ffffadb2
  | 2, 15 => 0xffffffffffffcbffff1fffffffeffffff1f180477fffffc1c00132ad2f20f8fd69beb4bfe00000000fffe07f807edf3ffff9fff9fffe
  | 3, 0 => 0x71f180077fff81fe01fdbc000007f8e7e9fbe0fb7ffc7f03dad2ff8e0e569880018ffffe003ff838070707c0c3ffffffff9fffe
  | 3, 1 => 0xffffe0e0e7ff8bffffe01fe0103000007e7e7fbcbfff81fffff13cffd0000007fffc0700e00000341fff9c70706b6cbfffc83839ffe2
  | 3, 2 => 0x2fe7e7e000cbfff81fe000100d639ff07feb2cfff401c7c7ffdd000638f8f94937fffc9fe39fb7ead2f27e7e7fbcbf8e71c1c1fcb2
  | 3, 3 => 0x3ffe71c1c1fff2000007fff800fc000060606000d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe1836f6fff9f9ef7df9fdce32fff9c76f6fffdf9e96cf9fdce22fffffc949000639e96dffffce22ffe5b3efffff9f9ee71d9d9ce32
  | 0, 1 => 0xc621832726308b18840c8c98c22c621872726308a9e96c797d4a22c7a1b327b6308a9494878794a22fffffededfff7718e71c9c98c32
  | 0, 2 => 0x36b6fff9ce718e363673cdf87e4ffb6fffff9c948f8f9ce22ffc0012120008be1f93fe01f03c185a480000c7771e86dc9ed8c22
  | 0, 3 => 0x781b004900003fffffeded8c3afffffffffffffff5fdbfe79fa3ec6063a929630216b6b78786b5dd585a4e1a0ad77400fff6d6c003a
  | 0, 4 => 0xf87e4ed807c073e1f9324000018ffc0024a4ff8129494878794a22e72523e3e7388b9e96cfbffce22ffc0024a4fff14636b7070631dd
  | 0, 5 => 0x781b007f83f0ff50249315fa040000012120008bfffffeded8c3aff7f6ffbe7f8f80018e24240008fffffcd4d528629e96c79fd4e22
  | 0, 6 => 0xc781b206963003fffff25240018ffe523ebefff9f9e96df9fdce228621812524208800fff6d6c01fbfff9c40400004000000121273c5
  | 0, 7 => 0xfffffff7f738ebfffffa5a58c180000036b6fff9ffffff252401d9c639c44c49cf571800080818c00c639c76f6fffdfe1f93ec018038
  | 0, 8 => 0xfd7f6c928817669494878794a22fffffffffff8fbfffff252401d9a52521e1e5288be1f93fe49f03effe523a3a6308b9cf79f9f9ce32
  | 0, 9 => 0xfffffdb5b420e80000000000000f87e4ff84fcff7fffff7d7d4a3affc0024a4ff8131800080818c00ffe5b7ffffff9e9e00010114a00
  | 0, 10 => 0xfd7f6fb1a620ebff00000000000ffff6ffbeffffff50009211fa04ffc0024a4f380318000dadbffe7ffc00202063003e1f93fe01f03c
  | 0, 11 => 0xc639c7272630cbfffffb7b7fe1c0000036b6fff9ffffffff25f03cc63fffb7b630e8e718e363673cdf87e4ff00700e00002401040000
  | 0, 12 => 0xe7bfffb7b630ebf5fdb6c68003ae7a5b7ffff388800000000001c1f87e4ffb6fffffe1f936c0000380781b005b0000be1f93fe01f1fd
  | 0, 13 => 0xa7a521e3ed3f8c0a024018605c1fffffffffffffffffff25240018fffffc9490006318fffeded8c3ae7a5b7ffff3888000009293ffc5
  | 0, 14 => 0x39c628d8c9cf341e06c01fe0fc300000000000003ffffffffffe3e39c420c8c9cf17fffffb7a5fc1c00000121680f8c000005a5a73e7
  | 0, 15 => 0x3ffc949000639e96dffffce220781b005f028080a024010400000781b007f8380bff18eb6b7ffcd0000012120078f18ef7cdcd8c3a
  | 1, 0 => 0x781b007b0300be1f93fe5bf3ffe7a5b7ffff388bf9ff3ffc9fc3ec43947212620cbf5fdbfefbffffc639c7272630cbfffff6d6c003a
  | 1, 1 => 0xfd7f6ff9e7e8fbf90009281fc04a52521e1e528881e06c01fe0fc3fffe4ffa4ffff79ef7dffffce32fffffededff8701e06c01a40c00
  | 1, 2 => 0xfd7ffffdf7e8f800fdb6c68003a0781b006d83f07fffff6d6c003affe5b7ffff388b18ef3c9c98c3affe5b49490000318fff25240018
  | 1, 3 => 0xff7fefffe7f8fbffffffffffe3ec639d7273630cb9e96dffffcfe3ffe5b7b7b63088e710c363673c50039c5252000cbe1f93fe83f5fd
  | 1, 4 => 0xf87e4ff807c0f39e96dffffcfe30181b005f80f0f18e11c8818c30fd7f6ff9e7e8fbfffffb7b7ffdd0781b007f83f0f9cf7979794a32
  | 1, 5 => 0xfd7f6df1e528ebfffffb7b7fe1cfffffffffff8fbff0009293fe04fe7e4ffa07f0f3fffffffffce3ac639c7272630cbfffffeded8c3a
  | 1, 6 => 0xfe7e4c90000063e1f93fe01c038a52531e1f5288a9496c797d4a22c639c6060630400a0248386b5c5fffffffffff8fbff948f8f9ce22
  | 1, 7 => 0xfd7f6c9080006000000000001c10781b007f8380800692000031ddffc00040452800006b705040018f87e4ffa4ffff7ff0009211fa04
  | 1, 8 => 0x39c638d8d9cf37fffffffffce3ae700024247380318e71494908320039c5252000c80a02401840400fffde7efefffdffffffff7dfa3e
  | 1, 9 => 0x2809006181707ffffffffffe3e003ffdb5b000ebf5fdbb631fa1cf87e4e90060063e1f93fed9fe3ec639c7272630c8000004a4a31e7
  | 1, 10 => 0xfffffffffff8fb18840dadbffe7ffffffffffffff9e96dffffce22f87e4ffb6fffff9e96dffffffe70000012120078f18e51c8c98c32
  | 1, 11 => 0xf87e4eda4fff740006c016c0002c639c7272630cb18e7101000010e73fffb7b630ebff0009293ffc5f87e4ffb27f0fbf5fdb7c794a3a
  | 1, 12 => 0xf87e4ff807c0f000fff6d6c003a185a480000c777e1f93fedbfffff87e4ff80700e00000000000000ffe5b7ffff388bf5fdbfc79ca3a
  | 1, 13 => 0x1ade1e1ad7741e06c01fc0e02f87ffffdb7c0fbff948202000005adace1e0ad774e7fff6d6c003aa52501e165288b18e71c9c98c32
  | 1, 14 => 0x12328178e9494878794a22f87e4c9000c77400000000001c1fffffc94900063ff0009293fe04003ffdb5b007eff5fdbfef9fe3e
  | 1, 15 => 0xffe521e1e5288863086060631cdf87e4ff807c0f31ae75c9cd8c32f87e4ff807c0f0e77bf373673ddffffcfff6fffffe1f93a682b5dd
  | 2, 0 => 0x36b6fff9ffffffffffce3a5adade1e1ad77461692000031dd39fffcdcd9cf7400000000031c5c639c7272630cbff0249397ffc5
  | 2, 1 => 0xf87e4df00500e3e1f93fe03f1fdc639c7272630cb9e96dffffce22f87e4db00000e39cf79212000100781b004d80f07e1f936c48003a
  | 2, 2 => 0xff7e4ffa47f8f3ffffffffffe3e39c638d8d9cf37ff0009293ffc500000000000707fffffffffffffffffffffffffffff0009293ce00
  | 2, 3 => 0xa7a5b1e7f5388bf5fdbfe7bfbfff87e4ff807c0f3fffff252400180000004849cf169494878794a2239c0004849cf17e1f93361273dd
  | 2, 4 => 0xa7a5b1e7fd3f8c0000000000000e7a5b7ffff388bfffffb735fa1cf87e4ff807c7f400000008205c1fe7e4e92063063f9fd3fec9fc3e
  | 2, 5 => 0xffffffffb7f0fbfffffffffce3affffffffffffff00e71c9498032001a4800000063fffffffa5fc3cfff9c7272630cbe7f93fe13f3fd
  | 2, 6 => 0x8439c5252420cbfff93fe93fe3cfff9c64e4fff5718e71c9c98c3239c00000000003fffff373673dda53ffdf5f528ebfff79f9f9ce32
  | 2, 7 => 0xc717ffffffffffffffffffff7f738e8e7182361273cdffffffffff38eb9efffffffce3affe5b7fffff89b9e96dffffffe7
  | 2, 8 => 0xfffffffffffffc000000000000039c638d0d10823fffffb5b5ce1801803000d80f04e718e363673cdfffffffffffffffff7dfffffff7
  | 2, 9 => 0x3ffdb5b000ea949ce7c7d4a2afffe4df04528e000ff36d48003afffffffedffff79e96dffffffe7ffffffffffffff18e7149480032
  | 2, 10 => 0x3ffdb5b000ebfffdbb6b3ffdd39c63890900023ffffffffffffffffe4fb20630e3fffffeded8c3a0000020a0ad714e7000121273c5
  | 2, 11 => 0x36b6fff9fffe71dbdbce32c639c72f2ef7df18e71c9c9bdf7000000012000080000c00240000bde521e9edef9c00000000031c5
  | 2, 12 => 0xc639c7272637cfe1f93fe01f03ce7bffc94900063e1ff3ff49f03e00020800000023ffe7159594a32f87e7ff897c0f00a000008205c1
  | 2, 13 => 0xffc0036b6fff9c00000001203c1ffffffffff38ebff0009293ffc50000032326308800000dadbfe26a52523ebefff9ef79ce7c7d4a2a
  | 2, 14 => 0xfff9476b6fffde9494878794a22a53de5e5e528cb9efffffffce3affffffb5b620eb9e9efffffce2a0000000808c717fff7dffffce32
  | 2, 15 => 0xffffffffffffffffffffffffffffffffc94900063fffff6d6c003aa52521e9edef9e94fff25240018fffe4ff847e8f3ffffbfffbffff
  | 3, 0 => 0x3fff93fe81fc3c0000036967e89be1fb7ff05f03ca53ffdf5f528e80018e6c6c002afff9c76f6ff8dbffffffffdfe3e
  | 3, 1 => 0xfffde7efefffdffffff256c001a0000036367388bffffffffffe3effc0024a4fff1400000000001c1fff9c76f6f38cbfffdbfefbffff
  | 3, 2 => 0x3de5a5a000cbfff93fe93ce38c639f727b630cbff0009293ffc5000638d8d9cf37fffdbfe79fa3ea52523e3e7388bffe71dbdbfe36
  | 3, 3 => 0x3ffe71d9d9ce32e7a5b7ffff38880008604040008
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 411 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 411 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 411 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 411 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 102
  | 6 => 1999
  | 7 => 4442
  | 8 => 978
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9676d3f0925d4ca291e78ffb9078faf18cbda6fc8539efe683e0891f813c3e507e2718977dc0e8887d3e46727c1fd0037b798b1a785ee20d76556f0b7532dcd772ed72dd727769b070415a506fa1c1606c7a269a6c693c1d6823398f67d0f7e0636607c45c5f9f7758ea3b7f5805a1bb542815de4cd75e004ba9d3944a8a510347e1c9e34582fb4e43db712542471e39399231e438fb625d38cb595537968037377d550c3767803d361563ac3322aa8b2ecc5c9f2db2861d29204b7d28d7f3c02546a7ce24f4d58f24de996621315a6e1dbe41891d1f07c51a1dc6a81996f8e717c0688a1711b0d1130f0dfd0f02f5350dbe63d20d338b230b64898b08a25f74
  | 5, 1 => 0xf96b10f0f93e7204f5dd4cd2f42cf26af3780edae99e9c9ee8f9ecb7df4d0f54deb60f6edde360ded9577c6dd71373f3d4b79245d3caff50d2b062e5d1159af4cff782f7cc644067c8e8279bc46bb61ec06caa72be314008bc3e23d9ba9abeceb7178831b5401040b3406a71b0f84b59aea03407a9a502dda69b2294a6946bc4a1f9d9389f36a4059b66d2479b2d7c599b278f0298a241be
  | 6, 0 => 0x7fc2a61076383fb0740f164071ee5b706eecf1d06e3c49e06ae971e06951af80662e19b065bdc610655db24061e84630617cea1060b121806052ddd0603f42d05fcea2e05e44b8d05d92eb705ada71c05a32eb60578731d0558271f0548197105458655050136b704adb53e044c5de50446c58204167c590400811c03d7516b03bd8f5103b48edf035a2eed0347bf0f033b7e39033079c30320d5bf031cac0403112e430301f40a02ed76e002e58f2b02999b7b027beffa02446c8602307ac1020befd10207ae4701f700cc01ed2ce501dff2990178602101700806014ef8ac0120154700fd20bf00a0b27c009dbf5b005e80c100598859003609f000204b6f
  | 6, 1 => 0xf03be700eef3c8f0ee50f8e0eccadb00ea050550e989f8c0e4b9e190e08b2710dfe38850de61e570dcdcf9e0dbeada80db36e6d0d8c883d0d8c69c20d8687440d5babb30d5b5e4d0d2a11440d164cff0d0155ae0cf304380cebbba00cc294840caedf080c9149740c87c0740c6858de0c1d13100be954510b480e780b1b8ac50ae94c140ae5767e0acdd7010aa1a23b0a7f7b200a7db2f10a666ed20a5a9dcf0a4a36e40a2d7b450a08822709fa4f0909f044fe09ee5b9c09ea57a709ea489009e3772d09b746fd09a4bc8809905657096c80690955d1b008d7f62e088b9c3708816f3c08398e84082ee0760822e6db081a21480816162108115f4d0804782a
  | 6, 2 => 0x17c8070a17b40bd217ace86d1782dbd4177c24c6176b9f13175a149117406b1f1736d9ea16b7bd071603466915e2e25e15c59bb215b9eb931575fc18153315f21515514f14e77b3614dc8849149a449b144cdc701447a38e142b5cda1429475b1422bef61414f10314100e5913e0ff8913c88b3713c6722c139732d71396ebd41386c1ba13308af913012db612e0c86212da78cc12c7a4d3127e86411274662d12720e311263f20b1203045e11dc8fac115cf10310ff3fa410b74e50109911fc108dfb001066453c103a228b10266b6f101b747e0ff46ee00fece7c20fc6bf800fc642f70fb28dd10fa6735a0f9a1f1c0f7f57400f7af5390f67088f0f4475f8
  | 6, 3 => 0x1ff858981ff1e3f51fde28751fd528dc1fbb13fe1f68bda21f5e1f9b1f5d3da01efeeb2a1eda63d71ea2d27a1e8d52c71e586d1a1e06cafd1df1d91a1dc1a4da1db34e291d80f8701d7c7fe51d62fcac1d4a39ee1d13bce71cf19b091ce4bced1cb356241c9f90461c4214131c2ff5651bf633e11bdf08c51bba43571ba8fd461b92a05c1b79c6c31b3b19ec1b39281c1b15e2d91b04b24a1afd64681ae554351ad12a751aace10f1a9b35b11a97ec0a1a7d72f41a4bcaee19ee930119a4c687197e5ef6195c32831957a9711916829d18e476f218e3de4e18e3578118a221e0189dc3191897ddc918917f941882396018319dc4182be3b618033330180126b8
  | 6, 4 => 0x27ab9f4b27ab8edf27a39a2227a09885279eb24d2792a3eb27913e60277fd5e4272b4f07272567d4271c33d4271061df2703623426cc277826af087626a5046e26974f9b268f39bd26871db625fe2e6a25fa3fed25f551be25e91c8225da50d6258a0daf257932b6254f6332253e0ff1252ad28b2517417b250ca0b624e2357f24c2625e24b11178248274aa24743533242275922402d8e5239d2063231c54f722fbe73922f8f26722f6795022dcd35c22c348372297303a226fc5be2263cebb224f4f822243b2fa22405848223829f6221c5b1b2219373a21fd2f8721f40ce021a84b1b21a44540216dab43215b446c21377717210d258520676db8205f8b89
  | 6, 5 => 0x2f28a87a2f15a1f92eee73662ed496052ecd41412ec8cb912eb322642e9bfc242e9707072e8b01f82e8946602e852e2f2e5afc922e5701362e34207f2e2c669c2df8d6522deacdfe2dea79f82dd08b542daf73222d99c07e2d8a3db72d6ecb4f2d64c8582d5c74332cf5eb502cf408ad2cdfb4ba2cb8e2dc2c9221e72c84f2ec2c827f382c6ef2492c3938542c25fa262bdf030a2bb49ea52ba123312b9a07e52b00ec7e2ac4a3962ab3b9702a9f796c2a8d3c732a68a0fb2a20adc42a095d052a00acc229f9425f2996a85b296c5c4529636f8829620d97295d8773293cf7d12924b07428cafa1028a466f9288899a1286dd15a28407d332827948727c5dd5a
  | 6, 6 => 0x38afb89d389f2eca3899aedb38938049387b52bb386f5a3e382bf0e7381aa4aa37ed541f37c6110237bfdfc537002d3d36f3fab836e6b4ab36ba470a367632913660cb9f364134b4362366d035dd39db35d35d0535b847f635a38766354ac16e35326ee5352f432034d8372634bd92e3348e92e9340e56e633e5ce0d337402f1333c7658333a7aef33347131332a1a8c331d17af32eec14b32c1257a32a2fe00328f4bb1326332c9324f8518324cccef3204226431ec04dc31bf7a59319bf51e319a2cef3173bc373129336930f7aa1230bfadb530a772313077734f30626c77304ad35c30438e4730326ad7302361362fd1274c2fb31fa42f60deb62f5212f4
  | 6, 7 => 0x3fda785c3fd863993fa469c13f7931033f6e978f3f557abf3f2b714f3f29abe03f27a1e03f25fd303f20088d3ec522fb3e8d17183e6100763e5fac583de0be6f3dcc21b53dc951513dbbcc8a3d82de6b3d6089e83d24cca43cf58d303ced6edd3ce2c1c13ce215b03cce219e3cc117773ca9f1eb3ca514453c9d9d8e3c7d678b3c3e7dd23c333b393c161ba73bf499663bea33ee3bd5ac933bcc4b8e3b97b0ca3b7342fb3b6566f73b5314303b52fa6b3b0fb5c53af245df3acbd1773abc37383aadda6c3a841de13a7de5223a5309ac3a37de973a0afe3e3a0a63c839f2cf3b39ec9a3e39e3613c39d36f6a39bf8ce539b3118739a5528e3940fc5038bcdc7b
  | 6, 8 => 0x483fceea4825268d4804a54a47f720c147e202e747e1c9e347cd385b47c30cac47c2b8a647a7ee55478064a1474b8012471e576f46bd5f23468f333a4651c47e45fe515445ec42b745bf172e45b795d34598e07f455fbafb4550fb14451a7cea4503f0ff4495ec4844876b884444e7f4443a8a89441c1b8a441460eb44010cab43f31cc343aebfc643a7ac55437a5aea436fdf8b434f61ec42f7096f42b1465b4283b1dc428103b6422ec1864226a3c441b7338b418f04184183cd8d418260784181fbe1417ae7e74173263f414480e44131d7db4121e2c640d3a2cd40d34a3c40bde6bf40b90f4940b338d340745b4f403f71693fec489e3fe6ea193fe13a3b
  | 6, 9 => 0x50e3694a50da5c0050b7834450a90483509f4dc1509929325091def7508cbf0e5088ef99506ea7c7505c66ad503a6b03501a5c0f4fad67354f5a6fd74f0df7a34ef30acf4ec477954ea8f3604e92b7ce4e8ca6b34e5e19f74e5a38bd4e59eb1b4e4790474e476a104e2ce85d4e223e974e11c2104e0fd7f94ddec60e4dcc17ce4dc98a5c4dbeceee4d78d8134d6cc52c4d35b9f34cc9953f4cc5fa3c4c9970dc4c91dafa4c4a84764bcf77c24b9624334b8f095b4b7a5d6a4b3060ba4b0b17e04aae0d7a4aadd7994a22f75249cba35549875221498580754973225d4968147648ec5bc548e58c7a48d7a10748bad07348b6bd6748b27bdd48893a7a484290cf
  | 6, 10 => 0x59a7d0f0598c4ab95986a99558cb278858bcfd2358bb07d8587da1e5584db3b15814241057f4a66057ee351557ea655657c7aced57c2086857b0ebc95738c896571b125f57090ffe5702894456df73bf56d7aa7556bd1db656a5de235669e23a56452278562c59685601c37a55be970055b7ac0b55994fd1557e24d654aaacd3549d984f54955f8e53c4a74b53bd218c53ba8b4c53b33dc053af4d645375396853573f1f5324ffb5530f3cf35306af2e52de306d52da3c0b52d3092952b9674b52951b29528971bd52650f29525942695253369152352cbc51e678cd51d84832519419aa5191860a518c440e5165c4125142bba15109f17250ff2b4550fbe2dd
  | 6, 11 => 0x6131913e6108626f60fbb54460f8dd7760d5a38260d3876560c081b760a95c2b60a80a8160a1bfe560450afe602e4c14602c5fcb5fde77145fae7b465f68f6235f3c4d2a5f035f0b5ef83f6a5edb2f095de1a7805ddc1ebd5dd952225da183575d4bf4a85d473b9c5d35481d5ce487965ccd4fab5cc492ec5cbe8fd95c6c0d5c5c64fbb55c0700345bf22aa55be7bc2f5bd2abbb5bc2c2b75bbe0fe05b60d24f5b4b64ed5b38c87f5b1e3a365b0addca5aeee9b85ae31dc35adb85965ad68dbd5ac80da45ab019875aa924fb5a989fbd5a82452d5a75721d5a6854995a5c0a245a3398ea5a2cc3f45a28fa335a1567d959f67feb59e3f57659c1bca459b3aca7
  | 6, 12 => 0x69fc64d769a3bffd69904ec9693515d269231ba1691a935468da4fe068c1fa2f6886e42368631d3268333a56682fe45f67ea1ea167d5896267d0b66b67bb5db467ae2a06677ac23e676820696765794466bdb39466b97b00665c0eb16654f7c66606f81565f9a53965f7c3de65dcd6b665bfa74d65989c4f6585f9ae6553f23b653d59ad64fce79764f0602b64eb439a64e5ad0664e40eb964b59159643475be6424ceda640a84c86391ae5e6381d31f635e23ba634627d06327452262facecc62fa6cc462d8cb5d62ba083162afdfb5629f64956285ac29628562b162455a50623ad77f61f41b5e61f12859618c632f617ff86d616ac2cf61542ef0613ac9b1
  | 6, 13 => 0x71d439c771c9948c719a7d5a718e49e471842e627158308a715349d8713786d9710c439970e97dce70b2846f708fe7817080f2af706b1e31705aadb0704175f170311ce37008d5c36fd46fe16f78a8e06f449eba6f0e6d496ef5db166eb644626e9053756e7fce446e7f947b6e566ce16e1bb9616e13b8366df72d036ddcceec6dd0d3526dbceafb6db562e36db3ed886d6870fb6d5776cf6d1b04d16d085de46ceb52476ccd47556cc7d9e46c693c1d6c56b28e6c3fdaaa6bf75fd76bdf4b4a6bdcb9406bd2d1db6bc4329f6b8557b36b4e24f16b2ac9b66b253aa76b14ca4d6af861b16aba7bd46ab364496aa7e22a6a908bca6a8b03dc6a7f67546a6cdb71
  | 6, 14 => 0x7a353b0d7a2752307a222cb17a095e2679ed964e79e5488579dfc15979cfbb6a79bd235a79b065717998894b796887ab794ca21f78feffdd78e5380c788f48f9785f1590785b082d7844fa857830bf1a77c9108a77a8ff0977a411997769665b7764ccab7720ead276fd641376eed6be76dd58f076d2ae0576c0602576b9c8f6768f33007654a203764a84d9762c3e5d75f637a175d457e675ca695375c06f8f7585f4b97583d8ba756756de7544172b7505ca2874d3dbce74c3710f747725a7746ee2e1743af63974297a2b741998e57414c77973ec9f7773e1c27573c2328573b96a42737c81b773706ce4734993477294105e7289d0a0723c6875723ae3ac
  | 6, 15 => 0x816e9521815984de81505a08815026b381424801811da4dd811cd52781191fb9810be0fc80fc4ef980f5fc9980ebe79580e976c380e3233980dbdf5c80c5a2ed80c1283c80b4389e80af7f6380aab909808e31278085455380565904803966d0801f35c6801543b1801384767ffe4cb27fa017a47f447c717f443cc47f3302af7ef826717eb988177eb1637d7e70de987e6350fc7e21ef967e1f7e6e7dcdede77da35fb77d6bfeb87d2e53237d26ff1e7ce152ef7c8807717c810c2f7c7465e17c2cfebf7c1699697bf653c87bf410a07be36d2d7bc5ae287bc43fb97b901b097b62ff4b7b030ac37acd44877a98c0657a6f5a907a676be77a5fe6b27a55eb87
  | 6, 16 => 0x893af65f8900085b88ef6c2988def13f88c4acd088a53e3288964469888a45368888c9e78869544a88263da487e5e25a87c4847f87c33b3587a34c43875d8dfa8755af5187191cef86c17ebc86bf5bc38699144186946032868a24cb867a97a28653351c86364c20860bdd1a85dba12a85d47976858e3e528534d079852246048519a91d84acbde384a742ff848b8c0584337d3a842a3f0783e077ff83ba4f498396c01c8390ac288373aa1f8362611f83460f27833058478325521482fa8c1682f225d882ddbc4b82be7ae082b9997c82b7955682a2e7db8277192482723ee082427e60823edf53823172d881f6dc1081e111c081c7315a81beffd98183f78b
  | 6, 17 => 0x919631ea917fe76f917110c99128101f90f92980907b8344902d5b0c901e6a368ff423138fa6d0d78f9c96998f7963088f6bc2988f65da888f659e098f35e3838f346e288f1475508f11d0fe8f0ea2a78ee9c69a8edd14538ecf33c48ebe68528e953daa8e7e1c368e70d2208e3908fc8e3247668e2b32378e15b8678e12a7278dfe79d68d2daeb68d2a1b628d1a95c58cb8c27c8c988ca58c95ff338c9370cc8c8d8ad48c848aed8c810a2e8c809c4e8c57cfe48c4daf868c4ca8018c0b847c8b9a44b08b8de4ab8b5047138b1cc7a28aa457928aa13e2d8a7a9db88a62990a8a54c7d28a34f76c8a11f7ae89e4b9a889ae1fa7898c4de0897219b58968e63a
  | 6, 18 => 0x9b35c5219b256ec29b18378a9af9055f9af18e7a9a8eeaeb9a6e8f4a9a6558e29a33f4ec99f8de6899d2048499bb5e8f99b00c5c990c531798e4b8dd98bda72198a4b99c9833b312981903259814a4b498012a6c979b9e949788703b975a6e59973c59bd971002f096fc981196e7d77e96890906967588099669206d9645c252963b182596053d6d95c9546a95bdb7e295a41f4c954dce1f951eee9b94e7b02b94d5253694a2c0ca9421f3f49405793f93fb2d6993f3387a93e83a9f93e6e54393c765bc93aab2b093a4b7de9391693f936a0d269331954e93193ded92f9ae4292e9288f92d2584a92a33050926453029258c408922ef34d9208fdc891fc49ca
  | 6, 19 => 0xa29af7b3a2928232a28fa6e1a28d3b7fa26543fea2643314a24d3e86a1f2d82ea1ede7eea1de1b1ba1bb6089a174118da126f679a1203fb3a10fbf7aa10ef750a1045cc5a0f6de5ea0f6bc32a0de86afa0d7918aa0a9de57a07bc566a07515f8a034e86d9fa6bf909f9fff0e9f50c1939f117fd59ebc7b8a9eb63d339e9f7e499e7b20bc9e7109859e41297f9e0b50bc9e00210d9de1da919dda28589dca5ceb9db811019d8a41559d8326099d6f6ec19d46f8579d24fef49d1874c29ce5677c9cd8cde89cd7f8729c94c4e19c8897909c77d4c59c4a7d8e9c2da7469c2300fc9be4b17a9be46fd29bc246d79b98b1a59b88dbb69b61d1599b557a699b45da01
  | 6, 20 => 0xaa8b22c8aa6b9306aa529c60aa3c941aaa3564d4aa037ae2a995705ea990a89fa96993e6a95d00a1a919135da91749faa9144644a8fc3611a8a1335da85d3e36a82ef85ea7ec990da7e64a35a7a70f31a77b68eba729f538a713104ea6fc3384a6f236b7a6c6699fa691012aa688109fa6768364a66baf7aa65948dca641e8a0a6363efea5c1ad00a59e3740a561f49ca5607d3fa55a50c0a5288388a51431d7a4e8ec10a4d82c51a4d36ceca498fa00a491deb4a48c1c24a47b5959a46b4488a44c50eda4406bfaa41a9adba409ce84a3ad53cda3934aa5a38c92c7a35cda5ba3418d64a31650a4a30fc94ba2fe5d12a2e9779aa2b8b0aba2b342f0a2b12677
  | 6, 21 => 0xb3fe331cb3d88913b3b54960b3aa4332b371f52cb3439a7eb32c74f2b31409b3b3096afcb2f6302eb2d68814b2bcc0f1b2a22d6db29e39cab22a9c77b1ed6638b1d0083db1687c06b1574064b1148f73b109e6deb0accc9cb067f91bb0677d1db03ee8f2b03177eeafc37f57af4e6fadaf0deac8af02f805aecbdfe5ae9485beae7a07f8ae6d575aae6211a5ae35cab1ae1f5e05ae0e0b74adf7ea0aade9db15ade423b9adb731a7ad8e966cad8439d5ad7f9f7ead6cd423ad635363acfdc8c7acf145b3ac420587ac2cc378ac269518ac251fbdabe96a0fabd4d2bbab99d814ab95b415ab6e7098ab5b0998ab4015eaaae6eeadaaa405fdaa9cf560aa9b44fa
  | 6, 22 => 0xbcba253cbc90b0a3bc7fc01dbc37df2fbc34d55bbc321ea8bc0fb82ebc0e4867bbf373f5bbccde65bbb9d3d2bbac305fbb992068bb86fe26bb7baa34bb390de7bb164111bb10a8aebacfc4b8bacf1d0cbacdcc32ba759fcaba5a4a97ba22d3edb9ef37f4b9919d68b966479fb9483c00b8dec0e8b8cd9329b88aac22b88422cbb864fe22b840ed9fb82d9f95b823481eb810243bb7d9e024b7c703ebb7962072b78c0014b781fea3b7703212b749d50ab6bb48d5b6a6a8dcb692d7a4b6705d8eb6136200b5e1a8aeb5de2cc4b5da9890b5cd529ab5b18193b53c49b0b5399280b5164fcfb50e03cfb4e6207bb4bf289ab445c3f3b4458a1bb4319a63b40c339a
  | 6, 23 => 0xc37aa42ec33f8a11c33f7afac32bd9c5c3015f32c2ef1902c2d474bfc2d2a1a0c2caec3dc2c0571dc29955fac26334f3c25e5e0ec251fac9c21cf39fc217a913c1c05319c18412e0c1438dfbc1397415c1341edac1141a10c0e8a770c0e87cc9c0920075c08e30b6c0770feac06c818ac01a274ec01375c4c00a5228c002e6b8bfea19b4bfc58ebabfc27170bfb81405bfb5eb9abf958d1abf8eb4d8bf883365bf80a1adbf7f5b24bf625b31bf2942c9bf2535d1bf0cd019bf0a634dbeff635cbef60184bebe540dbeb9ed55be8379a9be749a41be6d2255be0d5171bde89ff2bde574c1bd3e733cbd208e8cbd119d12bd118863bd0e2559bcff3c63bcd131e9
  | 6, 24 => 0xcc72c7f8cc644067cc5411dbcc36d0b2cc350cc0cc1cd73dcbe70a9ccbdf9e0fcbd904afcbbf3b72cb9e1579cb6380c0cb5ce5f8cb22681ccb170256cafebd09cad7f953cac0d3c7cab3d7e1ca9aeb8aca895cd9ca66c3f9ca535851ca420111ca3a9270c9e1c2fac9dffe42c9893235c96d19adc963bd24c92cb324c91612c3c91589c7c909e20cc8c30ac8c8858aa1c87a947ec7fc6ccdc7cef2d8c78bb7f9c757de2cc714adb9c6ecb9a1c61d2f5ec6139d37c5fed3c6c5fd5e6bc5cd3b79c5b8ecd4c5ae3553c5813d7fc5470c79c5405d43c50adc94c502c0f7c4f55556c4e6d6e9c4ca4c04c4c98b73c47ab66dc44e2d4dc4334c1ec423096bc3acac36
  | 6, 25 => 0xd4d440ffd4cef92dd4bce187d4bc6a48d45296d2d3a19a0dd3758153d3315ec6d2a224bdd272e072d22b0b99d2192c4dd209fe9fd1c79538d1adce0fd1accbaad178f82ed17399fcd169122dd15b5376d159f698d1402397d118d196d0fb6824d0e9f9b0d0bcf8fbd09a93b8d061f1fed03d85a0d0189ab7cfcc2ab5cfacf948cf994254cf9142a8cf5b62c0cf3814c8cf3512ccceea2c18cee56c91ced4c89bceca1aafcec8ea19ce8f36dcce772967ce67c1dbce565345ce4e19d9ce3dacd3ce3cada0ce20b3f2ce1dc8c9ce12a4a5cdef7705cdda4c19cdbb4b9dcdabe0dbcd830333cd3d46f7cd2f9a87cd14e0f5ccb32538cc915febcc7cb4c1cc75070b
  | 6, 26 => 0xdd4d4ba9dd3d7e5cdd09ecabdcd02a35dccb4cc0dc742200dc715342dc688578dc530cc6dc26b9d5dc0577d6dbe06c38dbdd221adba9e947db4c57d6db2c04c2db2854a7db0e6c9adaf4aad4daeb004edae14307dae0771bdadba720dac1edd0daa55068daa21fa1da8439feda558046da30efabda1cb0e1d9e51cf5d9bab181d9a47bd8d96a2915d8f58235d8d7a20ad8d64de3d87a62d7d85e13a1d849406ad8468ad2d83bcf6bd82f9641d7ebbe48d7e28531d7dba9f3d7c70168d7a6c28bd72b6707d6cd9f43d6c95db9d6b917bfd6a197add69f37cad666a11bd5d67159d5bed031d5b44c55d5910ca2d5906e45d57ac271d55cd284d5186589d4f557a7
  | 6, 27 => 0xe3f5a57ce3e26edde3e0a6aee3d70c28e3cf2613e3c98122e3c2d7dee3c27359e3a08676e39955eee3839b7ee382daabe3773e23e35e538be3311f07e2c644e2e2c27938e2c117ece2a1366ce24836b6e21a3b07e1a0f5b8e18faf8ee16cf640e16438f1e130a7ebe11d910ae0f78b6de0db269ee0d67633e0b33483e0a3abfee091910fe07a9a3ee0608b87e050f7b3e0408664dfef4345dfe04b27dfaafb86df9d165bdf9988c8df598883df3a5626df3a5559df1c4d41df169f72df09672adf0422f5deddbc76ded907b9deb00b0edea61aa2de8fc940de6c73e5de648a05de554e59de3480bcde290c57ddb72328dd9d18d2dd82b20add71a4dadd580b4f
  | 6, 28 => 0xef288f6fef23d1b4ee807901ee297679ee12c54dede1a710edde2a89eda12feced85285fed2bd102ed29d796ed12d62fed0f2146ecfc0068ec0b4ad5ebe74499ebc3812aeb9cda82eb12abfaeaff0bc0eace4efdea9c1becea4833b4ea277e6fea11b0e7ea1058e3ea0ba8f6e9e537cae9bc24cae98455f0e95bf40de93a5caae93807dde9153832e8fd41dfe8d7f4e2e8d423aee8732dd5e872ec00e864101be7fb49e7e7f80ed3e7bb418be75d0d17e748fedbe730e95ee721aab2e707d935e6ef03d2e6de30fde6b9fac2e65dcb42e65be772e646ba5ce5cd047de59798c5e55a38fee542f83be5218b8fe4d6fbb7e4b0ca7ee47f20c0e4314158e42ea9a0
  | 6, 29 => 0xf72c971cf71af2def70e8270f70c4724f700fbf5f6dc6607f69dc5fff69881caf6612e9cf65866f5f655f904f653481df64991f0f62b4b74f61649e1f5ff2455f5f600baf5e23b1df5c99623f5b00685f59a0c93f55cb6a8f4d13dc0f4d03737f4a2b7a0f496da0ff3d68929f3baac7ef39c1349f3878204f37f076ef379f725f35ad716f357bd81f35752b0f33ba082f2ef06f9f2962ebaf286f946f276ac1af206411af1bfa95ef1b74c4bf1aac165f198b4fbf18935c8f0dc0339f09469dff0701955f06aacb8f05c0f0cf0492d22f02d3571efff06f5effc56baefbe2d73efbb3467efb8b958ef8d05f3ef799bc9ef7947c3ef39eea2ef346df2ef29d89c
  | 6, 30 => 0xfe5ea468fe5857cdfe4d1684fe40ee08fe36cdaafe2195f3fe1affcffdf9659afdf66f8efdf4a2a0fdd944f0fd76da79fd484f2dfd3da53afd13a9aefd03f230fcec1e9dfce5cc76fcdc1811fcb87d9bfcb3b741fc6d7bb9fc37fb41fc0ae813fbe74aa3fbd7fb70fbd3ccd7fbc3b6e6fbb1704bfbafc72cfb9d07a5fb9cbf42fb9c2c24fb8694d5fb3b3221fab41046fab37660faaeb4e1fa99b34efa5da1aafa4baa46fa287ca6fa263e65f9f8a53af9d2b9f3f9c70b72f99c398ff97145d3f8f99c2bf8f6a518f8d3f43df8bbcfeef8a879e7f8a6361ef87d7e56f7f85fb9f7baa1d9f7a8832bf78de7faf75d89f6f75720f9f756f1f9f74c3ba7f7317530
  | 6, 31 => 0xfff8ae24ffdb8c59ffb73292ff7d737eff6228feff144998ff143597ff0fcbb8feef57b3feec4facfedfea9bfe77a72ffe718f8cfe69ba72fe609339
  | 7, 0 => 0x342ee7a0335143e0331cac60320d5bf031a841f031029e102fbbdeb02e5c78002dfa2f102d3625402d338cd02a7b098028e484802824c7b0263fddc025a06d302463e47023e56a5023de7c80235e701021d0a60021215c6020eb2de020343d901f8211e01f45df301e9ecaa01dfe0b301d838ff01c8ad2701bf50c301be086c01b8a8df01b6670001ad321501a5002c019f51af019520ef018e690b018c16470185e19d017ddc74016d7b8201608235015f401001417d71012d94cb0129179e01271ba70104396600fe21ef00fb7f9100bcc88900ac236c009978f5003ab813002f48270025265100242408001c45a1001528ba0012918d0010041b00082dbe
  | 7, 1 => 0x6c2ea0306abcf800694c23506858b010683e8ed0682030e0675b1230674bcee06487f4b063f83090635ec290620bd3c05eb878605e0f05005dba0bf05d2cb9505d05fe505c6c8a205bf9f1b05b8ad5a05ab6a77059202ed058ca52a056ee26d056af0ba05545054054aed610544cdf60540afd1053850ae0533fba60524aa2c050cdc2204defdab04ddb57304d700c304d4175504d064d104c05c3504bfe65604b7811a049fe5830499b2c1047e8d1504715e16046f3483046cf47e046b341a0451cc9a04473e9b043c1e4f0414a8770406a80e03faeced03e788be03e5350003e0152903d29a2e03afd08103ad58cf03a7026c039a82b7037430a90354cea9
  | 7, 2 => 0xa01adfb09dbbd9309d69a7109ca1cde09baeccb09bad19109a19942097f4255097df190096563b009646595095806c9095537f9094a91aa093426e009309eed091e2434090b2c3008dc447b08cb9ce108cacfa108c4ca8c08c04d1d08bba70d08b89cc708ac8c4208a59c0c089e0e830895d519088b9c3708826e6c087d45640873b60008483d39083a96f108359101082d6e130828fed708198c99080df7c008028ac807cf1f6707cf1bbc07c6446507b67af807b566a607a1618d07983db6078c515207852a5a077a6c3707493bb1073e6337073325e0072330e4072164de071ebcc6070b6e2706f5b25c06f004d706e4120e06da0c8306d1977a06d133fa
  | 7, 3 => 0xde1f81f0dccdd400dbcfb760db8a9780db6ae630daeef0b0d8687440d6a41550d52fdb80d4c96070d4180e80d37803a0d3734df0d0bf7290cec27ca0cd3e9650c932bb30c86f98b0c809ee40c76b2fc0c5be1980c5058ad0c2d1daa0c26e5a30c0600430bee4add0bd00f4f0bb355150bb25d320ba8a9e60ba2b5cf0b79ecc50b66943c0b5e54bb0b578d860b2d9dd90b236e970b2284d00b19df0c0b189f910b0d46330b05ba070afaed940af1588d0ad79ab60accc2510acc9fe20abd41fb0aa4f3ca0aa0e59a0a8ec6ec0a75aa570a61674a0a5db90d0a5a9dcf0a4b0a760a49c2db0a3a77c00a2c0fb60a2632930a200d4a0a1c88f40a0eeb570a08a2a6
  | 7, 4 => 0x118773b511848b151183b7ed1182c6e91163cf0c1158bc8d1157f08911514c7711461e94113c00b6112ec5f51121a8c810c9a57610c7913810a850b9109959ad108cbea210873aff107fb85f107e292e10716baa104dd56b103e1b851039159510309c28101cf3100fe704c20fe3bfab0fe10b760fd4c59b0fcc143d0fb9a7030fb89c5c0fa7a9490f9f8c4e0f88aeee0f80cf0d0f7df0cb0f7d0cdf0f5e8c8c0f4449ac0f2e5edc0f27162b0f232de10ef631ff0ef2837c0eeac9300ed51c0e0ed4fd100ed4b88e0ec19ac20e876d810e7e84800e6bfd880e61175a0e499dbe0e4719060e41de8b0e3c2cda0e2849a40e22363c0e00d3cc0dfa82c30def0c1a
  | 7, 5 => 0x152d86e3152cf2d1152b3c71150c5897150a493d14e96c3f14c25be714b7efae14b7c4bd14b3ce6e14afea85149a4ea1149a449b148065f6147be17a14445611143930801425a526140ddc32140984d713fda56313ec0a3313e81e5613c55acc13c54b9e13b639f413b13c8e13ac2e7a13a9a34c138eec7e138bc72e1383ce79136abd3a136786d4135963051357233a134dc8041345c7c51332ca01132e5ae6130de11f12ed65f812ecb76412e4a74a12e220cf128b84bd1288b0461280b1f6126b942f1231c29f122c8caa1229b7271227f09d122391de1218d9d31205328f1204560911f546a611c9fc5911c99da211b721ba11a51dd61194d57e11891bee
  | 7, 6 => 0x182077a41806210c17f7ae1017f55e4117ebe64817c8070a17c2485d17bee38a17bd685317bc20f017ab2ddd17a485a017970b631783d36c1783a818177eed29177971301770be481769b970176844eb176707ad175242cc1747ce401740cf13172babbb172a701e1714a0de1711194c17071967170706f51702826616ed45d516e93f8616e540ac16e4f06916e046f716c7550716c4ecbb16b820b616a9bf7016a0d74d169ad4dc16960bb916890971168319a41682538b1674e95d167019811656f99b1650371a1635ced6161ce565161b6076161ad83315d61f6415befc2915b7d54b15b46e78159e41e51585b988157fbb2e156f2722156233bb15613a26
  | 7, 7 => 0x1c166f5f1c1160c61c0377111c02e4e51beea97f1bd07d241bb8628c1ba9074c1ba8fd461b9b06e31b96e8611b8f4bc21b7bcb871b77905d1b5aa7ce1b47721f1b31df7a1b2d95681b032e931b02258a1b01564c1ae4f2fc1adb9ef91ad413771ad3b1b61acb72991ac7fe1e1ac542801aa455cb1a9a638c1a939d131a8dde0a1a67ed6b1a59c9bc1a51bd241a2ecfee1a28899f1a08788319d6e25419b45c2419ad5c3819880fa91978807019728323196c97d4195e4838194a9f6819324a891929eff61915a6ab18f4e10a18ce4dd118b98c2018a28870189f3ab3189eabce1882c7a11862f0f81859920d184e84e3184d71d41844b0bd182ce2ea1826d6a6
  | 7, 8 => 0x1fcef5c61fcadddc1fc9c1221fc35d531fc1b3651fb2e6a61faaba601fa9b9161f90ec081f8d8b901f6b8e561f609dec1f5033921f4ed7a31f3cc9951f2f304f1f2b4afe1f296a971f1d1a3c1f0666bb1ecad99b1ec8714f1ebc9cbe1eb1f0a11eb180c41ea6c9741e9a33da1e85d81f1e739e151e6d8bf11e56cbc31e0058df1dec902c1dda717e1dd645d51dc7c5df1db7b0c81daf8ff81daa88951da1c6791d9fe8291d64beba1d3526381d1ff9bc1d1a31a91d0839f91cfe81b51cd705891cd264771caa182c1ca1fc5c1c9476741c9436e11c9385c61c933acc1c92106b1c7f660e1c7e859f1c6ef0421c59b8491c54452b1c35b3981c27ef0d1c169553
  | 7, 9 => 0x23dff6a623bebf2123a2ef8c239a2b902399309c23777eea2371f15e2363757d2353b7d12343251b233614b023304577232fdfb72328989d2304dae022f4630822eebb1f22e36ade22cd2fd522c74fde22a6906622a39c5a228b5c7e2287efb02274620d224f4f8222272e9b222383cc2212a5e5220e8aa621f40ce021e938f621d6d25821d3fb2b21cdfa68218a64562185dc3721701c6821677a51216592fb2161cccc214d3e85213fe88e213b8299212bd5322125b167212239f42112506520c54d0f20bd10b420b6d82820a26f7b208cb324207c3c6c206d00e3205e88a12051b98a204cfb9c20306f5c202d96911ff8840e1fef25801fe9942c1fd5f094
  | 7, 10 => 0x27a28a2927a10094279971a12794709c27872db92748f334273fec702726dd472714abfd26ebfa1426de0b2926d06c1026c8b5c626c7434a26c65b7f26bd9f6626bbad5026b6092926b3fac626ada6e0268fbc5f26893acd26385dd6263823422608ac4425f87f7325f197ff25ebd67325c57f8825c5372925c4c875259918d0257d279f257200952569854e25613c15255eccaf255eaa50255e76eb2555a049254cae01254384522534ac362510bf5f250869ae24f897d824f7543824da8a1d24d5ba0324cb8b5524c4815c24bc32c924a4de90249ba4b624879a1a246d80c3244ffd9d243ddeef242c1bf22422aaa3241a19e723efb98523e818dd23e4b782
  | 7, 11 => 0x2aff1c0f2afbe5a92ae9f80c2ae781b92ae3339f2aca669f2abc5ba82a9ff2af2a8b74442a8116392a7f6c962a71985b2a6a8d172a5f79ad2a3e98622a24bd872a18d0022a003bd329f45a9a29e3d32f29d6088929d03e9329c42b6f29b7a5ed29afe01a2991e5b1298caa25297400f8296764912959a0af295682c6294c0a52293af7802935e7462920d6ee28f2921028e0de6528e07b2128cc0ea028c5433128adde4d28acf73c28a5bcb4289b7f93289b6973289ae8a1289037b82885da4d287632fc2874461f28708577286739e72853d837283bdc1f282e0aca281da14c2808992627f3768b27f3380327f2fc1927e6ffda27d27a5a27c003a927bf8f03
  | 7, 12 => 0x2e4f101d2e46958b2e400bc22e3c28f22e2cb24b2e2a0a442e2364a82e1d68462e1add622e19b6e22e170da32e11824d2dfd8d012df4cbec2df2199a2dd5e4112db8ca292da2fbfc2d958b512d8f1ae12d81e1fa2d6ecb4f2d6782ad2d4ca52a2d48cd4d2d45d8fa2d2b746f2d1e106a2cfda1512cec799c2ceb381e2ce182462cdc123b2cd48a3e2cc710002cb8b7652ca863242ca409f32c9474892c93efd32c9221e72c7787d32c7093882c684dc82c60eef42c54c7862c4b8fd22c13df762c06c5122bef46752bed54a52be357312bdf030a2bc026802baf016a2b8991172b6d142c2b6cd6e72b67fde22b51be502b4108d32b33ca0b2b3290202b08aee7
  | 7, 13 => 0x3217679231fd8e6531f3ad7631df635831da1a7e31d9335b31c427d731c32ec331bdaf9d31b52cbf31956a45318e383a31810abe316ea18b316e3c87315f0dca311656bb3102705630f8419330f1220030dac11430da716d30d2b86230c9794130c5a98230b5147d30a9414830a10f1c309c69a1308b8d4b308ad23b307c5741306461c7303b15ee302f8f99302c87ea30201ad02ff39f242ff0c8502fd90f922fcef3112faa7f832f9ebac62f953ec82f903c322f89bd162f7fcc8d2f7e31ac2f76da822f6d78dd2f56ff032f40034a2f2f037c2f27ccae2f244e602f114bbe2f00e7672ef501342eed69452ee6a1a12ee11b4d2ea605a32e69e7812e55d47d
  | 7, 14 => 0x35628c48355cf2863554693e354c0f9d35389f973532e67c352f04e93509393734ea9d8534c730bd34bd92e334b3dda734b1b4a734aeaf2434a3b43e3497f91d3491b997348ee9a3346473883457b94234440624343a2d1a340c055d3408359e33f8bf9833f8b6f933f5467333e033d933dcc8ea33d9204b33be2ffb33b8069c33b3dc6c33b2c29e33addc9633ac4949338d14a9337098c033641e9c335987b83357dd2733513a6033473dcf3342c8b8333c7658332ff08233102a5c32f9907632f614c332f5b1f632db07dd32d087a432c69f3432c2068732ac8e81327eb4c2327951d13276ea7c326f6bb332681bf4325fde3232549f893247800a323ebd33
  | 7, 15 => 0x38c12eb938c1116138a48b9f389ce3993899b8e13897499a3893beba3889bf7238879a07387cf532387cc5df38773ab038769a90386dc6753865c14c3834026d382d8f77382685c938168c59380acf4537f723b837ba5ddd37b2cada37a2947b377c2439376a4f69371be021370c89a9370a73e83705812c36fc687836f8386a36d40a5d368a3982368893b636872e2236831daa36817d76367e8cd6366e0ebb366d6c153668da8b3661bf25364ca6883648c2b73620a030360f1ba73601d83035e011cf35dd39db35d968a535d7765e35cc150935bab5a635b7831a35ac22d835a81d1e359ae37e35907712358f846f35895b043585668e356bcbd33564cd08
  | 7, 16 => 0x3cdd86b93cc117773cb7623b3ca233863c9f08733c8fccec3c83af333c7eb0e93c771e663c5fea2a3c05e1c63bfbc27a3bf499663bdf9bf93bdd30063bd23dc43bc1b48f3bbb8b303ba453603b9ff1063b9f59253b901f663b8c25f93b6671ed3b62a3043b22fa393b1fa0fa3b16298f3b1437703b05bce13b050e923b02a7df3af999573aca73853ac91be63ac456db3aa5bf973aa0418d3a9cdd1a3a9bcd543a8927f03a8916763a7a6f103a720e8b3a6d9d903a6bda603a6372fa3a57ddc13a1fbb533a1afdc03a12eddc3a046aa139eca8dd39e7410f39ad638a3977cb6c395f96ae3955a8f7393fefff391f6c3e38fd771338f9f1d038e99df938d7a321
  | 7, 17 => 0x403aa2ec403004734027bccd40250fd4400633023fed7e433fe11e263fb0d59a3f9fabee3f8bd5363f8b2cfe3f68c2f93f610f843f5b35893f5640f53f47c0483f36e8fe3f12e7d53efbbcfe3ef2c9303ef1fe203eecfcd43eca17bc3eadf8b13e9bf4f73e9204e53e8c184a3e69e9703e5e03e83e5925293e51fe3b3e41d5433e4191e33e2e4c473e2a98cc3e2548743e2424c43e22f7d83e1439d73e118dd93e098a5f3e066e433defb9ad3de6cc3b3de456ad3de0be6f3dccbcab3dc8296e3dc651123dbce0d53da835363da547b63d82fb2c3d73bda23d6e98473d6b71c53d67a2063d5edcee3d4d45463d43831d3d1bf2473d1bc8603cfa499c3ced64dd
  | 7, 18 => 0x441fad5c4407c96a4404930443f9671443e9f3ef43dc1dad43db200343c7363a43bcd98743b8204c43a3759a4389c394437f917b4347ad1e4340b35a433fa33f432efcf8432c864e432629ee4308932642f2ba7842d567a842b870d042b7c1be429bb6704287a39c4266f78e4253ddd4424d62df423d725a4222f01b421e5fa141ff453e41f4fcb941c3487d419ab8da4197cdb1418bb65441852a5f418491fc4183d824417c5d42417ae7e74177f9114173da3e41588a444157c9e4414b87a34109df9d40fb618840f9245d40e6327b40db27b540c495f540bd4a3540ba3bb340b74bdf40b04b7940ac8d6940811af0407a1f2440765b4d406589964058957e
  | 7, 19 => 0x4879a973484a6667484042f4483be7674830af33481bdd5b480d16eb4804f0f947ef23c547e5621747d40c8447c65c0e47c2970047bc69ea47b5fc0247ae2d7e4799f950479295b9478f50af477912bf47605694473bc88d472615a1471b9ef5471241884702e8f446f3f1d646da15bd46d9577146cd9c5046b676c446b17d45468b2a3e46517aa84646e00c462698db4605170145f648fd45eb319d45ab88c445a22c60459ded53457ce10245701e224566e4914566213445661be64561370c4559b20f4557a95545516817453f38bf452bb7f645256a4c451526ee44e3171544b0da5c44b0b53e44aae8624488eff6446df41a44462f214433319844327f68
  | 7, 20 => 0x4cc5fa3c4cc021bd4cae6cf64c9d082d4c74d9df4c50a0f34c36b62c4c2e2dab4c18d7b74bf9ce034bd2582b4b9779ef4b60c5b44b5eca594b5a26174b592c874b550f714b4480574b2460544b0e98b34b0d46544b0715a24afec9fb4aee95694ae86f204ae809a44ad286cc4acc8af24acbdc1e4ac781234ab175a44aacdde34aac3dc34a97a0934a8e4a264a6286a24a4cd7ba4a4cbebc4a47a42b4a2f652e4a1749a94a04c69849f8341a49f1948249d9a00e49d837ae49a40bac499b5245498aeb90496451b7495d70bd494860864938d519492e513d490ec1af490b118a4904d46948eaf00048e1bced48be36e948a30f4848926a71488b4d574887d501
  | 7, 21 => 0x50a3ddb8509f8ca3508168075080fe32507755935072fcc450531f885047ce89500d7a315008758d50039fe04fddd8694fbcef414fb750c94f961a4d4f91fc8c4f87c10a4f859a0a4f7e14354f722f204f6fc6d44f6674a34f47ef4c4f441adf4f26c42a4f1368704f06e9054efc310b4ee29ddf4eb05c614eb014614eabf50f4ea9de8a4e8393474e5aaf8b4e54bcf84e491bfe4e40162e4e3c11704e393e2c4e2ff7f04e1ca4aa4e1a47d64e10be834df6d1214df6470a4defa2b84def43ed4dc1872e4da171e74d97cfe44d96b5c94d8bf2394d7df7ce4d5415874d4246854d3a18534d2f3c8a4d20604a4d1a63024d194e6b4d0e53624cfebf194ce69ba9
  | 7, 22 => 0x5450ff30542a9fec54148b1a540efd8e53f8e5f453dc75bd53d320e053c5cb6353ba8b4c53ac306553aba0db53a281e9539e2506538ed0be535d66b75359b3fb53561912532868ae532862f053272c7c5325006e5315d0825310cae8530dd6955301942652f409fd52f219fd52d7114752cefd6152bc8da352b46d8b52afc25752996d6752984181528855a85270ec6c526f455b52687ed7525ccee8525660295250435052481f3752368d01522d31bc5207e1f652029f2b51e678cd51da19ef51cea8ce5185f6b551750ba6516ca5ba51529dc45144eb7451416f4f513f899f51004d2d50fcb6f250f4e59f50c813be50c1bb7d50b7834450af841c50a7d0d1
  | 7, 23 => 0x57ce496857b9a52557ace74657a5f3085789f01b578258d0575efb43575aab965735f67a57359e81571af9ba5713889f57106ce856fb2fd856f3747f56e255e956d8587356d56a0656cabbf056ae68fc569fd4f8569e151f569515865685c9dd5669e23a56590b95563d6c9d563a36375638135156337c845618d88a55f8209255f262bd55eaa36555e3586255d43d0555ca845455bf66c755adcb8f55ad9b265593c9de55784b9c55689785555e780a555672e1553eb09b5539a68b552b4f0e5511610f55073dee550243ad54fedf2f54f8641d54ed09cd54daeb1f54d197f454c16f6c548fcd22548e179a548cc5b55477e0bf5466d4b054617bf954552b86
  | 7, 24 => 0x5aeb2e685ad7cc6a5ad711ff5aca5d735ab8a9c85aaf2caa5a9cf1fb5a96d7c95a7d937a5a715b805a61379f5a5fdbb45a3cffa55a2cc3f45a26aa0e5a1b567d5a18df405a14acbd5a0603555a020c0c59e3c8af59d9b65859d88ff459d36fc359cb464e59a0884e598bc6385977c606597460c8595f3581595e5a7559544cc1594ab1c2594545ac5943b16559378d3d5936a6f25917dafc590015a158f9f4ac58f7d5b558ec85ee58e3a88858dd2e8f58d6963f58c2ef5958bd1c3158bcfd2358b5a95e58ae9f1958acce9758ac94e15890443358871ddb58612ef1584646e3583f9659583bc621582e833e58224c15580aba2257db40a857d4eb2a57d412c6
  | 7, 25 => 0x5e6d15f35e6b51f15e4e7aea5e2b0c335e1f89135e0044cb5df835fb5df3faaf5de69a595de6174d5dcc475b5db7a25f5db46fad5dadfbca5d9f04085d97f1e35d8cf9d55d763cfa5d4b27ea5d48b03d5d470a605d44ea225d42352f5d317bad5d29ccf85d1815015d05a0265d017f515cf0c0825cea7fbc5cc7a5405cb20cc55cafb8405caba7035c99dfdd5c90af7e5c4850ef5c47f1045c4617e25c4539315c3394dc5c2c90b25bde15035bcd8fcd5bc6de3d5bb9c0fe5bac59a45b8e44f75b8b47325b799ad45b791fcb5b7034a45b62bd445b60eb4b5b4c7f215b212d615b18ede05b1760205b11e29c5b0dcb595b06cf325af33ad65aefb7d45aef23a7
  | 7, 26 => 0x6245d479623cbfca623567bb622d0e0961f7222a61f71a1261e4b65861d9161e61c88a1061c3c40361c260a561a59074619b70616184e8be616dfee36157d155615159d761204c1e610788a561069c5760fdff7e60e6e5d160e5b79460dd91ac60d99d8460d6c19560d269d360ce7e4960c081b760a2f9d2609ef8cc609ba71060995c9c608a602b605ea91860548533603fd012603207d2602ebcf16016a8c95fe6e2375fe54eea5fdec53c5fb15d3d5fae57ee5faaa4325f83829a5f6c6cfc5f6459b65f48864b5f3975ba5f16df6a5f13a1b05f105a035f0fe0325f00935f5eef7e535ecddbf15ebc28465ebaaa545eb798db5e88f3ec5e7b8a525e7afffb
  | 7, 27 => 0x667cc29c667312616671fa7166704cbc66621f5f6661adab6658320f664a2e4d664606fd662cbc136625159d6608c41365e93dc065dd7ad365da3c0165ce65e665cb200b65b9e4e5659ce0e7657bce9e65706683656b230a655e0be16539ae46650bc90d64ce772864c2c51364ba9d1364b7656c64ab096464a6aa8e649f79ed649434126483cd4064762c7b6453c4ab64499c766438425e63d45e7463a5592a63a3550a639d7a816395382d636d93d4636a64c263303bd6632afeaa6326e6f9631c7274630a53c66304065162f642ee62ddcc1362cc084362c46bf962bc2e5c62b1239c62ae72da62a89ff7629e55bc628c736e628562b1627d29de62670b9e
  | 7, 28 => 0x6a38ec4f6a1cb47d6a0993c569f45ddb69de091c69c1909169be6e3d69a77bb769904ec9698f8f7769859b2d696e78c4692342af690b0d3968ff83c268e6a22a68e1164068e0d73468e057d568ddca6368cf673f68c3f13e68badc8d68b9841c68ad94f768a27d60689e793d689777d86895d63268930505688c5c72686021f66821124f68025c1d67f9203e67f48ee967ee2c5967e36ec267d6a2c867d44f0c67d1992867c52b9a67bd3c8767a5dec4679e3ab8679b211f677670876772a0c867712c07676ae4a96767de4a673d759c672c09646722ad00671d700467108e52670425a966f87fdc66e46e6666c973bd66bfacda668c78806684c0856680be2a
  | 7, 29 => 0x6e13b8366df1abd96df0fec26deaba066dddc0956db7096c6daf0a4c6da8abc16da035b16d72199c6d60d6bf6d1b550a6d1acf496d163e776cfd717f6cefd97f6cdf4af96cd890556cd730016cd1684b6cca26066ca5bfe46c97a56b6c96dad26c745d036c4a4ff06c453e1d6c4406466c383a706c3774eb6c11a4d06c0ecbaf6c0dad516c0241676bfb8ea36bb9a9186ba21ac26ba0ff156b9ca6a46b8fb21f6b7240b16b58ddda6b5216e16b3804a96b3586e96b21c4956b0b5d396afaccce6ad97ffd6ad963c86ad125e16ac987926ac5e7666ac0491a6aa92e6d6a9e878f6a9e81306a7bb2e16a698cb76a68939c6a5db3226a5bfd796a490c326a3a5f1d
  | 7, 30 => 0x71c71b6c71afb55271a8d4f0717845627152b6dd7134998b711d01537113677d7101265370e8ab9670e3dc6970d1106770cf873f70cbec1270be61217098f8c1707fa669707dcbb8707653cd707543f1706c37397060cb4f705526b0704e472a704a65907032d0ab700f7e03700eb7ac6fec830e6fd9346f6fc2e2136fb0e7b76fa312836fa224ac6f84ecfb6f58bf446f508a4a6f43ea976f2eb18f6f1f7e7a6f014b916efc04706efb140d6efb10186ee55b736edf7c9c6eda19446ecf3bf56eac48236e9fdaee6e9f61156e9e54fe6e9e45e76e9e44216e8edc876e85fdac6e7fce446e7696f56e73d1506e6656486e4253e66e42516e6e3433cd6e22d009
  | 7, 31 => 0x74f73c8a74f44fdf74e27ce574d9cfda74cf8b9874c7f68274a3ab7874793236747725a774730a65746f8f6a74552c7c744d33b17445dba8743a72b174381a627429d84a74125043740d7d1d7406288473fbe2cc73f2fb3373e4b94e73e4978d73cb9b5a73b7125c73a86ee773a7615073a59f56739d6ef273964a89737229507370e283736b23c97357c9947347d353732cb951732864177322a3cc73205d7b731d845a73125d1272d87a3472d4aa7572c7a5f272bc21e472ba3b1172ab5f4f72a64171729b2e077289d0a072800926727f37757278be207259ef83724243a3722f623071fe46de71faf0d171ef97ed71ebea7c71e3fb2171d4818471cfa26f
  | 7, 32 => 0x7887c6357887bc037881ab047879d86178740b52786dfc597862d689785ddb12785978f0784f94fa783f9206782718a1780cde3877f91bf477f2214877e80ae477e1c31777e18fb277cbd18277c666a777863a787781a0a3777ba22a7776ddad77540ede7751565377496a09773f4b9077323623772d50a87728366e770282c076f54e9076e3013076d0c1e376cf8abf76cefb7276abcfae76a6eed27693552d768d3e1e768b955476883f0f7683d0c07669dadc7631c5f1762c3e5d7625fb8f76113d4f75fa3d7e75f001ec75ec322d75e78e8a75c0145375bec12075bace977592aa55758859847585f4b9757b653c7579e84875715fc37526b52174fb6bb7
  | 7, 33 => 0x7cb55eb97ca79f477ca340437ca027e27c9f7e7c7c9655797c8d3fa07c7f02d67c41564c7c3f68397c3b9ef67c34289a7c2fad4a7c03addc7bb3936c7ba3efb57b901b097b8f5f297b6ea85d7b5c0db17b50240a7b4e81d47b41f0cd7b28e4477b2874407b23f9fe7b2108ee7b14e12f7b147ccb7b103aa87adde4597acc715e7ac3e1087ab727927a9eb29b7a8570c37a451b037a32e6c47a28498e7a1e93ab7a02aabd79f15f8f79ef6f1079d5e14979d5350479d11e9f79b5a231799ec6d37998894b7976ef16795b48e27941415e7937c4ba79201753790cff8978ec302a78ebe05e78e7729778d82ff178c6869578bb489a789e7b0c789571ab788c2ff5
  | 7, 34 => 0x7f7a16f57f6f8a4d7f6c93bd7f4a638f7f42d0247f3f23377f2ae24b7f1dbf9e7f1a8fd67f18940b7eed37017eeb3ab57ee6282e7ec9c7b37ec491f47eb814087eb5102b7eb27c927ea84afc7e9f37be7e975b557e9642097e958fad7e82f9567e7424c07e6bc8717e6b005c7e6350fc7e5eb0787e5e935e7e49c0ca7e4140607e296a9b7e151cff7df7b7d97de629e77de5e2f37dd7bdf57dd724837dc84efb7dc7732a7dc1b8877db6304d7db5a8e77db3707d7db0481d7da6eaa77d8ba3657d8ab05a7d87c3987d87996f7d5d7c157d59f8fd7d541a817d33bbd27d315dcf7d1bcfb67d0c8cbb7cfac11e7cf70da37ce0aeae7cde0bb17ccfd6987ccb7b16
  | 7, 35 => 0x837091d9836ec7ee8352a48683490ab083461925833dca2283354db183324e8f832561d8830916548302b3d682f7f5b382f711c782e10d7782ca3dec82ca2daa82c9e5be82b6236a82b0af5c82afa0b1828f2ba3828ac9e38277261f8276723e82656536825f147682385aeb8236f38f8236cb1e8232e664821eccbf8212a47481a3910781975c238182b7598157242d8147aab081342b6c813129d18130b7408130b34b8128f3f381220cbe80e3c6c680d5b09b80d3e75480c5473880c5100980c3248980a290518077f719806943d180576af3803de5b1803d6fd28033629c8032d812803070bd800cd3048001c55c7fd8af897fc7d65f7fbcb9d87f89bf0c
  | 7, 36 => 0x8724adb5871af487870c485c87052ecb86d28a6386ca105686bd3dbe86bb989c86b129c2869f7617868acfaf868a74a68687ba568676d477865fd91e865f7def865df7d086485c5286453eb98643cd18863b1f6386355d73861a5c818618a37a86059bf285f843b485e8258b85db428985d188c985c93bbf85b3ccb185b1d8b385a999328577d8858574e552856ed477855e7b9c85579f15854ff90b85224604851e03958518f9538518cbad8515b8cd84eb872d84d765d284cdc56e84c8f40284c0237c84b1beab8438c4bd841e33b9841cbaf9841b456684135e9583facee083f3c8c783e19bc583cbd3c083b99a7683b647ca83b31a7d83a070578381d86c
  | 7, 37 => 0x89f3be1789f158f189f0a80089dea0d689d4996d89d0fe8389cb9dc289bf680789b4e72c89af8da28997b8878994e1e5898c341e897ebe32896448de895dfe56895dd9a1895abefd895789e789537bb58952d7948944bb8889403b99893a84f28937b199891c2945891a677e88e78e8188ddb23a88dd4a2e88d9841188d8d25188cb8f6e88c8f86088c3bb4f88b6d63c88ad1ada88a614e588a143d888899d1c8869664f88522a6488340b018833f551882cd8b4881a7216880e5c5388086e378806956e88063af4880549f087f64f8987db306f87c93d7087c24f3f87a34c4387861d438778745f875065c1874f8de9874a584a8737715887305c3687303edc
  | 7, 38 => 0x8e3ea3f78e3d634f8e2a00f88e26e5f78e032ec18de98ab48db72a9c8d9225708d8b33df8d8425078d7869e68d6773708d3bd3218d246b6d8d235a548d145d498d0214918cd297818ccab3bd8cbb13f68cb5433f8c9ed3b58c7970348c5fd6378c4cf9f68c2b51278c0b847c8c010d138bf682a68bf5798d8be3e6828bdf29f48bdc7e198bd6858c8bc5bf8d8bb9cc5e8bb5fa108baeeecc8ba432de8ba3db628b793b1c8b74d89a8b55b5f88b414eb68b2f2b7f8b1d15ca8b1cd1a88b19ef738b04dcb88afce0bc8af2be0a8ae474e18adbd77e8ad5ef488ac1d3288ab862ad8aa94f158aa2abe88a87808b8a7f4a848a7535398a5569018a224c288a1656d2
  | 7, 39 => 0x920b519791f4dd8591ecb7d991d39d7891b813ea91aa002891974fc2919711829187a3859180cfe59176a9b4916ce033915a5212915985fb91248d7d90f684cd90eb9e8f90cf140290ccfe8890c9703a9094369190880b65908305449078869d907751c8907147ff9061903f904dddc7902d5b0c9026892b900cc7b69007a5c39004c28d8ff3586c8ff0a8ab8fe0cb3f8fdac9c18fccc2048fb2a1848fa4fb548f94fa008f8b65ae8f7bf8f38f5934768f533e868f4ddcde8f2f8aec8f215ec08f12ad0e8f1133548f0f37268f088a868ef859c68ee1a5988ed6728c8ed3aa658ecc8e8d8ec7b0ec8ec451bd8ea2faab8e9106df8e7eb7328e4b49138e48d9f2
  | 7, 40 => 0x9556175c95546bd09553881e95522fc3954c1bfa954a07bc9548159495225003951eb3b894e8795694c22cfc94afe61394ad27bb94acc9529493f2d89492ddb2947cd463947cc7b294726a869458a6189437e563942d0a49941f45fe941c7463940ecf1b940b257293da0a2093b97ea493a98caf93a75ff693a54b6293a0858b939c8143938d5b47938b73e2935f4f1a935bb2a193593a8c934f2dc4934993f393384e8a93247f639323bdfe931d740792fb6e8992f9ae4292e5ce6792e53e3792ddd80692d7306992c9bc5892c0135a92acd3a9928cbc7b928333ee928215f6927b5de3927712139274a52892427637923b94a0923619c0922628d29218c5af
  | 7, 41 => 0x99205edf9918509a990ffb6b990a109798f5fe4c98c6cc9598ba7f0998a9b1a298a419709897bb25989146639885625f986e80b79851bf229836ef269832dbef9827a1a89811ba8397e44fd397d5b60997d1cea797bda31597b8aff497a7d92797941ecf9791bdef9785ee349781008d977ee2ed9773f442977147d6975cb90a974f6ef4974a5a399747c87497356dab973444a3972fded4972d529c9712bbba9702327396d72ef996b019989688a5ff967edfc89677bd2a96774831966e67f0966662c7964ecda7964c72dd96444fef9644366c95decefc95cdd5a695c9546a95c62ad995aaab0695a8d53d958003e0957a9ecf956b6c6c955b6f88955b050b
  | 7, 42 => 0x9d975eaa9d7ab9039d5a891c9d57fc609d4e037f9d3f16bb9d3e30579d185a189cee05e09cebfdea9ce83a339ce503cd9ce2885c9cdc8e519cd5fbe69cd4811b9ccd76fd9ca6bdbc9c6a345d9c44bee19c3918189c3461a49c3145639c26fc249c0a3ca09c0841379c0635639c029e899bea8a5f9bd4a9df9bd293199ba7f80f9b97d8fe9b5bb1f19b58841b9b52b2589b3b93bf9b1a9d6d9b0e75849b0132a19af1f8a09ae8c2cb9ae77c9a9ae041d49ad9e68b9ac80d5d9ab8455a9aa9e49c9a9d4eb79a78a26b9a5e5fd59a43ff869a22a75d99bb987e99baf76b99b7a33f99b4927d99b262be99aed7139994f886997dde039944d26b993b856d9937be1a
  | 7, 43 => 0xa1bcf586a1987d1aa18ed7a9a18b31eea172db3aa1677523a165b6a6a15def42a14f5298a13530fba116a24ca1165d18a115b150a101dc92a0f982e0a0e18795a0d58ab0a0ca5129a072054ba06ff038a06bbb55a04acc1ea03a73baa03392daa01eb4169fd830da9fc594ba9fa9c7779fa3366c9f9fff0e9f9a99c99f7eb5b99f56ae149f2debc79f2309dc9f1dec7a9f0eda189f06ad0e9f01e0d19ed42a8b9eb2a65f9eb1c3c19e99574a9e7b41be9e7accc59e68ddc59e672afb9e60f45a9e57beac9e56811f9e54cbe69e4ff7719e36b0469e33d4ec9e2dbe589e1d00c29e08b2919e0665df9e049b1e9dfb40999deb9d439de50c1f9de491ff9daa7bcd
  | 7, 44 => 0xa4d4300ea4d35194a4cbf3dfa4b9a5c8a4b7b929a4a067c7a49c6728a4759156a4733e34a4484375a43fb11da42ecbe7a42a80b8a427599ba4234630a41650f4a406231da3f6f2dea3f3bc78a3de66afa3bd8ff3a3b74bbea3ac4ce7a39e769ca39d661ea39c9fa5a383bf56a378ed08a375a935a36f580da36095aea351f16ca333f748a32d150fa3268cfaa30f43b0a304b735a2fae475a2f4105ba2e4d54fa2dae39ea2a0d34ba29dcb3ca28fa6e1a2822014a27c2314a27497a3a26fa34ca242d079a241a4fda23d3a6aa23a6990a22d274ca21667e8a214873fa2066a62a204a732a1ff3317a1f4e361a1dc3ca8a1dbe650a1d1a5bba1d1a3aea1c22db6
  | 7, 45 => 0xa8a6af9da89c906ba8909481a888922ba87ecf47a87e9be2a87357a6a862bd1da84a90f6a84315e6a84135a5a80feb7fa7f0bf8ea7e190d1a7de7870a7dc57c0a7db6d6fa7d98ba8a7ca4bdba7b59551a7afcb65a7ad4c0ba79c234da76199bca74fa659a737af33a7352dc1a721479da7153f15a715035ca70d7892a7070867a6de691fa6bdcddda699bdbfa697cd48a69080a9a672bf8ba66aaf8fa640a41ca63fddc9a638958aa6375980a6365dcfa6350d97a6213dcda61d02e8a60e8feca5ef21d7a5dd0329a5cc6a95a5c5ac34a5c3c151a59e3740a596fabaa58c8c60a571e416a56907d9a564f102a53f8738a51dfb43a51431d7a4fbd245a4f18a74
  | 7, 46 => 0xacd72d85acd64ebbacbab3a3acb391a9aca5b365ac91ea69ac811d70ac584a90ac565cefac40fbe5ac3db7aeac2c6b59ac261f43ac203c81ac1933b2ac15fde2ac0d8531ac08012babf9e0bdabf7798fabea86aeabc85e73ab94a992ab8b1150ab7128a0ab665f9eab641a42ab49c28aab4015eaab3462c5ab1d5ce9aacb7f58aabb0592aab8de38aaab18bdaa82d705aa731485aa6baa8baa6547cdaa5be7eaaa452991aa10c396aa0163e3a9ce7a41a9c34916a99fc019a99d6bb8a99b873ca996353fa9925c3da97e1568a97834fda96fccbea9536d8da94ed732a92f1188a927f774a917ebcda8ff6b76a8ea807ea8dc245ca8cd2faea8cd2c6da8aceb64
  | 7, 47 => 0xb0443e12b03e1077b03b1c5fb0311491b018ec20b00f4313b00c731fafdfdc54afdef203afc692dbafbd2066afb5dacfafa605e3afa53cf7af6a54ceaf5effaaaf552038af4c3ff0af470c66af3e8548af2bc6ccaf22a460af2022c0af0a1d0eaee0f9d4aedd696eaeb8f7e5aeb5e1d0aeb1faadaea402e0ae8e3c58ae882697ae6c4ac7ae52b517ae49084eae44786dae08364cadf5efeaadf126b1adcd7c31adcd7a96adcd0e94adc06783adb1d04aadb0dd5dada685f3ad9e6328ad880433ad81abe0ad7b17e1ad74bff1ad72d09bad69b8ecad56ec0bad54d30bad4fb26fad404c73ad1aed5fad13ee5aad02f475acf4fbe3acece6eaacebc603ace2f47b
  | 7, 48 => 0xb2e24281b2c3d550b2bbd8efb2a359d7b2a00218b29c2d66b299699db2902c5ab27d87b3b275c1e6b274a0a9b26a3914b23f27e3b23ccd8fb22e5d43b214482ab2069b61b1f1e989b1f004a8b1ecd252b1e9f931b1e1004db1e016edb1ddd172b1dcc1b0b1db2302b1d69c67b1d56b86b1d2b0c0b1b90588b1b83d18b1af7eb6b196ba77b1918fb0b18e64c6b18896bbb1838f47b1792159b1612315b16030b9b15ac357b158ad0fb1514e89b14a7c74b1498684b146c193b1418783b13f9c81b135d172b1350c96b133e235b1200722b11cca9ab118dd33b0ec7e09b0e9a2f8b0e89d2fb0da7c02b0c74a2eb0bd8805b0b06ff8b09f102cb09ed18cb044ba39
  | 7, 49 => 0xb737b8cab731e415b72f4b60b6e02c80b6d82b93b6c4937ab6967739b68d3f41b66db2f5b657f013b646a562b6468ad3b63f02efb63e8ff7b62871f1b5fc08cbb5fb089eb5f4ab45b5df9bc7b5b489c8b5b461f1b59cf503b5902909b58df277b58b1f69b587a3bbb5789ee9b5784485b5737f40b54d2689b54a1540b533f09fb530cb42b52b8dd9b4d28f2cb4c08736b4be85ccb4b63368b4abb72fb488f14ab4826f84b46b6fb3b4603763b4552c9db448d8a7b43d00a5b426fbacb40748eeb403b48eb3fa7eaeb3d1d119b3bc8f60b3842a74b36c0fb2b3686ebfb34cace1b3439a7eb341a868b32a9fbab320141eb313de72b2f9adb5b2f89d8db2e78f07
  | 7, 50 => 0xbb2157abbb151e4fbb067030bad421dfbaa52b5cba9c640eba47a138ba2cb096ba28212eba224dc9ba0bd188ba021482b9fb3ed2b9f6f76eb9f0fb2cb9e15606b9cec865b9cd3fe6b9bd2aa8b9b21282b9a82248b985498cb970d61fb96cd53bb96455b7b94491b5b9432115b93a9098b924d9c5b91f90c3b91232bfb8f64863b8e55512b8db4ad6b8d3c4d2b8c8b134b8c03314b8b97ddfb8b93da7b8b4c543b8a34724b8a25620b8997bc3b85f5b6fb834e987b82ebfcdb811bfb9b8110090b7fafb32b7f96484b7df6721b7d57de9b7c28eabb7c03409b7beecdcb7a8f6efb7a54ad1b79ae05fb7794bf6b76f2b79b75ab982b758a4ccb749d50ab73c8247
  | 7, 51 => 0xbf0a5808bf090e43befb92b4bef99761bee9f73abedbb027beb3323abeb27d62be8696e4be7de424be54e56bbe390894be159bfbbe047fa0bdf79f87bdc6c992bdc06684bdbafbd6bdb59ca2bd68faf8bd5c98c4bd5c6ceabd569d44bd3004cebd197d31bd17c943bd16353ebd0264adbd015e10bd015709bcff855dbcd904bbbcd0e9a8bcd04b96bccd3c32bc885194bc6660adbc6121e3bc4e049dbc3e1591bc356830bc34d55bbc30c24fbc1d1430bc18e94ebc08914dbc020beebbfcd59abbe8a43bbbdea910bbce6b82bbba0dc6bbb9ddd8bbb9d3d2bbb190d4bba3fbb2bb9f5d81bb7c85dabb6bf353bb5f66ffbb53be6abb42564bbb3000eabb21f33d
  | 7, 52 => 0xc2d9f928c2d474bfc2b7e569c27a1d96c232b877c2157f87c20cbcb6c1fec366c1c16ef8c1a3f685c18d7171c18ac36bc182b486c160a78dc1483ac7c12f60eac124aa0ac114d755c10c93d2c0eb8503c0e7a473c0e6ca14c0e5cef3c0df4715c0cbe353c0c437dac0c3705dc0ad9bb0c0a94172c0a7fd53c0a07d9dc09b10d7c088584ac07dd76fc0741789c04efcebc0290e88c02871dec026c9e4c0222c96c01375c4c00f909ec005c2cebff60ab6bfe28ec0bfd73578bfccba17bfb81405bfb0bb14bfad3a07bfa631efbfa61ebbbf875770bf851e63bf75efa6bf6dea7dbf52f044bf5270e8bf4006dbbf309476bf2535d1bf195232bf1361a9bf12365a
  | 7, 53 => 0xc69e7be3c691b632c68e1c8cc68acfd0c67c9f35c677c7a3c66f499fc63d4728c62a8d91c60d5ae0c607152ec5f87b2fc5dbc5b7c5c197f6c58eebc9c58557c3c553eeacc54af662c53b428bc532c1fdc53063eec52e7816c52caadfc524134fc51c6308c50e1e92c4f17c22c4e6b4eac4cf2a05c4cca2acc4bdf1fbc4b98e87c4b27af7c4abdb4bc49f1d9ac4815fa5c46975e9c44c184fc421d5b9c41d1613c41c6de2c406c3f6c3e22da4c3e00f3fc3dd2681c3d28b09c3cd2470c3c1bbe5c3c18b93c3c143e6c3aa5cb7c397b805c38bd864c38aa067c3822ec6c3753fb4c35cbd48c35a0575c3583e79c3409628c33155b1c32e1f7ac31141f2c3101f35
  | 7, 54 => 0xc976101fc972e22cc972257ac96fe6b4c94bbf5bc946bdd2c93f10aac93615f1c928cbe7c9270b81c911ae99c90dcec6c90b667ac8f8b2c0c8f80a49c8f6618fc8f21298c8e2cba9c8da4b21c8c9026fc8c8ea72c8bf29d2c8bad4eec8b0bc41c88bdcdec88abdc6c8870988c8815c03c87c4895c861da35c86001c5c82a4e78c825829cc8239000c812ba20c8122111c80f6476c8038ab9c7fa49fcc7eb7b10c7e4a5b2c7e4a317c7db80e1c7c57366c7b9162ac7b58e37c7abb727c79e44c6c791c312c77768a6c74d25c8c7477b25c73a3842c72a8082c7230208c722c4afc7147b79c708d5a6c707c833c703eb0ec6faa50bc6e1429cc6d6fd73c6d01dfa
  | 7, 55 => 0xcdb6c95bcdaffc61cdae86e1cda89e8dcd8391c8cd52d7cdcd43454dcd359d45cd048f6accf8af74cce6e03eccc52a17ccc274f0ccbf29a0ccb5ff8bcc9ee762cc640bf6cc5b6dadcc549ca4cc476d78cc350cc0cc1e17cecbc8b130cba0c6c9cb9fc35fcb9f0c58cb914436cb901850cb7d8f0bcb7d4e04cb7c3922cb78c448cb50d9e6cb3a78bdcb2af0b1cb14d575cb0f48bccb0e393dcb0a5b4ecaf5ba38cae7dc61cae6d494cae0f3d9cad8ea57cad7f953cac05273cabe2c2bca99f9fbca73a4a4ca705814ca5ef8c4ca546425ca4f6eeeca4db1a5ca286de4ca24a2e4ca08f644c9f8ee7ac9f3d846c9e8e892c9daa053c9c45eccc98e47ffc9791836
  | 7, 56 => 0xd1c7e360d1bac628d1a93217d19e99b9d1967357d1966206d1871e6cd175aa0ed171a6aed16ca0bed14ce07ad14874ced1195ad0d111535ad10eeb0ed0f86a60d0f46623d0f01663d0eed897d0d31777d0bc3a17d0b92cb0d07fa50ed06fa9abd06ac56ad0638659d03a22d3d0316655d008a737d00843b7cfbaf8aacf95ef5acf8d9593cf73c5f6cf3dbcd6cf3814c8cf2e0516cf229743cf200b65cf1aa36bcf12a7d5ceea398ccee27a34ce9d354ace99c02dce9359fece7e9b12ce6b0b63ce5c0043ce5aae32ce5092a5ce4ad0efce43ae61ce4058d3ce317d5ace1ce070ce12a4a5ce07748ecdfbffc3cdefb0f9cdef7705cdef1bebcddb3c87cdc8ba32
  | 7, 57 => 0xd5387117d519df72d4f57348d4f0f799d4ef98fad4eb7512d4e7b833d4e5f105d4dfb9a3d4c197ccd4b72b52d4887a32d43a869fd41e742ed41a74ead41890d1d4177e11d40806fed3ff0dd7d3f59f2ad3f580b8d3c82579d3c51035d3c3992ad3b6be68d3b4ff11d3ace227d3a57e94d39eec29d394c8cad36c2b26d35f5289d35d4250d3560bb4d34828d0d338bdb8d32414ffd323a349d31e59f0d30a6a38d2fe7b96d2e7866cd2e347b4d2e2b363d2d8a8ffd2d775c0d2b65212d2a6e32cd28da698d28c47b6d2793d18d271ba71d257e8b9d25533f1d23c8d64d2283e1ed2282778d22379dcd21a4668d21608cad202c2d6d1e5404bd1d0005bd1cce4d6
  | 7, 58 => 0xd8deb906d8d69c0bd8d63aa6d8cd963cd8cd705ed8c85780d8c624d8d8c3bfbfd8bf10e2d8915031d88dcbbed88137bcd87e9d01d87697d8d871e3f2d83c1955d8316a54d82f9641d825c4b2d8114742d80bf947d80abb2ad809fbf4d808765ed7fdd228d7e5e446d7dd9946d7d7b214d7ad4458d7aa2e41d7a32b09d7a0e62ad793416cd78489b0d7809995d76dd3b0d755da3cd74d948cd73f0427d734ab98d71e836ad71bb645d719f753d6f1bbdfd6e2b88bd6e1497fd6d828a2d6c8ee69d6be49fdd6b7954cd6b0802ad69eb6ddd647910fd64732f5d5e6dcbdd5a73a68d5a576d8d5a17583d598dff9d58c732ed57fac65d57c43a5d5512cccd5443201
  | 7, 59 => 0xdc7a461adc76e186dc745641dc6a6cc4dc15be7adc0b8b92dc06615adc05d2a1dbebff0fdbea5838dbdd221adbdbd7d9dbb7db00dbaaaeb5dba9e947dba5bc52dba270bddb7c6105db73afb5db732526db592861db5796e8db4329efdb39e041db2c04c2db27b5cbdae3d806dad3c4a1dabcacbbdab6ff36daa45531da8de37fda868036da803c01da753f05da4931d4da41dd4bda3011aada2d7999da15412dd9f339e1d9e0dfadd9cc1db8d9c9b650d9c3afa4d9bfdfe5d9bf4152d9acb6abd99c40dfd984ba31d982c8fbd9749860d971c8c6d96a2915d95bb36bd956db9ed93d87e6d9393f92d934991dd912a137d90ec298d8f3c676d8ed43cdd8e5b329
  | 7, 60 => 0xe0d17bb7e069de67e0500651e04d6edde0404e8fe03bd2b0e03aac16e034b207e01ced4be010dfbae002af1fdffb16f0dfd0b776dfc6ffc2dfb96348dfa7293edf979dc7df6ad04adf67008bdf541160df4e7014df38302cdf138139df130c3cdf0bc77bdeff5c9bdeeb28edded551a2deaec787dea768b3dea4ce9ede9849e3de914563de4dbcd2de49630fde41b497de3b6f58de3480bcde2d6931de251063de1bdf38de165839ddea6151ddc3b88eddb2f137ddb228ecdd91b2b0dd8398addd82a33bdd4c907edd44ebefdd2b9c24dd22f5f6dd229e48dd1a26dadd193586dd09945fdcf8f7dcdce97599dcc2d6ebdcaf1abadc8e32f7dc8da6cedc851221
  | 7, 61 => 0xe50bc1f0e4f24348e4b92357e4aea01ae4a9c7bfe4a63fcce4966ad9e48f5f95e482d612e47b2b3be46f7636e46d3d0de45de151e4386609e4326a25e3e26edde3e0a6aee3b3e221e3b25197e38f2d78e382daabe3247725e3193221e2d0f16ee2cb892ae2ba2073e2b96760e2b50a36e2a3a791e29557f5e2914eb6e28a04cae283c095e27b5cc0e27552aee2664f93e24ebddfe23a18e3e235ba4be233c6a7e21e4bc5e214348de20b1b97e1f35799e1f09bdde1e6cc0be1e4d452e1b9431ae1ab7175e1a3dc52e19503d1e183fb9de183f5d5e173acfee16bb0c1e16004fee1560784e1410c7ae12ddecce1231cafe108df30e0ec0fbee0e4ad7be0e275e3
  | 7, 62 => 0xe90be174e9060583e8f3ed30e8e13f4fe8cf8ba4e8c7fbc5e8bab8e2e8b2556ce881f5cbe87febffe87c89cfe87c7351e85a7ff3e85619d1e847af82e834cda7e8336057e818f2fae7e40de4e7c18b14e78ea7e2e78ddb80e779e136e77177a8e761dc12e74840b9e731742de72b167be71705cde6ed781be6ed44b6e6eae76be6e489dbe6c57e21e6aaed47e69551c9e68f460fe67c845ee6792921e67125ffe66487cee64b0094e645392be6343ff9e6334511e6318b73e62b425de626c786e61f9a0ae60e1546e604fcffe5f2c308e5e1b3ece5d30d51e5cdd772e5aec729e59d96b3e5728106e57096d1e5671822e54ed277e538a0a9e525fd7ae50d18f3
  | 7, 63 => 0xec519efdec5093feec4ae460ec20b13cec15bfe8ec0e5b5dec0e5227ec01c0ebebf51e4cebedbabeebdaeb21ebbeff6debaed3bfeba52384eb9304d6eb905587eb8fd3a9eb8c4128eb7e1f2aeb72283ceb676dd0eb49207aeb093577eb0226c4eb00fb13eafba58beaf6325ceae1546ceadc87a5ead8cca8ead47602eacdb883eacca4d1eac36ef1eab44034eaafa4b9eaac3b0beaa78c21ea9f20b2ea8d064cea8876cdea6a2fdcea659074ea50b532ea41b05aea3d9d77ea33cddeea2af1eee9e08265e9d791d3e9cda674e9cae13be9c5d368e9c3c2e1e9a4ea40e9a376e3e985868ae9799f20e9785706e964c3aee95e1494e94e5ccee93d90ece93a7477
  | 7, 64 => 0xf047ce9cf041e202f0296f4df025679cf02463a0efced98defbb8016efae6c75efa76438efa761c6efa703a7efa360c0ef95be8def956c91ef7db586ef6d81aeef503e6aef37a9a1ef2e9b0fef2c4c96ef2196a9ef0cfe70eef07f60eeeb003aeee8ad45eeca28f2eea663e9eea09446ee8c5e67ee852be6ee803053ee459ecdee36c9a5ee28865dee12c54dedf9a4f4edf00c4cedecc577edd691e5eda2ad41ed8d83bded5864ebed2d3eceed27dc13ed26731fed25b576ed06602fed0525e3ecf983c7ecf958ccecf6989eecec3956ecd22522ecc15debec9ca3e1ec99ef6dec85b06bec83f7cfec72facaec6e8ee7ec6e369fec65e546ec61014eec5ed828
  | 7, 65 => 0xf38f0fc2f3860e27f383c215f37de0eef378519af371bf8ff346f950f346e419f3117e40f303c3f4f2fe5873f2df2f8ef2d2b8d4f2d02965f2ccc65bf2c6f385f2bdc7aff2b6aba1f2a618ebf2a52486f2640f8ef25261f5f24e026ef237514bf22dc195f21bf636f217ee22f205c88bf1fe0360f1eae380f1e406f9f1dccc71f1d27860f1cc6d1af1be5d64f1bb55b5f1aa71f6f1a1fb4ef19bf47ef165d328f160a901f147f2cff1441228f1411580f1350785f1260796f1249f18f111d111f11123b9f105a84df0e80b01f0e4d49bf0d31038f0be3d76f0ba83bff0ae2f01f0857a5ff0852dc4f07b02c5f071128bf06a052bf05e0487f04f03a7f04df3e5
  | 7, 66 => 0xf74c7d7af739e369f708134df6fb34a4f6f4ac3ff6f4507cf6f0fbb0f6dc6607f6d62584f6c7ccc2f6c05a35f6a9cb55f6920647f68603daf66671a5f660409df65e2a99f60f6f16f60e6587f606d993f5ece40cf5e6870df5e05daef5dbf51af5cb8446f5b82fb1f5b4f1e4f54f8727f54a0a26f546d467f542c7dcf5373f08f5332badf51c6c48f517e2e5f4fa1d32f4d2a7daf4ca2b9bf4b893baf4b303e2f4a423e9f4a1f9dcf49e69cff497a006f48e01d5f48a3216f47849c7f46969daf4589332f4541892f437c485f42dbcb6f42435d0f41c0488f41465ddf3f82decf3ea8deaf3e12f91f3d61ba2f3a8a818f3a3cff0f3a1f4fef399338af396896a
  | 7, 67 => 0xfafe1eddfafc04f4faf3b970faf397f8fad792e2facfb439facd902cfac5c53bfab21684fa9321d7fa8c2d8bfa660027fa554296fa4ffc84fa4e962dfa3dd24dfa2bdd19fa2886acfa25ad8bfa131929fa01bf3efa0187f4f9f77a77f9ee6814f9dc1cdaf9d8abb5f9ca1920f9b87062f9b38880f9b08f47f9a8998af9611aa0f9592829f9552142f9333263f92dd199f923219df91f3fb8f8b97696f8b07366f8963dd8f8806e93f87e8759f874971ff848f742f8456696f82e5cddf821a1bdf81474d6f80590edf8037aa5f7ef4ae1f7ca2db7f7c46fa3f7ae3710f7a0f73ef79cbb55f7813a1af7712f20f766e640f760f6a9f7568747f7566a5bf75095bb
  | 7, 68 => 0xfe7e7e7afe759305fe6faf54fe69f639fe567d7dfe236c5afdf4a2a0fdf0164bfdeaed64fddc9df2fdccdb51fdcbce57fdc84818fdb13b06fdaefc54fd87d69ffd76da79fd6ada13fd676c26fd550d6afd530bbbfd4a58fbfd3b187dfd1304b1fd05efccfcf53fb8fcef1659fcec1e9dfcc3aa8ffcbd4b15fcb525fdfc8bca0cfc697111fc615586fc4e747bfc4e4806fc3eb1b8fc2f0f58fc06f923fc0689a7fc02cecffc021a49fc019be2fbfcccbffbf76859fbd1bd7cfbc7748afbadfa39fba0428cfb92bdb9fb898e25fb88fb78fb810b30fb7e7c6afb7e0009fb71c623fb50f6a5fb504875fb3e6e67fb31eed1fb2e4632fb2d2338fb1502d4fb01dd07
  | 7, 69 => 0xffff0634fffea3a6fffaafa4ffed18c5ffbfa373ff98582aff86098aff7d79b1ff708dc6ff58e3f3ff57afedff570128ff4da10aff3d1588ff3babfeff1f3eceff144998fef2921bfedfea9bfed6b074fed4e621feb59502feaac012fea4321afe935de6fe82066d
  | 8, 0 => 0x10eee49c10dfc44d10bcd6ce109989db108a8de8106602d20f970d4b0f88aeee0f1c517e0ed133ec0eccb7400eb2ba8a0e62c7b30e532e160d359d660d31a8270d2c2e290cf6d6570cda57470cd4669f0cd29d6b0cc838990c9500f20c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b5e54bb0b15b6280af1fed60ad6bdf20a8cc0a20a5133e109efeca509c8d28f097037230907828d08719fb807a389060790ca2a07852a5a07695452075d3abb07540f080733838c072164de06d33f74069778ef0626d89105a02dba056ee26d044918ea0426a5410346c6ec0327c54502f5fddb02c7e1c6021cff9301b8a8df01737d88011dc73700f26ece002f4827
  | 8, 1 => 0x1cc1ea541c91f0b51c7f660e1b54b30e1b2750f31ad3e37a1a52295d1a51558f1a4426601a3039c419edd2a919e4b47719b15e6819959b0d1983ef5b19728323196926bf19570811194eea6e1917953718bc18ae18b98c20186b8f5c17c2485d17a485a0179ba568178028051742223f17416487172371541703b38d16c885cc169f5cd9167ebc1d161ad833155b07071512820214f312d4147be17a147387c8144456111439cce413ec0a3313b478a2133606d9131d3b5412fd05a512d88d1712b5374512a036a6128177ed126f593f126ac74e122bc8a911f546a611f4d1ad11c9fc5911b6e00f11afac1a117fcfcb116093e1111d5c611106cdc71101c9f5
  | 8, 2 => 0x3069bd2d2f21b87a2ee5f83b2e7627092d5b5aee2cbd25fd2c33b3742c1c5b082b7a0cc62b384c952ad2a9b42aa950482a5066c5296eb02d292e66d928f2496d280d857f27d93e0027a4a97827928aca2781934226bd9f662639e61125e00859258e4d122566d73a2563fe19250869ae25029ba324c639ab24ba3ed6249d63ef24923197244d7067242a74e0240356ad23d4986c23bebf2123937e852359e13c2358f6eb2238b79e2232fccd220a9a9b2205790021d460ea21b44742214b274120bd10b4204508b51f96edc61f505e561f28e87e1ede1f2a1e586d1a1e21c84f1dbf2e791da3c2791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51d0c6125
  | 8, 3 => 0x42de074342b7c1be42a809fe41e4c45341cd32dd41a234a6417604ab411da5b740b9cff8409e34a4403004733f643da43f521ef63f1911403ef2c9303eb72f933e51fe3b3e22f7d83e0800243da3a9703da141243d9f9c853d88f5423d084ce73ce83b323cc5c4433c8ae61d3c79d3023c5cd0913c05e1c63bfb60eb3ba453603b8c25f93a97ffb83a4a87f93a1aa6c2392a1219387f886f3860df7e380b1a5e37fc88ca379672ca375c328c36fa74a8368f6cac3661bf2536209e1535e8537e358f846f3578c84e33e83ed833dbc03533833edf33740dd1333c765832ba0bc33265f7993263f9b83255b50f31b30d7c30b17a1b30a6803d307f0a6530797d6f
  | 8, 4 => 0x52c6dafb52b23514526f455b52652dd552377d0751bfab7251a2f1b5516466395123e0195111b38450c1bb7d50ba5f8b50a840dd509cfade5072fcc4506e3a1a50637a815046c4424fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4e31041e4dcff4e94d26bb934cfebf194c50a0f34be20cd84b8b4c2a4b43cfa04b0d46544a258bc54a1cb69d4a0c99e049e5240849c137dd4937a4af490e14d748be36e947aec13b479295b94749554c470ecdb246d9577146ce9687465f78f845d1eda145a22c6045900db2455fb1d04541e84844efaef6448b58424488eff64433319843dd8b4143cc4196438a0115436b49e54307780a42ed440f
  | 8, 5 => 0x63d8096f63ce0236630363cc62a89ff7621b7fc5620d6f8d61b0ce8d619f6a45615096cd61318505611f665760f5b64260bf4dc96091d258604bbc7e60364b426013f4555fecffb25f6ce3e65eec2d245ebd6c475e4e7aea5e471a635db7a25f5c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac5a910ab55a5fb9955a24f22f59bf3e13595bb8d458871ddb58652e3d575aab9656cff38d56cdce4e56a65876564cc3ef563d6c9d563a3637562852a05619d07f560409b255fdc57d55da718055bf66c755b00d5b552f3dc75516b86d5514da2a54bb116253fc1e2653e9ff7853e3298153d94335533d435d532b31af532569085310cae8
  | 8, 6 => 0x7259ef8371e3fb2171801e4470cd10a370c45de370821968706ffaba70227bd6700149d46fef2b266f1f7e7a6ef5db166ebd78496ea16f056e8f07bc6e7be1ef6e3ca8b56d97aec66d7b8cdc6d686cfc6d42739e6d16df326ce0bd3b6cd46e566c8cdfa26bf88c416bf5ec266bf2d3266bee9c076be3cd786bd02c766bbf6b7e6afb3f026aeac5db6a866f276a75398c6a314b076a20792e6a0e5a8069da45856999900369904ec9690b8184690b0d396874221a685bd80f67e36ec267ce1d7a679e3ab867360e8c6722ad0067108e52664b1a33664a2e4d6640f86d655e0be1655be55d64ede01564d6e24c64bb1a68644d15206438425e63ff7f4763e020e4
  | 8, 7 => 0x824f20f6824ebd768201726981a2fbbd81691102813745fe8130b34b8129707a8128f3f380b18522804dee4d7fbb0c1d7f82a65d7f2d59fd7f1e4fa97e67abc27e2a903d7dd7bdf57dcefbd27dc3c7c37d55c27b7c40e7c27c3a52057c1b05047bdc910e7b9abeb87b901b097b7c8fb07b4367897af98ef17ac297f57a7938dc7a6a09bf79ff8fe979fc07f67985c097795af538794a64cd7937382478e4f5a277cbd182779b444e7774f1d576e1ad9c76cf8eee76b73a4776abcfae7673e45e764d3db5764401fc76374ac775b7bbb07596bf2d759045d87584e273751d0c7d74e1c74f745985b3742c1b0373f742fa73be14ec73a4843a739f2b3973125d12
  | 8, 8 => 0x90943691903af60b8ff96af68faa1b9f8f9730f68f95124e8f8b65ae8f66a91b8f0950aa8f0252678ed4acb68eabe4628e349d828e3118c78dbf9f568d4f66ca8d452c7b8d0214918cb80d3c8cac4f718c8fab938c5ba5cf8c53b6888c27a7848b9a7c8c8b3625d88b2532c58b1d15ca8ac1d3288a3f96dd89941c668911bc2488f2ca4188c3fb8588a3b6dc881c49d687abe57287a84624878389bf877f470c8726336286ac8c48868acfaf867440dc8646d6de85db428985a3bc0f859d96c685823cea857f3777851f22be84fccbd184d2c17584d0ab2d849badb0841693fa84135e9584013fe783b8206d83b31a7d836a9b7e831991368302b3d682f7f5b3
  | 8, 9 => 0x9c0a3ca09c08a19f9bed4a379bea8a5f9bce994c9ba44aeb9b87d20b9b4c7f429b237b579b0e75849b0132a19a8d182a9a80d3c49a7af97c99f9d8c399d4553f999e3acc9972845b99661cd898e639c898c8770b98a7fe43989ed46798548f0597de4ccf97a2ad8897941ecf977c745d97181da996f519d9967edfc8964fc4fc960bbbd995f9626495cb9afe95c9546a95b97c5095a70165958aec459542aab194ffe11f94ea215094dbd1b49452b81d9437159c94213f909406f9df93a06ffc93080b4c9301e1e192e1305c92a93537928a05769244de8392427637923c767591ffdd0791eda2fd917f8e9791505196913e368f911bcb6190dec3a290970119
  | 8, 10 => 0xae739e3fadf473f8ad70b361acd99b96ac584a90aba98afbaba7945fab8e1314ab7128a0a9e770fda9536d8da906a98fa8ff6b76a8fdcabba8f48ae1a8aceb64a811fe05a7de7870a7420870a70cc526a6ea9da8a61c3eeda5ef21d7a5dd0329a5c5513da57263d1a558841ea54e664ba549f6c7a50f6f2da4c92733a451de4ea42a80b8a4234630a404d723a3d3d878a3bd12ada304b735a2729855a26835d3a203df1fa184c90da12b7e51a0e18795a0c6aa12a0bdc985a08ce91fa05927dda04f7c21a022680c9f574e1a9ee8568d9eadcef39e34edaf9e05792c9deb9d439dd97e959dc6e8679d717a869d3b975e9cf9c3bc9cee05e09c4dfd449c26fc24
  | 8, 11 => 0xc1ad5ec7c18ac36bc169a7a0c1522335c11b76cfc0edcc81c0a94172c09467eac088584ac060a091c02871dec016ba9bbfd6d0e9bfb0bb14bfa320febebd2cbbbe2c3e52bd95ab3dbd880469bd541193bd15572dbc64b401bc1d1430bbc46b4fba7a062eba53eca2ba47a138ba322c81ba2b822db9fc0058b9c192a0b96ac126b9653685b940c30cb8db3bf4b7acf0edb750509fb71d7a82b6e02c80b682980eb5f481dbb5e0fc76b535655eb4552c9db43e9addb41a71fab3f4240cb3c7f7b0b35ff266b275c1e6b2061d32b1f1f8aeb19e29acb1838f47b15ac357b0b62913b0b06ff8b03b1c5fb0316723aff87daeafabcd08af3bb977af359018af1d0a4e
  | 8, 12 => 0xd6d37c15d69e5019d696775cd68458aed676da41d6363344d5be2d13d58f793dd544585fd5053b33d4d1d63dd4c65289d48d31c6d43a869fd428db12d3f99519d3ba0645d3ac0cbad358ca24d2b37aa2d277431ed175aa0ed111535ad0c3bd27d0bc3a17d0ab1f49cf54f589cedaf033ceca0d03ceb7c1d8ce904c00ce63f497ce16f6e3cd79adfbcd1a8d36cca5cfb7cb884e68cb694c08cacb121cca965058ca94fea2ca93785dca8c625dca1e5d15c9ad816cc98e47ffc972257ac90dcec6c87c4895c74aa3c2c708d5a6c6dc9e7ac68acfd0c66c1ee5c629c73fc613a061c5ca4838c5af49adc5547d17c5164b1ec43bc065c3827a75c33bcbb0c3101f35
  | 8, 13 => 0xe9b88a37e95ac8b5e8f3ed30e892c0b4e78c552be76e1fb8e7311744e71fa43ee7125d9fe6c3db03e6a45857e6918e0be68136c5e6527f1ce64eaf5de62388c3e5f93c5de5f2c308e5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e4386609e3cc9162e3a3bb46e286305de27df1c3e2760958e2182b15e1f09bdde1edd638e157c57de0b0bd65e07b3ab3e069de67e042b81ddf1b03fddeae0fc1de9c7c68ddce86eeddb2f137dc851221dc5b1b28dc1c8248dbff73e2dbe0235adb747efcdae1e332dab6ff36da70651bda5e734eda39b1c2da1ba67fda067d68d99ad6ebd963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7c1c93cd749a837
  | 8, 14 => 0xf98cef47f9554771f92dd199f8d1a3fdf8350b36f7fa7a3ef7e5a0b6f7af6be0f779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4da989ff46969daf42e45c1f3c7c4c5f36e4cfcf341db47f303c3f4f2bcd50cf26d989ff24622c7f2084b3af1af9c79f198da04f074c606f071128bf05ab396f0457ffef029aa86efb5a3deeee8ad45eecba126eeb98278ee9b0dd6ee18b783edacebaced71f1d3ed6973f8ed070007ed03ec8becc677f9ec85e6b5ec663512ec61777febf3dd49ebe13684ebc5bbfbeb7d2b56eb6b0ca8eb5881baeb500845eb406b8feacf38b1eace13c6eac36ef1eaac3b0bea5d0618ea36d74ae9e3dfc4
  | 8, 15 => 0xff652815ff33d146feceb7ccfebb539efe971ab2fe96364ffe5a0e72fddc089cfd1304b1fcd4c3e5fc2019cdfbd97b37fbadfa39fb8cf931fb7f4ed8fb3c38d9fabb6945fa359d84
  | 9, 0 => 0xfe971ab2f9554771c68acfd0c43bc0659437159c8ff96af68302b3d64e31041e44efaef6448b58423d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000510200000310400000000420e00204802010010203102000000000168242908610000000000a0022a40102000110388200084a0241000404802040000000001800800488100084900408000000000600102011020000003840000000142000020504204000000508380000018400000000000e00000061070000001080000001044000000192200000000e1070ca28051848000000000800000000000000000004
  | 1 => 0x1180910480000200404008400440800415082090020805102000c1310804008400c41200511012040012a09104800491208040084a084080001812209001a003100800d1120804008401c4120045006204000000000480006038804000021220600324c82010010a421040000202881000a210241000008122040019207100800000000060a849086100000041103000a2071008008120081000000000160015412204
  | 2 => 0x10a09104800c40088040062014402003240e2090018a6210080101400810008a19241200028122040018805104800d12008040080a084080000006103000140310080104304804000502441200400c92010019205100800d40188240001024410004140a2080028864904000d01248040003024408003100e2010022805104800020288040000014206000000000800212841048000602881000091884020000011108
  | 3 => 0x22a6410400006048820008081441000424062040021a6210480080018804000501c41000304c0201a098a62184800c5028824000100c40200454802080021a861048000a0388240000024206002140e2090001409104001010188100007024410004340e2090022a42104000512008040000004206004340a20900000808840000020041000a221240800000811010020864900800020288200082004408001540e209
  | 4 => 0xaa4010200109018820008480c41200501092040010a01102000c9230824006201c4120020006204002004290080109038824000001421000424022080001c091048000603882000a421a412000440a2010020a0110400000234400008481c41000214802040020a0110200000424420006498840200204122040018809104800c10088040040814408004548c2090021201102000000384240084a10408004240a208
  | 5 => 0x10a01100801140388240082024408002500e2090012801102000c9200804008281c4100030406201002002490080000028410004001440200420122090022a4210200002038804000501c40200415012080028886904801093108040084824408003140e2090010a051020000041040c00a0908410002000e2010020205102000150288100024804402002140a2090029082904800c50488240042024408000180e209
  | 6 => 0x2084010200049038804000b202410001000a2040010a03102000c9018824008281440800214122040000c051048004901880400608144020010012204002020910250508310c24008280c408003040e20100188401008010d420824008481441200001051080021205102000060288040080804408001040a2040018a841048010c310824004290840800124c420100210621048000602882000208244080050085208
  | 7 => 0x1920910480000434420006890840341414c43090020a8210226541310c240086824412001500a20400004031040014c420824000b208408003240a209002188410480105028824000a01440800104402040002c8290400016200810002a814408002140e20100000010840014021481000800144080043406209002284690480000204410000100c40800404022080009205100800900088040084208408002348c209
  | 8 => 0x2124210400084028820000b2124100040406208001080910400115028820006480c4020000084108001a04290080006008820004600c41241314c130900228649045050d310c24004a81c41200214842010010a24100e04c4038c24006480440200434062080021040102604c4048c24000b210412000000e108002100310200105038824008600c41200414122090001c0510480105210820008280c411813100a309
  | 9 => 0x8408480000420410000009220200000c5109000000908400000404410000000c2080000006108000004008400000008404000008220200000061090000086884800c540481000a0988412000000a1090018a6090480000104420000018a20200001091040020a8210400000038404000000c202004340a208609a8209848011402881034a098861341204c430900218051048004110080400649904100021480201
  | 10 => 0x18a0510200015038824000018820200504c520400000010820000040041000808244100015012208000004288080140324810004280441200404122090020a62104800002144100020814412000010910900000240808000a038810000301c40800000c41090000064880800c5048810000001420200000121090000042884800c1410810004080c412000010410400000090820009404881000828824120000084104
  | 11 => 0x82091048010403881000001922100051081209002120910400108038810006a814410000080620900102829048000023042400a2182412000010c109000006408400108008824000101c4080000105104002286290200109204824004081c4120045002204001020310400000100404008081c41200000c81010020a0910400041018824000010a210000381220400288869020000041442400001822020045081209
  | 12 => 0xa80710480105038810008098240800058812090020a821048008104882400a4202412000080a2090018a031048010d410810002080440800420022080020a01104801414208240064a0840800000c01010021201104800020388240086982412001040e2040002c6290200041038824000001c20600414c5208000006288180000324424000018a21000454c5204001a84090480094048820006aa084080042508208
  | 13 => 0x1026210480115204824004281c41000454c4209000aa0510400145420820006082440800314c42090021a09104000c1420824008081c40800059012090021a0110200000100410008601c41200424812080018a01102000c52048100001024412002040a2080000042080800c9008810000a81441000435092080000020882000c9204824008201c41200204122080010a0710200000204420008a81c4120030406204
  | 14 => 0x1822090480104008824008a00c41200304812040018a20904800c9028810008682440800058412090021a80904800c54248100040a1841200324122040010a031048010941482000a418a40800205042090018203104800c4008824004a00c410001500a2080021a03102000d5028810006081c412003140a20800192031020011401882000820144100031412208001920110480108028810004280c410003040a204
  | 15 => 0x28a40904800c5104810008080c412002050d2090022805104001054048240084082412004540a2040018a8410200149314810006a08241200314022090012a62104800c10488240080a1041200058c1209001080110400104008820004081c40800420062080020a0310480081314824008401c41000350122090010a05104000c9018820002080c41000430022090020a20904000850488200060814412004340a204
  | 16 => 0x8424000001c208000010110900000648820000041042400002102100000081109000006088200000434410000008221200001041080000060884800003144100042902412004040a2090002809102000d5204824002a02441200314852040010a0110400000234424004aa08410004200a2080021a0110480109324820008298a408003240a20800212071020004102882000648244100010412208
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x580105005054030500e04c06008120441003c0e0340c02c02028090200701805010030040200400
  | 5, 1 => 0x6819068100681302c1a034200481a07c1e008190740707019040130301006c0d02c1a0640806017
  | 5, 2 => 0x401e038220940201410040240380908823048050641a0700d0681a0880b0401b0841300c1901402
  | 5, 3 => 0x40200000801426
  | 6, 0 => 0xe8390e438028090dc36078350d02b078330c8100c4090c02f0b82d0642c0ac2a040210a42809c03
  | 6, 1 => 0x1284902400068100084811c46068451104304805108411002c008080fc090783e088240f4210f03b
  | 6, 2 => 0xec2f1582f0400d154441501d1104d0ac390143914c09024520240b1442f1404f1384d0784c12c1d
  | 6, 3 => 0x201802c520205d0241f000260102116818024131701a0001016c1a1683906c591600915c0b0600b
  | 6, 4 => 0x85a038241945e068181901306010068090445a0a0630b0620841e0080a184451802c17c5e10818
  | 6, 5 => 0x4c7102c701bc0b024021986e1b4230246b0046c1ac6a020011a4680680b13417068670980019809
  | 6, 6 => 0x873004011cc0d1cc6d180620641a1dc6d0204d1c4541dc761d4380b074158020a873080721ac18
  | 6, 7 => 0x820144580687a084260cc04014230ec791e00f01455174221240e0200611473088770903319813
  | 6, 8 => 0x2148420c021c40d024170e0300ac3020802204091bc801fc1a168091c47e188091f4091f00902c7b
  | 6, 9 => 0x4c1b1dc3b0b4180242d22c632285e07039008090408922000204870201c02423028860240d0f021
  | 6, 10 => 0xc0951e04504c470e8940ac5224c2e0989202491244900d08f0208e06808204232346f0842c23005
  | 6, 11 => 0x43b0742d0687d02c9d2709b0280b26800068542649802c1e024200201325c30258050809204c0b
  | 6, 12 => 0x110091c41e154a2090530bc9f2841324c73004102801d024090407b1ac9f0247b0080b2709e02c0e
  | 6, 13 => 0x1843b008a72982f18c0b29458008a417884024091c4001b049148480241c06008268931a8a318c09
  | 6, 14 => 0x381806009000000d02d18c100d8092b4ac0003722844060ab18c4404c0b0bc1a148aa008a92a00a
  | 6, 15 => 0x242c809008610682d03858024311100006842000131741a1d4b11c4b00741a15493070af2b81a
  | 6, 16 => 0x2e80e02405068b9028a31d4312e031114b70480a17cb61f0b50201e1841e010812d022244222cc19
  | 6, 17 => 0x342c1c4092a8670241202c460886a2f8042f40907cbc248bb1046311c921107e08c0b02418008aa
  | 6, 18 => 0x248220380b0003705cc2304c0098080c42c02071114172fc37214700003702c451b8310c4470a013
  | 6, 19 => 0x500802418020390602a0080904c090842e160c40103718c3b084021a42c0f05d1ccc30681e20408
  | 6, 20 => 0x324c825c990246504400074c7088040401804878038090e0910600004c181741d31809314220dc73
  | 6, 21 => 0x82d32c021b40b08420008070882205002328b2000020601e0d00a0dc660049c0203e0681804044
  | 6, 22 => 0x74d01b809008cf02cce2b4710381e178cd0941f21ca90600d330180e87900418034080c0300b03c
  | 6, 23 => 0x1b4021b06b154d11bc1a0787318402024171c43511869234a00f81e120182ec052e8520900c0243a
  | 6, 24 => 0x35c1a040131040b02cd604cd512c6d0341e3505a0080b088d3060d220810014091101d2ecc20c026
  | 6, 25 => 0x4c33000790882c024091809336c0b0601802062020092f43530c1a368a3278043645d35c311fcd8
  | 6, 26 => 0x2d0480ec3b258ab088082e8630781302c0920424024182a879040dc2cc0802c4529c661f8bd25013
  | 6, 27 => 0x154180cc6e0b409110000bcbb0a4090440901034080c2298bd158df110de3749f20001068123141e
  | 6, 28 => 0x90e22e8220403134c5d110103841e380180c828060970b80104c24014020684400091308011a41a
  | 6, 29 => 0x204010c8cf010e7398cf2a40904c020b80224413074d328054084091d008068e53901d0a409040e3
  | 6, 30 => 0x110ea388b10ec3b008e90e0300405e3a06d31424328040081a1b42d098440841806093024180843c
  | 6, 31 => 0x381005cca1fc8b3b48927c08278ec20c3c1941813466090a90f028074650741e0080b0ec0a3ac09
  | 6, 32 => 0x1e02101479024183c0ef1f8091a46f078010201a1f826060b3008020d05423844124b30682d3b8bb
  | 6, 33 => 0x1038c811884e3c4bb0a86511418078010dc0b160a02441a02c10024b2150921b4220142d02409
  | 6, 34 => 0x168220bc7e3c80b1e4573382f0281d0c8520e8283086d11010024372800b2a84218c1a0204b0341e
  | 6, 35 => 0x1d82c1781d0a05604c4a0080b0406b02c810c42a0a80902c1a090090603111446020100081c000f3
  | 6, 36 => 0x234b11104424c09038443dcf616c783d4150241a33c65308793a41304c9502c193d01a0245e1c42c
  | 6, 37 => 0x6c213ecfa3e41a024231e8131a05d3e0a905c1a02c6f008091780216cce008221483d08c1a024e2
  | 6, 38 => 0x24080241a2240c1f0090703c2341704cff0240e3f8290f8512a0711c41e074f53f41a008242e4fc
  | 6, 39 => 0x84b2f43037d013c41712c092a4080080d0007b0990008c6101014298650244504c470ec4139402
  | 6, 40 => 0x2492110182100917034034022001e279032d4731a81a00072068b4060040880208c9f4080520410
  | 6, 41 => 0x24082042f1504104c2c02c6f024200b04927c201148902052024ba37c0105cee410221f88703808
  | 6, 42 => 0x308001800112505060490981a08409260090b02107451040421081802c780b4a2040580243912c21
  | 6, 43 => 0x107028f92b05808801034690085e0b014068563f4090241e0140824809280090484e24cce01106
  | 6, 44 => 0x607a040aa2981807c1828d08008282500b0902f04c0e260080bc0919429024883cc1a00472060a8
  | 6, 45 => 0x84020604b0c4322d409174ce004551dc813a8a60910b3dd0a27c1142400024640bc10068240a063
  | 6, 46 => 0x3641802c0932c0902cbd4340903c9f2a90c0a4f2004ba0c001024380e0290245e04c00214e61b40d
  | 6, 47 => 0x102d0e5100050f1610e084441cc6f204001cc3304c0124c810d802084090a82a02401020920082c
  | 6, 48 => 0x24233d4a302c1a0983b048220400e128581601809845448b1010611e5110081e2cc111480e0609f
  | 6, 49 => 0xac0919c0d024611bc332a914134c90680d1d4681602209073020b41cc3706818228094341902513
  | 6, 50 => 0x741007c093881a0141d120aa454100c8630100c27c0d24c1304c650a0c302c0b1c887025080dc09
  | 6, 51 => 0x74730241a1cc62010f704c1704ca8044561a82643c181bc51458442405d04038394691740817809
  | 6, 52 => 0x1e4134610409019025171542211064080021ec031a45d0cc6b02409414ce0a8cb0346b1100826424
  | 6, 53 => 0x980b074202e86d4648d06c1a2a8f714409044130dc1805caa014231e01331c38020631d0b507831
  | 6, 54 => 0x78652a00a02c024403b2047146c92084211a890070b62f45e0251a0602b06013078bb0604202445
  | 6, 55 => 0xac0024c2f1fc1c1ec443a87e11c7e2788002c35068094706908c5028cb40684c074cf4189830801
  | 6, 56 => 0x2cd71801e18445188b50bc3504d1e0006d078930681e0911911d1d060711686f148f9024202a409
  | 6, 57 => 0xe0014849d160810b5201dcaa2444b2501821034024c22e82003810010181941847c091f8521580c
  | 6, 58 => 0x2440248c01098120845a1acc2110021345d0e00802469068610e01a4700f2a808024df02c101e522
  | 6, 59 => 0x22e80e0246d2401c3cc110bc0209c121602200c21489250b413024033f4001d41e0cc0911124
  | 6, 60 => 0x1689b280000bc1207c910780202409184c91885a0a03524400028fd0040a0c00302526160e819481
  | 6, 61 => 0x8b213c8428c781c449384344a018044060c07100409194241ac090e85d024442f4020680949c1d
  | 6, 62 => 0x390b4542b414394070345e008790781d0102f
  | 7, 0 => 0x1324c4094c02b04c213992f4b92a4b413254540692c4212b4a929068b004c82024180680942009
  | 7, 1 => 0x3f92c0a8090a413500094fd3e2d93d4e13c0bd3a4ec094e8093ad394e1374d8134d5344a81319933
  | 7, 2 => 0x52401209380013b038094a40004d395212c11147255465141a50cb63f82f04d4450d425053808444
  | 7, 3 => 0x52c09394b6528820841d04d440bc6450c0b008225253a4f07c1444e1102f524004fc0004c1a52800
  | 7, 4 => 0x460094ec6d4fc9552c13538024614d5301a4e4514cd431c410460044f02f4e1080243b0009f4a851
  | 7, 5 => 0x50d494d0090115250d2a4e12a04d514ec024b13352009531504e410524130240a0054f1242f00409
  | 7, 6 => 0x50c000f844040093ac661c53f4accc228090295855d56531382f8931113e2555550d545212e15153
  | 7, 7 => 0x4e0e6024001147204c080400b0255f57938574954fd5c0f95b0255a5401303930004b60255900001
  | 7, 8 => 0x5913b1bcb6024450614b1f9634a95b005624a549394724fd5f58444024cc0000804d604b409520b6
  | 7, 9 => 0x3ad6752d494c4954d4130c566038820201d594421107227d182a869254794b46d04c090bc2f03457
  | 7, 10 => 0x24105a82e078095940e024fe228101114435c000242f0b56906882024b60895b4e4095a0b64c009
  | 7, 11 => 0x95496852c660213c5b12c0bd35004014ed384213650c0d0280004c1e208a62547d150b650d6b
  | 7, 12 => 0x204c75856f0a0710154c51c005116e0bd480614806009021441502f198010616d3fc13588185312a
  | 7, 13 => 0x1e5304d43e5a013111741154e2557351130004095c8023ac375c545308091f809004214fd7002565
  | 7, 14 => 0x5408a5c93a4e556025370244c594664a9641a40d009694a81e50c2f5c8544fc0157505111524fc09
  | 7, 15 => 0xb65209537d780bc1a04d430bcb65dd483297603410461751c4244c0aa53c020f9294d5473ad74
  | 7, 16 => 0x19975524824e8010605c569495d054161525e53b5413b209385a8b6080b6254df0852c0753e5d409
  | 7, 17 => 0x134134e95d5e8170f8b62b5612281a04c092a8c20613c0241a0a8450000822813000822080150c44
  | 7, 18 => 0x41a0bc0902d49039455395a4b14b04c134ccf75f0b60243b5ec010a0290bc1d51149060000255b
  | 7, 19 => 0x600180913f04c00024095a02f2d97f1e4e6114185d0090257e0257d515484fc950f8cc4a42f4e14c
  | 7, 20 => 0x4302f198e6604eb2a4244fc184d80004c1304c954e53806009039600050256d450056202d364c15a
  | 7, 21 => 0x2418068cb24c134b0eb0102f6183d0243e61400208136100911013254011100d198382ec4560d82
  | 7, 22 => 0x24104201a024440600119893520135c417200091c40a0a9330242602481005304d8092a86256d30
  | 7, 23 => 0x74101ac666252c02444208942545806093308200258802413184095242f0248704c934e41861c02
  | 7, 24 => 0xf95b024090618c4a84404d60228aa0d0021813962c010041304c2111064520c3061601998a024b9
  | 7, 25 => 0x1102f12d44545600218f2d8012d8134f00a0f80e00547024211c4131140b638a9575331998d00066
  | 7, 26 => 0x61734e0fe4fc71601524e809004604f03e2a8442555d014096442f0255b4fc81199780bd9052108
  | 7, 27 => 0x405485215d5953f0053a0bc0926586198661b53c4a55d4fc01024440212c4b0012092d02c0025409
  | 7, 28 => 0x4e99565138078820002f4cc2f420091100064d750393c0c15a2802f5a1651a4714e81a0799202409
  | 7, 29 => 0x190090693a4ecb12ec090200b52148004eb521490dd432814d1ec1a56d5b0bd2904d700855b2f449
  | 7, 30 => 0x1445286619c000dd7d20809461310253b061960253b034220258b0dc2f02547024004f84502418
  | 7, 31 => 0x6612a0613d3ac09024094d07e421760381365c2d2542b56c101140d2d8010815b0108a0680409871
  | 7, 32 => 0x34b64a8130b5854ccaa5945a11409025994ed575e13819801011444d150208095f42f511780013b
  | 7, 33 => 0x8220813510eb0080951cf702409025750dd780ec420013b5f41804ce5024925c013539446684d
  | 7, 34 => 0x66c61020e6254130212c02d9e67409670951882f0981a0156100013444661981a060b60259b56d90
  | 7, 35 => 0x51c00198551695d398010601304d564ed184fc130753e1142f1118650d430744457c640406700018
  | 7, 36 => 0x13546013520295756567cb62d844041496655d11008500182554904ceb0241d4fceb0355b0612e
  | 7, 37 => 0x2409004180f9350993e000242548a010b600543168093ad6d420666810811185254ce228230a847
  | 7, 38 => 0x56c2f0841a0252c254025104942009025a3110421101327c181c41322d3b0f9394ed38689a152161
  | 7, 39 => 0x249519844190cc0257f4e018075620418502d3357409024445744b0bceb04c0911189520b6040b6
  | 7, 40 => 0x382f0214404da4574cc024094fc014d813014820013c0bc2156c00198015840155d432094c1112a
  | 7, 41 => 0x4d4b2554726d3802c090bd3f0241339844520134200104d2e4ec1804d2a4fcb655c13588784a976
  | 7, 42 => 0x331a269d6169801254135901d5746f0ad292d81850c420243e2a8090bd083984504da50bc0b50c95
  | 7, 43 => 0x648e64d1815113402d380018a0242d0247202d3f069a86495b0900104da207813568091514f00536
  | 7, 44 => 0x6b4660f93e4f944025926b118028090613404c1a061ab02543254092a89504d394b4bb2d8096a9a9
  | 7, 45 => 0x4e1356b80904c015255d0255b02409024184ed3402d340bc09510092555b0991852430025641980d
  | 7, 46 => 0x4198001700208a57c09161304e1651d828584610693902db04b5af4d009024184e534060130342f
  | 7, 47 => 0x4c6969c210bdb36c8441143e6c544661731c544110950000d641302d89f04d39024130254e0246f
  | 7, 48 => 0x24544b0440695b024004f8180bdb44219804d3b0001a19d5a4d82f06138024006688156c4d06810
  | 7, 49 => 0x4d2d111354a9b6639b50918020898024096059a024010bc210857004c240a00b0913f460005119a
  | 7, 50 => 0x54b199b9009b86dc3e670090f9745852a0256811095040454f0951a54350d525a19c6680826092
  | 7, 51 => 0x6f4090bd3356c134e4090059c080136f0540252904c2008401001500a81351013060136ed3f6e809
  | 7, 52 => 0x253a0242f0bd6d420093ad381881e4d0003dc095909516138108090608a55d354a8444e5431cc2f
  | 7, 53 => 0x4a9bf1f934229015201a5108f024c94a4134d96d089301bc210846704d1b5853406013255be2f538
  | 7, 54 => 0x700956bc674a1343a12b069436d9905a813110092d96d5106b11136229495c04404c203308220809
  | 7, 55 => 0x4e428005c44204e15000024240d0b65f5c350c4433001709c16702f4d138514e6024652095b06813
  | 7, 56 => 0x241825447040000055204caa008104e000398e6110f75393804d5b061341a53b71585524b625536
  | 7, 57 => 0x3083e2d81315c1d4e818000930241a4fc95420134793659d080253e1c5390043b0902f5100206000
  | 7, 58 => 0x5bc094fc80520b64a51f4e066510444b0240254b1504450c134d84404d2a024c1011a2110024fc18
  | 7, 59 => 0x198181514b2d9855115b71d300042f04ceb2040b718090602f1c41a51482084134f813009404200e
  | 7, 60 => 0x900d575c9520082895a330950040104d430242f5cd851982d07930510b604c2a72143589a764018
  | 7, 61 => 0xbdad0000804d2c5d936729ad1300a6e094115a702418520130255d61ca34c02b060094e1086b55d
  | 7, 62 => 0x6071004390bc445a1381c53b2d8b6524080601a5a1ad0040232095110e61240a524441b55b02400
  | 7, 63 => 0x2f46704c2f588125100156dcb04d8702409558126080d02508024445253e0240b0f81820844060fe
  | 7, 64 => 0x5a0b60bd2c4fd5b0014b73009025602d944198090241e69da70601304c674e81d1101802c0255d39
  | 7, 65 => 0x4a418110820616156c04734a90040958808574095c01a1118e1c4a606938209441bd432b0444d800
  | 7, 66 => 0x136393d54042025394cc101e536569ce0253304d3922986025441518e16095090eb5314802538
  | 7, 67 => 0x19c133997839413198955815b07d6873dbc00157110b611409061486c9654cd5d11538025396f0cc
  | 7, 68 => 0x1360053361548190174c1d06f0092293b4b09551000461294e54357444000010ec0b02d2a0241f
  | 7, 69 => 0x4530020002d80900130618012095d0bd2e04d3b001d2025437446e0246604c014d1444a54a4c108
  | 7, 70 => 0x9139198004cd8b12c0104d084c1330bd08060680f92a588eb0f813025391a47161d430240b4a445
  | 7, 71 => 0x421395d95b004d80f9d3531400001306139025a24b0690112d52c1300409024090b5894fd2a55d5d
  | 7, 72 => 0x50ceb4a956024b64e00911d3e091cf66d29004130c47100444008134e409068d95001321d083ad29
  | 7, 73 => 0x16f5c1620f944614954b93b04c9f060713ad430e4950744750c132d9855741e024824a4092541d
  | 7, 74 => 0x5212c04c450bd49000564c02f57445531b84b4300252c2d8470007175409199d4688185206951000
  | 7, 75 => 0x4d482a80911018110086bc0100968000eb6142b56c18061d7420b66e0cc04c084e40802409461d6
  | 7, 76 => 0x4c0e3309952974551486892d520ab5c09569d3b0882f6e044084214e148038eb0f13804c020255b
  | 7, 77 => 0x2d8045d0eb4c15b50c0152d485253a1cc014d4093315b0255711409004675f97456c0900130760eb
  | 7, 78 => 0x76d3b399432544515009060007692a0008256c0004d864ed2660538111430258502c95024137655d
  | 7, 79 => 0x82020131b4104fc394a908589380242f0615d548820001e50c180044404c394e1dc04c1a39801
  | 7, 80 => 0x395904e0131848250c3955d492d895248950dc71561080cd3903409031350b409689380240420810
  | 7, 81 => 0x7788a4e5dd0201d4d8eb02543068444fd18114080a4444a9ab060130bc3b198580355f4a8824b009
  | 7, 82 => 0x2464420095756f06095574b62d80556c28520136e1e01355d0000964044071df4d15d0082f0154c
  | 7, 83 => 0x78538420135207e19866594580040134c134a8014ec0b2d944074136f01a0241302c2f1101802549
  | 7, 84 => 0x4cd30024b65214400148468450bd3804d46020133e4215212d024790240b078440612a0240861c2f
  | 7, 85 => 0xb4134a48a0115b52482520b6010011101356dab78c00235e25c009191481100950d3b56c2f52c1a
  | 7, 86 => 0x790442095b098ed330b65689504c2a208091f9741993804c620244d5205e0253b0244450d495d12d
  | 7, 87 => 0x4d494a8445306b56c1022895111310806f208135bcc229c2f4d962524094e13f1812a208134b13a
  | 7, 88 => 0x24000002f2081804c610246c04d4404c217941319d486896d02444069e1000090001d0853300557
  | 7, 89 => 0x7a108331904d4180241a005e70bc09208cc0bddf2540804c187993458821024eb0989e0bd2966813
  | 7, 90 => 0x399300250852c00308a067144188544fc094a5a72d88239957618447a4130246b04c58575344e893
  | 7, 91 => 0xf80b025654b4015747156c2f0253c4ece64d12a521ea04d7e585494f95b0241a585432740106939
  | 7, 92 => 0x4d496c9084e0001cd4b208b41cd384e45a0bceb6494902464061341ad3e208e904c174e40204d43
  | 7, 93 => 0x7809421497b0660240962d8604d495f53951024001eb0241a040240247304d445b40950c1302533
  | 7, 94 => 0xbc09248b64b0444a9335c40053c184ed3802409209480a066009365308119000540137b57d1b400
  | 7, 95 => 0x548660bc244fc3700149209705847902409514184ed810840950c107b9362a4092540104c2b5395d
  | 7, 96 => 0x2d9381140b4ec090254c4e418588180246206148574377c0047bc184f08a0bc09060002d8214a818
  | 7, 97 => 0x6acaa4f50850c0e010174e0133dd084fc094e83156d734609502d4c0013b7c4024fd3c04cd7510e6
  | 7, 98 => 0x5241d524090f968008000240a060440bc2d0600903c7e3301e0613c125502d8820c130110207c837
  | 7, 99 => 0x3ac092d813528c24ac000bc024a82652d340258b4fd49060092542a0040104d380242a5581e00548
  | 7, 100 => 0x7824061f10bc090613652d490242f688084202c0257d52d5b12c2f02409060443317e0dc9504d3b
  | 7, 101 => 0x475860245a0040100009084950240917c710689563809011380200911409024002081827c8f04d5d
  | 7, 102 => 0x228302f409025bf6414b6bd3f4fc2f4ed5251095001f20398b4d401589f302c13108180014402536
  | 7, 103 => 0x50d3f0bc000055f398136bc613c40b2d9612a41a51c2307426091295c4440255d024135d0000bc10
  | 7, 104 => 0x254a091475004450ce64e0130114f7d4820880952009050444e84d399f44e444254210254400067
  | 7, 105 => 0x111432a957004b6510705741a2293b2a8134ed4f1c57e1901302409461430212c4f80904d300f818
  | 7, 106 => 0x50c3e52c3e029a2111382555b724fe0841802587209621a5430680904d481a4b6024661c93f4b809
  | 7, 107 => 0x4d82453c44468090695d52d4402543501a2005384e9f64e41d4e15b198440755d55cfe35c9502495
  | 7, 108 => 0x110614fc450001d024134e01a0046956d34330094e570524352d13b025620217404d36061f712c09
  | 7, 109 => 0x25184ec092543e00171004b4005431c4f205401110b60248204c660240a02d440395f50c542d0b6
  | 7, 110 => 0x618094a4714d82904d613f9f95a12c2d80153409028090253b1102904cbd7e15b4d9385746d254cc
  | 7, 111 => 0x61620600942138115895115256d49025362d81e2081e5781a024440f8094f8b60d0244213811082
  | 7, 112 => 0x614b0c4092555b025444cc1335c1302409585af04c0900000038260040904d382d80004da22082f
  | 7, 113 => 0x1e4d74ed3a074097e8954e09269cc3000b61140906d5d6007e56c0b06069110314e9814d8d76bc01
  | 7, 114 => 0x7f56f7f15b4cd3f4c0130257d0008256c824d92e1093806009255347ec440edf30243161c64420e5
  | 7, 115 => 0x2a82103869110130bc4847165040eb110134e40b0e5432552973800001fe068092e40950ca004c0b
  | 7, 116 => 0x1bc2f0002f4e4135912a0613a56c09000000040000464025433980d50d6f4a4446681e3f81a1c458
  | 7, 117 => 0x4e0c2600137cd434e54f110094ec184f02f204440bc440280b0002f02469110220242f04caa22810
  | 7, 118 => 0x80548061fd5ec092a93c7cc095a0094e93a000950840b2d818000131115d801a05753f51020625ff
  | 7, 119 => 0x2291a04d3f0f8b60614c04c005200927c04025f32d866008953ac014dc2f04c440bc001c4b602409
  | 7, 120 => 0x4c284c00e0241300009080092d8094e018254000053a56d4c2555d0080124c0d1755b4207506044
  | 7, 121 => 0x90241d228000f08a2548206044024914d1341115b56c133ad4950c4e5c108254da2a83400136
  | 7, 122 => 0x2092c5a013080710915f4b9740241d56d4b112034c4090bc130242f0612a396025d0091900904c2f
  | 7, 123 => 0x5d0094e9344e5305917404c004ed2c1115b5f40020813331294e06902504228010208d4d97102604
  | 7, 124 => 0x4a401280950242f1a8215100903418669744a54d00138110442592a208134e018068090860681482
  | 7, 125 => 0x4b8f704da750c830d1291451862d334ecfe04c01001085d0205755b3300405c1866c712d8eb2a418
  | 7, 126 => 0x2213b04d080bc340254c0b42f04c0900845098660d13904d2d0609e025730bc644d0130253f1355d
  | 7, 127 => 0x853b4f07e50c0904d3e5bd7d009344e4280d20964009422080017d57409578a6510fe81c5a4198b
  | 7, 128 => 0x5b5365218702565525441bc186b52b8355d5480004d295202d6700902d4e8320b2560a3ac5804013
  | 7, 129 => 0x4c13b4e4185844b7e5654a9824a4001901a4a918190131160f229524ea0e04d183dc0019018020eb
  | 7, 130 => 0x5a1764e0fe00430510010240002c62151290601300495024132d8a0520091c94b4ed3b748954ee10
  | 7, 131 => 0x401e0256502418511406e41352813600853986f0253e8455d005081984402989068090392a28134
  | 7, 132 => 0x255d060824a92904d4b4d0820895b549524ccb61ac9506956309484cd7d069440842a5f409084a0
  | 7, 133 => 0x4e100bc0b3ad480613b0013f0602f024012c80b04c00568131117e534e64d8006ad4a208bd1115b
  | 7, 134 => 0x686902444254130901305c1d2540b42095011484b5082082652d080253402549398094200a4a533
  | 7, 135 => 0x5d4010257d0254304c094cd34068094e97242161398eb074090600d54149528ef1a5ab4e4cc06938
  | 7, 136 => 0x90bd3b111855240156d8b4b00150c8a2553404c1311129034015d04458410124090a08a7015f
  | 7, 137 => 0x520954e046110444d0eb4d0094a809420134e402024134a86657c3b5115a4d46139401068b64a508
  | 7, 138 => 0x5908a4c56a6bc0b53566461654e118524080257d4e009255394c54b0258611143
  | 8, 0 => 0x110005880084c6706000619431113a006120bc2f110130bc2f0bce604c180002f110004a97d09813
  | 8, 1 => 0x19c264d170000004d0b6688180012c04c9542013025524e8261116206044000b6110090016209826
  | 8, 2 => 0x2f0bce6098004ec2f4e215000260042f4e0090bda756d346144456c2f3ac098500904d650988a
  | 8, 3 => 0x4002546609a126153b04c0085c443ac09110130002f024fe04d430bc440bd611112e0042668a16
  | 8, 4 => 0x110950021969c0985c260bd3b1115b04d434f8182d8001121811218110180bd18024094d80911026
  | 8, 5 => 0x24014e6131102f0402650c09110003f826110005d018549860080004d864fc44024130242661809
  | 8, 6 => 0x4c130241a5f409330134e8440bc264f8134e2140002f0bc09025181104455c01848090be1a04ccc
  | 8, 7 => 0x53f1100904d3a000820057000000860000bc21000134e15b04e1886c4408444112180000984800
  | 8, 8 => 0x1113b000138541a04c09229435940956d3402466254445113f399081100004c094fd334ec0909844
  | 8, 9 => 0x54826024440bd62870003f82f2d95a868440054c574130bc440012e000008680086844025380bc09
  | 8, 10 => 0x4c2f0042f0be170bc135d0095300904c4404c440bc0122918110000244486c2f569a74d04419c95
  | 8, 11 => 0x11133110134cda20bc00098b6209330613350c0087444208440bc2f2081354a16864670240064000
  | 8, 12 => 0x9844000090bc008540985c000bc950be15000444e21556d34000001113461426068eb001344c12c
  | 8, 13 => 0x1113650e1251066530268482f024445314b85e120bd4c004264ec2f0240906044859490242f4f044
  | 8, 14 => 0x510000bc2f02426024261117d0013e5d02f56d3a000130995069c440057400214001745c0260bc09
  | 8, 15 => 0x9930849680001804c134c000111655f40086c020254804c4409a140995b568091121d0f8440bd3c
  | 8, 16 => 0x51e1b068268613a0048a1100904c13000820bc2f5680000026110950bc134e530111083313b00013
  | 8, 17 => 0x50c001102604cfe0008a0012c4a401110264b95b098cc25401870002d8264221d110954e00902538
  | 8, 18 => 0x4cb65c0445412e0bc0002426874130011854044024095413819d5b04c260bc2f0bc095482f0997d
  | 8, 19 => 0x111186155b09866110eb84800520e68653c04c0085c01025654f12c688446893c024fe8582f04c00
  | 8, 20 => 0x2082f1113b0688254a194f94304c13026164b4092080161800854440bd4352044024010254800548
  | 8, 21 => 0x41385c2f0253e1101304c2f005a704c0051d2a0993451c130bd472d8820252e004641994c84809
  | 8, 22 => 0x110014e53a61444026181104400444098130053504c138480911009110445242f0bc132d9444e409
  | 8, 23 => 0x53b000444e57004c2f0244411001040094e0005961b0995b0be190bc440255a00000000cc04c44
  | 8, 24 => 0x8792c0244456a132d8670bd705f426874954ed4302614024091102604d65110e6871470002f02409
  | 8, 25 => 0x254800218024265421602421860441104469d85002183ad43548952d81356da23984486c2f00444
  | 8, 26 => 0x110004b93e024000012c04da74e044111442d93b0061d2d88a110261980084809000003304425612
  | 8, 27 => 0x84d4302613004e60242f46216068442280000044000444b000870820004404c13870fe870440995b
  | 8, 28 => 0x198000001385c2f04e1e4e6194202f025621121e1102f0bc13002130246687a120bd3b0bc0000000
  | 8, 29 => 0xbc2f1100004013869380040050c2f5200052148098b6111480040904c004d0133313e04d4402409
  | 8, 30 => 0x5c02f86c00110090261404c090980904d5a000010bc44
  | 9, 0 => 0x1102f11000000440000011000110260002f0bc2f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 5 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 7 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 8 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 9 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 10 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 11 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 120 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 741 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 736 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 741 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1443 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 1440 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1443 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 411 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 411 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18446480538803376384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126499__k11_aux

theorem PEqualNP.Outside.V_meta_126499__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446480538803376384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446480538803376384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126499__k11_aux.upper, PEqualNP.Outside.V_meta_126499__k11_aux.lower⟩
