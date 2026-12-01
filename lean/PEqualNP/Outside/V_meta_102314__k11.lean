import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102314__k11_aux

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

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfcccfcccc000c000fc00fc0000000000fcccfcccc000c000fc00fc0000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfcecfcece0a0e0a0fc00fc0000000000fcecfcece0a0e0a0fc00fc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccffffc000fc00fc0000000000fffffcccffffc000fc00fc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcecffffe0a0fc00fc0000000000fffffcecffffe0a0fc00fc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (14, 46), (14, 78), (34, 42), (34, 98), (36, 44), (38, 46), (38, 102), (40, 42), (40, 44), (66, 98), (70, 78), (70, 102), (74, 78), (74, 106), (76, 78), (76, 108), (96, 98), (100, 102), (100, 108), (104, 106), (104, 108)]
def r1sG : List Nat := [10, 12, 14, 14, 34, 34, 36, 38, 38, 40, 40, 66, 70, 70, 74, 74, 76, 76, 96, 100, 100, 104, 104]
def r2sG : List Nat := [42, 44, 46, 78, 42, 98, 44, 46, 102, 42, 44, 98, 78, 102, 78, 106, 78, 108, 98, 102, 108, 106, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [41842750939690, 114410619022378]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07f0c78c1e6cc73807cdefff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7eaff7e7adbf6dd7396fddefff928
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 42), (11, 43), (12, 44), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (34, 42), (34, 98), (35, 43), (35, 99), (36, 44), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (40, 44), (41, 43), (41, 45), (65, 69), (66, 98), (67, 71), (67, 99), (68, 69), (70, 71), (70, 78), (70, 102), (73, 77), (74, 78), (74, 106), (75, 79), (75, 107), (76, 77), (76, 78), (76, 108), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (100, 108), (104, 106), (104, 108), (105, 107), (105, 109)]
def r1sG : List Nat := [5, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 65, 66, 67, 67, 68, 70, 70, 70, 73, 74, 74, 75, 75, 76, 76, 76, 96, 97, 97, 100, 100, 100, 104, 104, 105, 105]
def r2sG : List Nat := [69, 71, 42, 43, 44, 45, 77, 46, 78, 47, 79, 42, 98, 43, 99, 44, 45, 101, 46, 102, 47, 103, 42, 44, 43, 45, 69, 98, 71, 99, 69, 71, 78, 102, 77, 78, 106, 79, 107, 77, 78, 108, 98, 99, 101, 101, 102, 108, 106, 108, 107, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [42946557534762, 83886770760270, 82631131998818, 115617908796458, 115772123655210, 115514410157356, 77030899198542, 37702404034090]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 42
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e1226a211fffd61a5a8399
  | 6, 0 => 0xc5c33eadb8d61784a8f916899afcb9169a709986995f5a8e89f38508864395827df3ccff7401a965723dd47171347ed7704ef00d6e6b365e6e24c9856d3c2d286bd49741691f10d85e5363c95c8c93235b2ea9d54b6feba84a9106df49331d914701a5d1459a9f663d226d743c8c00133bb6c6f535f5d5c83506198d2c92a790268357e71b6d42a21a971b4c1927e8961762f5481700baa20b67a0b808037a6b05052e5e03679b17
  | 7, 0 => 0xe50ac2afd9e66a7cc742b862c63cd4e3b0028674acb924e59bd58270825c72ab8166842f7ef30aa07974cc85796ac1ab6bd4974164cd91344ec968ed459ad36639b575da2e54f1832c92a790204bc7c71c7fdeee1a971b4c0ff5fcaa0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc000000000000ffcc00000000ff000000cc000000ff000000cc00ff00000000000000ff0000000000f0f00000f0f00000f0f00000f0f0cccc000000000000cccc00000000cc000000cc000000cc000000cc00aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ff0000000000fcfc000000000000fcfc000000000f0f00000f0f00000f0f00000f0f00000000ffff000000000000ffffffff0000ffff0000ffff00000000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccffff000000000000000000000000
  | 0, 2 => 0xaaaa0000aaaa0000000000000000eeaa0000eeaa0000eeaa0000eeaaf0000000f0000000f0000000f000a0a00000a0a00000a0a00000a0a0fcfc0000fcfc0000fcfc0000fcfcc0c00000c0c00000c0c00000c0c000ff000000ff000000ff000000ffffff000000000000ffff00000000
  | 0, 3 => 0x33330000333300003333000033335555000055550000555500005555ffcc0000ffcc0000ffcc0000ffcc0000000000000000ffff0000fffff0a00000f0a00000f0a00000f0a0ffff0000ffff0000cccc0000cccccccc0000cccc0000000000000000afaf0000afaf0000afaf0000afaf
  | 0, 4 => 0xfcfc0000fcfc0000000000000000ffff0000f0f00000000000000000fc000000fc000000fc000000fc00cccc0000cccc0000cccc00000000aaaa0000aaaa0000ffff0000ffff5555000055550000000000000000ffff0000ffff0000f0f00000f0f0f0f00000f0f00000000000000000
  | 0, 5 => 0xffff0000aaaa0000ffff0000aaaafff00000fff00000fff00000fff0ffff0000f0f00000ffff0000f0f0fafa0000fafa0000fafa0000fafaffaa0000ffaa0000ffaa0000ffaaffff0000cccc0000ffff0000cccceeee0000aaaa0000eeee0000aaaacccc0000c0c00000cccc0000c0c0
  | 0, 6 => 0xff000000ff000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x7102040500610304051440c20406
  | 6, 0, 0 => 0x1c40a241358040a6c90406010284681658040a25834060102893405d804042414406007284241018040a116240601028904d018040a54950060102934810180109051300601028f109058028e109040600a24134c01802ca1090486
  | 6, 0, 1 => 0x10944241018040a124040601010951101902840c1019702340a1090190144242040700a10904c018040a109022601028950d018040405f4406010109791018040a84906060102817cd018040a25e34060101094405d8041d1020406
  | 6, 0, 2 => 0x102413510180a8a1030406010284a49018a144243040700a10978c018040a12804060102842419d8028424c017601028424199804061090406
  | 7, 0, 0 => 0x102842410190285109040742e28424101ed40a109040700a10904c0190284241300740ab0424101d0293109040742b28424101dc40a109040701010905101902842417c0740a10904021c040a241340640a11524101ea40a1090407
  | 7, 0, 1 => 0x40a10904081d0284241030740a10908101d074a109040701028425e01902a110904070102842405daf40a1090407
  | 8, 0, 0 => 0x40a1090406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000003fc7800f007803c0078cf000003c000000e383c03f87f300000003c7800000780000078cc18643733666bffffffc000000
  | 0, 1 => 0xfffffffc000000e000003ff800f1c7c3fc0780c003fffc0007ffffffffffff800f03fc03c007fc0007bb83c7f8effc0000000000
  | 0, 2 => 0xc186434000000c187c373367ef00380000007f000000003306630e3fbf83fffff00003803c07820fc03fc3ff803ffc0003fff800
  | 0, 3 => 0xfff8447c380713e79bc8cc9994f03ffbbfc7ffe0000003ffffff00380003307f3ffffffc3c7f8e0007bb8000000f1c7c3ff37e6f
  | 0, 4 => 0xe3fbf8000000fff83c0000000003f8000007fc0007bb83c7800c186437ffffff3e79bc8000000ffffffc3f87f30e383c0000000
  | 0, 5 => 0xffc6437fffe6bfe3ffc3ff87fffff83c3fffff3cfbe7f73fe7fbf1bfc37f367ffffc7bbbffff8ec1864373f7e6b00003803c7f82
  | 0, 6 => 0xf03fc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfce522bfdfabcf837903d5afbcf825003d5aabcaf3afd6bf87f354c52297c7a8c5017901542f8cc38e4f733666bffffffc2a5543
  | 0, 1 => 0xfffffffffffffffe522bfffabc50c502940780c001add4000543ffffffffffffff83fd03d5affc54d7bb97c7f8effe52282a5000
  | 0, 2 => 0xc38e4f4224443d39fdf7776fefa83ad029587f0830a4d6330663fffffffffffff0412b903c078207c02fc2a5003ffe522bfffabc
  | 0, 3 => 0xab284468380713c71b08cc9994fcfffbbfdfffe0000003d5aabcab3add6b787f3ffffffd7e7fcf54d7bb8285502d3cf4ff737e6f
  | 0, 4 => 0xffffffc2a5543ffffffc2a5543f83fd03d5affc54d7bb97c7f8ec38e4f7f7eeff3c71b08081100ffffffebfd7f3af3afd42a0543
  | 0, 5 => 0xffef6fffffeffff3ffd7ffaffffffffffffffffefbeff7bfe7fbfbbfdf7f7effffff7bbbffffbed7cf6ff7f7eef54d7bb97c7f8e
  | 0, 6 => 0xf83fd00000540
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 6 => 13
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf0db5112ecdc5c7cb0028674a7de80e09bd582708c118b398166842f78edba6957fb54d944fa0ee941f785613de918e40f753495
  | 7, 0 => 0xad042f439ce3352698d72b3f36d61ca9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 42 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 42 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 42), (34, 98), (36, 44), (38, 46), (38, 102), (40, 42), (40, 44), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (64, 80), (66, 82), (66, 98), (68, 84), (70, 78), (70, 86), (70, 102), (72, 88), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [10, 12, 14, 14, 16, 18, 20, 22, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 38, 38, 40, 40, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 64, 66, 66, 68, 70, 70, 70, 72, 74, 74, 74, 76, 76, 76, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [42, 44, 46, 78, 80, 82, 84, 86, 88, 58, 90, 60, 92, 62, 94, 42, 98, 44, 46, 102, 42, 44, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 80, 82, 98, 84, 78, 86, 102, 88, 78, 90, 106, 78, 92, 108, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [61702746810924, 77095575366222, 110184033308770, 81605658815530, 81493651902542, 77198248267874, 41842750939690, 83881653709390, 114410619022378]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 9
  | 6 => 74
  | 7 => 39
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xda2062cdcebed6aac5867deaace438e976e0eaaf6be7f85239ae9b421a8e7d4c16bc315a
  | 6, 0 => 0xd7e219fbd53f521ed37497c9cf097fc5cbfd79a1cbfa0de6c9dcc0d1c0e5ddb8bc4e4a5fbc2eda11bba866b2b9965a73b8444e32b05481f6b03bfec1affe837bafdfe764ae5a0ed7adb1ba19abe7c392a83a19d8a44baa91a419e321a1ca295c9c613c21950589cf8eac80a88bcd310f89e759d38870eb768329b9df817553a17bbf91bd78a8109f77c76deb74da41bc6fb17db66b08504c6806fd8b672c3e165de93095556cd20e54a75818545b1f9352bfc12f5204903b4a0b1adc4900c2cb47d0e34d449e8a5c365b98903376c0a4321fc6b12f2285752cc3c1982a34e82729bc494725e0acf8233de51b1f376cbd0be9289f0794ed70025151a70114de3f
  | 6, 1 => 0xfdfd1678fb022fcef696dadaf1c05751f0da0ac0ec6af062e399ed5fe0379701df64ab5bde441b76
  | 7, 0 => 0xffa47019fb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f99f0900429ea5623e9629d1cc8ed503768a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed160b05f565f4485974d54fdfa4900c2cb45cf79b544996c483b20f4e134e3af232faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000150015001400140015001500140014002222222222222222222222222222222255550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414140000000014141414000000002222222220202020222222222020202055555555555555550000000000000000
  | 0, 1 => 0xaa88aa8800000000aa88aa880000000110011001100110011001100110011002a802a80000000002a802a8000000000505050505050505050505050505050508888888888008800888888888800880155555554000000015401540000000002800280028002800280028002800280044444444444444444400440044004400
  | 0, 2 => 0xaaaa0000aaaa0000000000000000000155555555555555555555555400000002aaaaaaa800000000000000000000000545454540000000054545454000000008080808080808080808080808080808154015401100110015401540110011002828282820202020282828282020202044444444000000004444444400000000
  | 0, 3 => 0xaa00aa00aa00aa00aa00aa00000000000154015401540154015401540154015400000002aaaaaaa800000002aaaaaaa80005555000055550000555500005555aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000000000000000015555555555555554888888888888888888888888888888885050505050505050505050505050505
  | 0, 4 => 0x8888888888888888888888880000000155555555111111115555555511111112a2a2a2a282828282a2a2a2a2828282850505050505050505050505000000000aa88aa88aa88aa88aa88aa88aa88aa8955555555555555555401540154015402a802a802a802a80000000000000000055005500500050005500550050005000
  | 0, 5 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0000015554000155540000000000000002828280028282800282828002828280050555055505550555055505550555055aaaa8888aaaa0000aaaa8888aaaa000014001400140014001400140014001402aaaaaaaa82828282aaaaaaaa828282855550000555500005555555555555555
  | 0, 6 => 0xaaaaaaaaaaaaaaaa888888888888888941414141400140014141414140014002a002a002a002a002a002a002a002a0055555555555555555050505050505050a0a0a0a0a0a0a0a0000000000000000151515151515151515151515151515152222222222222222000000000000000050405040504050405040504050405040
  | 0, 7 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155551111555511115555111155551112aaaaaaaaaaaaaaaaaaa80002aaa800055555500555555005555550055555500aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a015541554155415541554155415541556aaaa2222aaaa222000000000000000050505050505050505000500050005000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40d44c0511231001440d1400510f30e014434c2c0510a245014710920051c418501440c20405
  | 6, 0, 0 => 0x712230585801c480c14060040cc65d01801cc15e017600711f305018068710c15e60040c561d01801c324501760071033010180687103245601a1c330571801c46c914060070cc6405d8068710331960070c56005d805840cc1556
  | 6, 0, 1 => 0x281c330501801c40cc9c060040cc15d01809840cc40060043c330501801c40e5140600710390501801c40cc2c0600430579d01801c48cc38060040c915d01801c434914060040d430501800cc15c740600712224501806871033056
  | 6, 0, 2 => 0x286870cc1580bc434c14060070cc65c01806840cc15d60070cc140b9801c40ed14060070c561c01801c4b057806007ac330501801c448c140600710330801801c40d1140600710316a01801c40d9600602910308501806870cc1576
  | 6, 0, 3 => 0x710915e01801cc15e700600710331901801c40f417360070c915c01801c40f24c06007103158018010328c14061c40cc400c5c01c42453806007103b0501801c43197806007103c0501801c40c964060033057405d801c41587806
  | 6, 0, 4 => 0x1a1c40c561801c4305780600710317a01801c40c91406007103305e5801c33055f16007103e0501801c40ccdf16007103d8501801c4d4c1406
  | 7, 0, 0 => 0x1c40cc15901c71033054c070070cc1405d8068710330561fb10330501c7103c8c140798710330501d61c40cc14071c40cc140c5c710330540071c40cc15e01c710330914071c48c330501c7103d0c140700710330501871033053807
  | 7, 0, 1 => 0x1c40cc15d01c01c40c5600668710330501c710330501571c40cd30501c71220cc1407bc710330501e91c40cc14071fe10330501c710330214071c40cc140cdc010330574061c46c330501c710330502171fd10330501c7f040cc1407
  | 7, 0, 2 => 0x7103305600700710c15e01801c40c914060070cc15c01bf1c40cc140700710331901871033371407
  | 8, 0, 0 => 0x1c40cc1406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0003fffe0000038000000780e001dd866379ab400000ffc07ff0e0fe0380c1fc3c700001e0e00000001c066378233fffff00000000
  | 0, 1 => 0xe00003e6f60000007000000660de0000380c00000738781e0e78ce001c0066379837fc000e030000000e0000001e038007760000660d
  | 0, 2 => 0x3fffffffff8000ff000000000000700001f8f80000001c06031823380700e030660d1c01c07839823000000198d8000
  | 0, 3 => 0xe0fe0380c000007c07f1fcf80f000fffc0001fffffffff003f800ffcffe3f8f9ff3c00000ffffffffffe22799c8654b8c787e1f18731
  | 0, 4 => 0x1dd866360003fc776ffffe6ad1ce1e07e3fe338738781e0e0000e0ffdbe6f7febffffffe0307f0fe0fe000000000383800e030780e
  | 0, 5 => 0xfffe03fffffc3ffffff0000000000e0007801e3387f87f1fcff8fe000003ff37ffc380780e0300701ffe1e3ffffe33800000ffffffff
  | 0, 6 => 0xfffffc66379ab4738001e0e780e00fc000001f83ffffff1e0e78ce1ce1e00000000073f7e1f8ffeef001dd80000000003870180c788e
  | 0, 7 => 0xff0003ffffffc000776ffcdfffdffffffff01ffc383f80fff07fff1ce1e3ff39fffbfc7ffffff87f1001dd800000000738780000780e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff9113fffea81da3d106ab6fa0f253dd8e6779ab6492abffc07ff0e8fe43aadbfc3d720405e2e28062535d0e6778a37fffff954955f8
  | 0, 1 => 0xed9113eefea81c80f102894e60de89003aadaa81d739785e2e78ce253d50e6779837fe444ffffaa0748e4412899e03894f76399de6ad
  | 0, 2 => 0x924aae550157c3fffffffffffffff911255240001f64447fbfaa070425c060318233a2f10eab6ee0f5ca5c178b9a23894444399da205
  | 0, 3 => 0xe8fe43aadbfc3c5c06f154900f0006eec000157e1b6d54003f800ffcffe3fafbff3c000006ab6aa07dac2271988654a8c687a1d18731
  | 0, 4 => 0x253dd8e6779ab7fef76ffffeeaf7df5f1feffeb3d739785e2e78ceedffdbeefffebffffffffffffffe8fe4200015423a3d10eab6fa0f
  | 0, 5 => 0xffff53fffffc3db6d540009000858e4e17899e3397f97f5f6f78feb75bbfff77ffd680680a0908701fff5f3ffffeb3e492abfff6fff7
  | 0, 6 => 0xfffffef777dff5739505e2e780e68fc41aadbf83ffffffdf6f7dfe5ce5e050214321f7f7e7fbffeef253dd8442512a1339705a2e788e
  | 0, 7 => 0xffdbbfffffffdeddfffffddfffdffffffff25ffe3ebfbbfff6ffffdeefefffb9fffadc6efb5d987f1b77ffe552557e1739785e2e78ce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 17
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d2f2f7e6ce268448b6213bcd9cdf9a127829dace721a0e6b66e5fbe459c88df75370c2774d54fdfa447971ea2fe355b320b6c2f514e06d2410878fbf0bd32a63
  | 7, 0 => 0xce630649be7047f6a6db65159eb586be91edaff8407e1838
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 39 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 39 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 42), (11, 43), (12, 44), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 42), (34, 98), (35, 43), (35, 99), (36, 44), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (40, 44), (41, 43), (41, 45), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 80), (65, 69), (65, 81), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 69), (68, 84), (70, 71), (70, 78), (70, 86), (70, 102), (72, 88), (73, 77), (73, 89), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 78), (76, 92), (76, 108), (96, 98), (96, 112), (97, 99), (97, 101), (97, 113), (100, 101), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [5, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 70, 70, 70, 70, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 76, 96, 96, 97, 97, 97, 100, 100, 100, 100, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [69, 71, 42, 43, 44, 45, 77, 46, 78, 47, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 42, 98, 43, 99, 44, 45, 101, 46, 102, 47, 103, 42, 44, 43, 45, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 80, 69, 81, 82, 98, 71, 83, 99, 69, 84, 71, 78, 86, 102, 88, 77, 89, 78, 90, 106, 79, 91, 107, 77, 78, 92, 108, 98, 112, 99, 101, 113, 101, 102, 108, 116, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [82700118151266, 115685903323205, 83865215577166, 62797980248620, 77099885210190, 115685903192162, 83886774306126, 61702780365866, 38806210629162, 82597475274830, 82597463469127, 62806569593388, 59503656460842, 62910070139946, 83696953217102, 110253090679906, 82528756846661, 62789407091754, 73904464342087, 60607463041580, 82700119911010]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 62
  | 7 => 453
  | 8 => 407
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1cd5ddf9
  | 6, 0 => 0xf3cec7c3f24a7cf1ef7d8045e7ac0757e5ef5695e1afcd10df4548b4d3cfd406d12d4ba0cbdd043fc9b4237fc405e489c067cfb8b96108cfb8ab2dc4b702951db4807731b36cc8c7b1c02771b068ef45adf4fb33a7f6a02ca4a782bca48fed579d45752e9a023bb997f2084f942e5406941383c0907e80cf8e606cdb7d16b38f7a85ee0877b705e3722539c567c7125a594311d4591270ca568bc85c55f7e7d7533af72a4f4bdbdb4c360d794a722e714a219f00470c69ff454981f344e1324b3cbc73f7386e5ce63310a8c5309eb6542e475d942c9fd0ad232bf67417f6bf5a133958aa1052256b0e5a809d0de859b10863b3ff03eb20ac
  | 7, 0 => 0x22ee679720ae5540201b7f3d2014f6c61fb56d7a1fa1abf61e2997161e22fe391df8bd821cbc460c1c71e4881c0afee41a7a4d4019edad7f19dea58d19a3723618c57b8f182bcf8317ac9467179f56e015ff762c15e1007b15622a0e14e9bf2214a557e0146ac20b1451c20913f37072130d36ff12a9864311ed677b115dfbf910c2f505105286ac0f1eed950e34febe0d69f8b30c7697f70c7135af0b9a2f320b37ca8809b6b717097f3202089a90f10863fbfc085d631f080ed28007b3f6a50777ed7d0758499e06702c4b064302cb05386cf70508f76c04e3e22c04c8ed3704c274a20484cc9b047e33be02d6b59702225ac901d9bbc6010c7b6f00e34541
  | 7, 1 => 0x470c69ff4634331745eb763a4598f8e744a77520434e2aa4428bfec141dca50e4128b85840b9507d407c88213fa462ac3d45f12b3d459d153c1464d73b10fe533b00679639f0b0df386169bc36b1bf2b35ab76f534b1ebf2347ab70e342ef2dd341521d833a2557d32bf066232607e9c31d099fe30fdb59830e893b330cc821c30c187482fb9dcdc2fa440a72fa1bc442edfd7012e5b0b2a2e44bd4a2d3c4e342cc663a72bbb2e692ba14e5f2b41ce8e2aaf751729e3487528f4c9af28e7344627805611274327e32665a623265d7657261edfee2616ccf42604191425b8ea7e258e4f9925615580251ff9a0246cacb823a126b0233f954d2325fd222304fb0d
  | 7, 2 => 0x708c04e070509656703d20ac7024c8816f2fc79b6eb8d1a76e94f23d6cf2899a6bc734426bb9b00a6b34f9f16b12ba7569745b9667f50e0767a9caa9679d2e7c6782860066e948406566451d645d12ab63d7187c63d279b5630a18df6289c89c62270064607c51dc5fe2f2035fa1511e5f24d4995e21f32a5dfc1d035dd1ec855d81b6995d3e28165d378f395bf9ce315bc1c96e5aa9b19959a7643756b3e7e0563011c75476faa35428944e5410e65d53fe502253e2c52953a4f46553877f18522f72ed51fa356a51bceae650bcc399508cb81250833f635020cc434f7e7cf44e50438c4bf172314be803844be2eb4c4acb698b4a77870c498c6bec496638ed
  | 7, 3 => 0x983c5c4797457b0a9695d39b95738f3a95519d4a943f0d86928f374991d10b0191945fd990faa97290f0952e90dcb83e8f156fc48ebddac68e999fa78dc931fe89fc1541898c180c8973e9a488dc4f82884a06e788177ad2880cee8687c5dd098799327c8750cffc86e083368698f62586953e18856331c083e6ada883b3d1098395fa1283631c42822613d181a401858159c9f07ff077797fefb15a7f60b2f27f20a91b7f16c98d7ee2ae6c7ebd748f7e36f1407e0913087e01dd267d7f39fa7cc503b47cb06cc97c5a822b7b205a2c7a33cbf279f6d08479f31e1879a807f8786ac26e783dceec78273e627791050e7570a549746f70fc7241346f70e52afe
  | 7, 4 => 0xbd0920ddbcf52ed7bc6486b8bc346a2ebbc3745abb3418a8bace1b3bb979389db84bc6d0b7a1f54db76b1efdb754e947b5c72fceb5a4d64fb54488cab4cd11d0b3dc40a1b28eac9cb0c7f7c4b08d884bafa095e0ae500f21ae42d19aadf88a58adbefb81ad89a750ad3a037dad17eb54ac65e7a8ac05a4c8ab8d39dcab392a54ab2b35feaa1d5a1ca9be5ca7a9b0b1b9a84c7657a6971700a66ecf14a610798ba5ecd2b1a5df2d46a49e2640a46037bda2ad8f41a28f9fb3a17cfcbda1237ddaa0c6f477a08012299f4387189e57715f9dede79d9ddb5bdd9dbfc3e49d8b78239ca0039b9c1b8ba89b0e5f319a8dcbac9a8db0ae9a5d01ff98c5d58398c22cf2
  | 7, 5 => 0xddf1c139dda7b50cdd64e138dca5f28adc2f9540dc198727dc16dd87dba99926dae8fa02d9c529f5d9b4fd8bd79fc674d72631afd6cee20ad633f60ad40d082cd3d1b889d1967083d0f9b3c2d0942b99d06afef6d045cd86d0328d07ce7418f4ce2a00c4ce143b7dcdb5eb8acd88a925cd679067cd2dcdf1ccd6c374cc669e25cbc5e90bcb761153cb03894cc9b4237fc952a32ec945605bc89a8419c893a476c807e7f0c72e71cbc671ebdfc647bb61c61e73d1c56630fac55a2346c53766f3c5321e52c3455f8dc3246cf4c2ac82fec24e5a2fc1ef4465c1609695c0c99b53c0c4311dc038cd43bffe1095bf83f7c1bf7ad17dbf16cc31bd816734bd166e26
  | 7, 6 => 0xfb44f4a7faa06856f92d4356f905cab7f8b68fc1f8b26794f85763bff8458c3cf7f624edf72cb833f6819ca5f5feb24ef5ef30d3f5c84f53f5aa601df4dc82a0f4b52652f48dc47df4628877f417d57ff29d48ebf2967310f2467e6df209b1aff1ee5b8bf0f5b7c2f09c7637ef8121b8eefdf988ee9f484bee587d50ee0f2c2aedb1d2a7eab89a10eab46117ea4dbb54e9d2a346e8b96856e83f33b2e7216365e6e9c486e603d098e5fdd998e5ef5695e5abbc3ae52a800ee4d7559fe4a4eb30e485ba91e453c108e43165f4e3fe676ce3d9d697e3240b5ce182e072e11b01c6e02fe6a6e02ea024e01c9ac7dfc005fcdf1f8867df108b66dedfcd84de50faa1
  | 7, 7 => 0xff71ab92ff5f3e72fe2600bafc792c06fb48fb2e
  | 8, 0 => 0x28e43b1e274bc9f62617efd52603f20d25b8ea7e25050bbd23c8f7f120e76f1520d53b2f20d44a15209f67772073dbac1f233dd11f1de2f31dedaf2f1d6cc1251d29cf891cf51ab41b5837d81b23c1681ac0a6871a512f1a194af0fa19056fde1795e89715ecdf7b15dc6f6415c9f8f41526407d14e4c63814a557e0143b447a13e03d4013525e141203cd3d11f56dd811a74fbc1134d98b1133706110fb98ac100673930fccaf800f3fa5900e0815b50dadfa5a0c5d09e50c0d30c80bfe0a830b8bc3500a1fa6d609eeb98e09de22d109362f25090539cd089092cb0833f08107db97c8072f7f9a0449746d039fa6b50207384501203cb5011ae94c00274461
  | 8, 1 => 0x5628883b5627727b54faa4b652f4ce4052d9dbb352d7e4e852c74340528778155259d3f651b693ab5169f3c24fd860234fd5168d4f47666b4ef8d9b44d625a1e4d1f0d0a4b7de2204b68370a4a46c8134a3e1242493fdda94884a17c485d335647b97a1f479eb2bf4732c7a14719203d454ab35b451c491b43007ac44210a9cf41dca50e41a5e610416b83fa4129e34b40fbaa5140bb73743ff68f7c3fb6052e3f6bf1183ea9d6383e95daab3e8e344a3d5b38783cecc7523c82caf53c1a0eb13a5d6d8d392c4c5d38b598033758d8c136703f8936650291360b263134f24128342ef2dd3157935130ef0df92ecb0af82e5ad0f42de250752dc2dfc42b1fd485
  | 8, 2 => 0x7d7af2fe7caee35a7bf5a68f7b560a617b4f81ea7a915ed17a7d5151796de2c779413ee278bbf1df789c2ad6781bbe8877e7dc9d7761408c775fe21d763302ef75ae762f757c98e9757993917546e97a74b531aa744b2fc67432ac4a737e3fee709f29e06ffb47d66e9f6f316ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86990f250698745fb679d2e7c6633c4bb65a9e5546589e6d0650d0185640b0b2162e4a8246256236e61ea5a3f61aab76f619d587e61437d3a5ffebdc45fe8db155f42f66a5e76f40d5e1b5cf35dfdfb1f5df314645dd1ec855d220a4f5cf92bd15ccd19515c09abb45b104e755a659f5158d9d41756f6dacc56bc14ea
  | 8, 3 => 0x9e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089c2db8489b2729919af4a6149a6fb1559a24df759a1ae87b99f3538199e605dd99563c299953801d988a940b9856c76d980b9786973ed5bb971576b396bfd52d95f61702942285489415222e93ed392e936e5d7d92e0a5cc92b76c1d924c0e4492251e7690bb5efa9016997d8ed83cbc8dbb17a38d7050208cf9d90f8bf8ef468b313f378a59084f8a31c075887fc3178836d17687d44ae6878bfb77873a78128679d8ee85618e7785096e7584a4eb0984554d6183f51b858335bccb82912c538245fc6c81825f1680761e007fdacc907f4e6f717eb1fcf27e66cd0b7e439ce07dbe6738
  | 8, 4 => 0xc7b2b977c78ef939c665ab70c647bb61c5d12534c57e8c6bc4fea445c4565a7bc3c94e1ec397ce49c28895cfc24a4dcbc23db30dc1162fb5bf932072be9151c1bd29a123bca76cc7bc493651bb57e24fbac7e909ba6412eab94a71c2b8d96746b87c35b6b873dd03b7304f88b6b87180b6ad522db4cd11d0b4c678f3b38bd90ab3491b5db270e6dfb1b9b89cb12b8a76b0ba412eb074c118ae42d19aae13f666adeac070adb40031acd12ef0ac857047aba938e9ab8d39dcab8343f3a87d0737a787170ba7451c10a69ea38aa5979a20a54897d8a445f1fca4219285a390573ea3554295a22ad984a1f93924a0580e3aa01ea3699f665d639ed6f20d9ea809f7
  | 8, 5 => 0xf2301733f0ca0198efced22eef8f5aa1ef463ff4ed407379eb9a0147eb937f53eb5d2db6e98d012ee87f2d23e8509b6ce7919837e6b6c017e5b3348ae4fa4eb6e48b24f7e3e7eb29e3db6be9e39c45fae11b01c6e02ff8c6dffc3c88dfdc66f4df333469df3041e7df281c36ded08536dd836026dd4e61d9dcae7700db9cc1d4db22e5a3da67937eda3bba91d980a4dad92f797bd909a4cbd8a058a1d85ec19bd76b586dd744e4e4d7202886d64c5e49d5a17579d5785759d56e1b5dd4950c5cd46d5c29d3e96be5d3c19d67d2ef3c3dd220727dd0a04b2ccee4c0d7ce88a557cdfdc547ccaea0ebcaa8a944c9d63b18c95ae30ec93813c2c88e04d1c87414b8
  | 8, 6 => 0xff42f187ff39ff32ff1600c5fea82cddfe9888c1fe2600bafe1aa226fdcbb131fcfd74c7fc481500fbd7cab9fb8c9ad2fa8ae9a3fa3b72c5fa15893bf6ba45b7f60d202bf50052a3f4e5aef1f43ab31cf412b20ef3481209f29d48eb
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fd54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eac905a35aa83b7fa904481bd85e9baae6992b6f7475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf124019d9378511f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00f0a0f0a0e0a0e0a0f0a0f0a0e0a0e0a0cccccccc00000000cccccccc00000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ffffffffff00ff00ffffffffffffffa0a0ffffa0a0fffff0f0fffff0f0ff00ff0000000000ff00ff0000000000fcccfcccf000f000fcccfcccf000f000ccccccccccccccccccccccccccccccccff00ff00ff00ff00ff00ff00ff00ff0033333333cccccccc33333333ccccccccffffffff00000000ffffffff00000000
  | 0, 2 => 0xcccccccccc00cc00cccccccc00000000ffffccccffff0000ffffccccffff0000ff00ff00cc00cc00ff00ff0000000000fcccfccc00000000fcccfccc00000000cc00cc00cc00cc00cc00cc00cc00cc00ff00ff0000ff00ffff00ff0000ff00ff0ff00ff00ff00ff00ff00ff00ff00ff0cccccccccc00cc00cccccccccc00cc00
  | 0, 3 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000ffff0000ffffffffffffffffffffaaaaffffaaaa000000000000000033333333ffffffff33333333ffffffffffccffcc00000000ff00ff00000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00000000000000000ffffffffffffffff
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f00ff00ff33ff33ff00ff00ff33ff33ffeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffe0e0ffffa0a0ffffe0e0ffffa0a0ffccffcc00000000ffccffcc00000000ffffe0a0ffffe0a0ffffe0a0ffffe0a0
  | 0, 5 => 0x33ff33ff33ff33ff33ff33ff33ff33fffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaeeaaeeaaffaaffaaeeaaeeaa3333333333ff33ff3333333333ff33ff3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cfc00fc00cc00cc00fc00fc00cc00cc00ccccccccc000c000ccccccccc000c000
  | 0, 6 => 0xff00ff00ff00ff0000ff00ff00ff00ffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaff00ff00c000c000ff00ff00c000c0000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccccccc00cc00cc00cc00cc00cc00fffff0a0ffffa0a0fffff0a0ffffa0a0
  | 0, 7 => 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa00ff00ffff00ff0000ff00ffff00ff00ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f33cc33cc33cc33cc33cc33cc33cc33cccccccccc33333333cccccccc333333333333333333333333cccccccccccccccc
  | 0, 8 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000fffffffffffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f0000000000000000000330033ffffffff00330033ffffffff
  | 0, 9 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000fc00fc00fc00fc00fc00fc00fc00fc00ffff0000ffff0000fffff0f0fffff0f0333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaaffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 0, 10 => 0xffffffff00330033ffffffff00330033aaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000ffffcc00ffff0000ffffcc00ffff0000eeeeeeeeaaaaaaaa0000000000000000
  | 0, 11 => 0xffffffff000000000000000000000000ffccffccccccccccffccffcccccccccc0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffcccccccc00000000cccccccccccccccc000000000000000000000000ffccffcc00000000ffccffccccccccccccccccccccccccccffffffffffffc0c0ffff0000ffffc0c0ffff0000
  | 0, 12 => 0xf000f000f000f000f000f000f000f0fcfcfcfcccccccccfcfcfcfcccccccccafafafafafafafaf0000000000000000ffff0000ffff0000ffffffffffff000003030303ffffffff03030303ffffffff333333333333333333333333ffffffffeeaaeeaaeeaaeeaa0000000000000000ffffffffffffffffffffffff00000000
  | 0, 13 => 0xffffffffff00ff00ffffffffff00ff00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf000f000f000f000ff00ff00ff00ff00fcfcfcfc00000000fcfcfcfc000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ff00ff00ff00ff00ff00ff0000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 0, 14 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffffcc00cc0000000000afafafafafafafafafafafafafafafafffffffffccccccccffffffffccccccccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffccffccffccffccffccffccffccffcc00000000ffffffffffffffffffffffff
  | 0, 15 => 0x30303030f0f0f0f030303030f0f0f0fffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0cccccccccccccccccc00cc00cc00cc00ff00ff00f000f000ff00ff00f000f00000000000fcfcfcfc00000000fcfcfcfcaaaaaaaaaaaaaaaafafafafafafafafa
  | 1, 0 => 0xccccccccc0c0c0c0cccccccc00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0f0f0f0f0f0f0f0f0f000f00000000000ccccccccccccccccccc0ccc0ccc0ccc0
  | 1, 1 => 0xccccccccccccccccfcfcfcfcfcfcfcfcffffffff00000000ff00ff000000000011551155115511551155115511551155f0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f0f000f000f000f000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ccccccccccccccccccccccccc0c0c0c0
  | 1, 2 => 0xccccccccccffccffccccccccccffccffeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffc0c0c0c0c0c0c0c0000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffffffffcc00cc00ffffffffcc00cc0003030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfccc
  | 1, 3 => 0xeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaacfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a03333333333333333ffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0caaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00
  | 1, 4 => 0x3333333333333333ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaafafafafafafafafaaaaaaaaaaaaaaaa00fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00
  | 1, 5 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffffffff00000000ffccffcc00000000ffffffff03030303ffffffff03030303ffff0000ffff0000ffffccccffffccccffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0ffff0000ffff0000ffffff00ffffff000fff0fff0fff0fff0fff0fff0fff0fff
  | 1, 6 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00ff00ff00ff00ff00ff00fffffffffffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffeeeeffffaaaaffffeeeeffffaaaa000000000000000000000000fffffffffffffffffffffffff0f0f0f000000000ccccccccccccccccccffccffccffccff
  | 1, 7 => 0xafafafafafafafaffffffffffffffffffcccfcccccccccccfcccfcccccccccccffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc0011111111555555551111111155555555
  | 1, 8 => 0xff00ff00cc00cc00ff00ff00cc00ccff0fff0fff0fff0fff00ff00ff00ff00fffffffffffffffff000f000f000f000ffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffff00ff0000000000
  | 1, 9 => 0xffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff000033330000ffff000033330000ffffccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc
  | 1, 10 => 0xeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa333333333300330033333333330033000f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffff0000ffff0000ffff0f0fffff0f0f
  | 1, 11 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffffffffffcc00cc00cc00cc00aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0fffff000ffff0000fffff000ffff000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff00
  | 1, 12 => 0xff00ff00ff00ff0000000000000000fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000ccccccccccc0ccc0ccccccccccc0ccc0fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 13 => 0xf000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00fffffffffc00fc0000000000fc00fc0000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffff00000000ffffffff00ff00ffffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff
  | 1, 14 => 0xffffccccffff0000ffff0000ffff0000fc00fc00f000f000fc00fc00f000f000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000
  | 1, 15 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0333333333f3f3f3f333333333f3f3f3fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00550055555555550055005555555555ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 2, 0 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffccccffff0000000000000000000033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff0000000000000000000f0f0f0f0f0f0f0ffffffffffffffffff000f00000000000ffffc000ffffc000ffffc000ffffc00030303030f0f0f0f030303030f0f0f0f0
  | 2, 1 => 0xabababababababababababababababab00000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 2 => 0xfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff0000000000ffffffffccccccccffffffff00000000aaaaaaaaaaaaaaaaafafafafafafafaffffffffff000f000fffffffff000f000faaafaaaaaaaaaaafaaafaaaaaaaaaaa0000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00
  | 2, 3 => 0xff03ff03ff03ff03ff03ff03ff03ff03ff00ff00ff33ff33ff00ff00ff33ff3303ff03ff03ff03ff03ff03ff03ff03fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000ff00ff00ff00ff00ff00ff00000000
  | 2, 4 => 0x33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffffffffffffff333333333333333333333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff
  | 2, 5 => 0xffccffccffccffcc0000000000000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cc00cc0000000000cc00cc0000000000fffcfffcfffcfffcfffcfffcfffcfffcffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 2, 6 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffcccccccccccccccccccccccc
  | 2, 7 => 0xfff0fff000000000fff0fff000000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffff00000000f0f0f0f000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f0000000000000000000
  | 2, 8 => 0xf0f0f0f0f000f000f0f0f0f0f000f000fff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccffccffccffccffccccccccccccccccccfffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc00000000
  | 2, 9 => 0xfffffffff0f0f0f00000000000000000c0c0c0c000000000c0c0c0c000000000cc00cc00cc00cc000000000000000000f0f0f0f0000000000000000000000000ff00ff00ff00ff00f000f000f000f000c000c000c000c000c000c000c000c000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 2, 10 => 0xffffffffffffffffffffffffccccccccffffffffcccccccc0000000000000000ff00ff00000000000000000000000000cccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x74100a0382c38c000200c0e050d801800040d01c2605003000080a0581432006000600803038040ac00020340e1702801800160181c02050030000815038040a0060001028070981400c00020480e0b02801800080202c0a110030000807080141e006000201c0a0382c00c04068300e0b02801c00040501c0a090030001004038180a006
  | 6, 0, 1 => 0x1042130289c00c00020a40e0102801800040681c50050030003008070280e0b60001006010289c00c000401006020580180026020280e0b02b00010041282c0a006000100e010289000c00020840e230980180008110280e0b00300030041081c2605600020400a0382c00c00040103e070581580004050781605003000080d038400a006
  | 6, 0, 2 => 0x1006071b00400c0004010140205801800041a81c02050030001004050d01605600020080a0381466c000c0101a070801580008020286405003000080d038c40a00600020600a0382c00c00020340e2300801800041081c0a2f0030000803170040a006000105a0d0384000c00020b0060700801800040681c0a2b00300010040501454006
  | 6, 0, 3 => 0x40384c0a40003000080d038fc20006000101a100289c00c000201c16051f001800041081c2605003000083d1081c260060001014070581478c000b0340e1302801800080202816051db000100403814740060001006070081400c00020280e390280180008020280e3802b00010040382c0a376
  | 7, 0, 0 => 0x20a20a0382c0a00700020080a0382c0050700020084f270148400700020084d058144e00700020980a0382c0a00700020080a0381496007000101a070084c0a00700020080a0382c94007000200843058148a41700010420a038148400700020082d0501c84007000200849058144e4870006010040501c8e0b7000200807230148a00700010142e058148800700020080a2181484417
  | 7, 0, 1 => 0x180080a2902c0a5f700020085e0384c0a00700020080a038fc1600700020080d038400a0070017410040510c1605700020080a039700a5b700010140705814b400700010141a0382c0a00700020080a039640a00700020b00a0382c0a0070015c080a0382c0a00700020080a0382cac007000104207058148a00700020082d0382c8a00700154080a2a14c0a0070006010040514816057
  | 7, 0, 2 => 0x20340e4e058040a008000202c0a03814840070006010043601c160570006010040501c8c05700010146b038148400700020080a05814d400700074300a0382c0a4470006010043481c160570002008030382c0a00700020086805814ce007000101466038040a00700020080a0382c0065700060c8080501c1605700010140705814c600700020080a03814c400700020080a0382c00617
  | 7, 0, 3 => 0x1cc080a008144e00700180080a039180a5f70002008722702c0a00700060100427938160570001014071b02c8800700020084d03814005b70006008210501c16057000601004168280e0b70018008690382c0a5f7000200871098144e007001c0c0040501c16057000202c07058148a0070001014072a14c0a007001bc080d038400a00700010d607058148a00700020080a37014da007
  | 7, 0, 4 => 0x2008071182c8a0070001092070581488487001f83a18040280e0b7001f41004051f016057000200807271ec0a00700020080a038a00a00700180080a03814845f700020087a0382c0a00700010140705814f200700020080a3c01c16007001dc30080202816277001d810040501c1600700020080a0388c8400700020080a0382cea05700020080a170d816007000101407059d088007
  | 7, 0, 5 => 0x200807058150648700020080a03a081600700060080a3581c1605700154087a2a02c0a00700074100a038148400700020082c0501c1600700020080a4082c0a00700020080a03a000a007000101605139148800700010146b0581400417000200871038145e007001cc0803038040a007000109a070581488007001800807058148a5f700020080a05814fe0070001014052109c88007
  | 7, 0, 6 => 0x2008900384c0a0070006010040523c0e05700010928e0382c0a48700020080a0382d1a00700020080a05815180070002008073d8148a00700010148b058148800700020080a1702c0a00700020080a4501512007001bc080d058144e007000741007058148a00700020080a03a200a0070006010160501c1605700020080a03a1c0a007000101486428148800700020080a03a100a007
  | 7, 0, 7 => 0x80d038400a006000200807080148a00700020080a0382d2c00700010148e4582c0a00700010146b03a140a00700020080a0382d2a00700060080a058144e44700010148e0382c0a00700010e207098148800700020080a4301400947000200807058152600700020080a03814560070006010040501c460b700248080a038040a00700020080a4281522007040100e4e09814005b8
  | 7, 0, 8 => 0x20080b3a09c8a00700020080a4f02c0a007000200807298148a00700020080a03a74160070027010040501d3605700010142e2a02c0a00700020080a0388c02007000101403038040a00700020080a3a1084e00700020080a03815340070002008990501c160070002008980384c0a007001cc080a170040a0070006010040501cf6057001dc30040501c1644700020080a03a5c0a007
  | 7, 0, 9 => 0x20084f058155000700010420a058144e00700020082d0502c4e0070006010040501c2005700020080a038154e5b70002008a6038154a00700020080a03a901600700020080a230144e00700020080a05a8c4e007001bc0807058141e00700020080705815440070006010040501d420b7000200869058144e0070002008a00382c0a00700020080a03a7c1600700020080a038c40a007
  | 7, 0, 10 => 0x6010040501ca6057001dc10040382c8a00700020080a05abc4e0070002008030381484007000115c0a0382c0a007002b4080a0382c0a007001dc10040501c840070006010ac0501c1605700020080a0382d56007000101a07058400a00700020080a03aa81600700020083d0501c160070006010a90501c160570002008494582c0a48700020088626a140a00700020084d0382c0a007
  | 7, 0, 11 => 0x6010040381484457002d4080a2a02c0a00700020080a05815680070002166160501c1600700011300d0382c0a00700010146b058144e00700060104c0501c1605700010140705815645f700020080a5882c0a41700010420a0384c0a007000101452058148800700020080a03ac00a007001cc080a038d8020070006010040502ce8277020281a6b0382c0a00800020080a4582c0a007
  | 7, 0, 12 => 0x2fc10040501c1600700020080a5f01c0a00700020080a1182c4e007000101407230148800700020080a0382c00bd7002f0080a038157600700020080a03815740070002008b90382c0a00700010d207058148800700020080a0382d7000700020080a430156e0070002008150382c0a00700020087a0381484007000200807058156c007040581407059700a008000202c0a058144e007
  | 7, 0, 13 => 0x109e4e0581488007000200807058158e0070002008c6058144e007000105a0a0382c880070002008074d8148a5b700020080a4314c0a00700020080a6282c0a417000202c0a0384c0a0070002008c40382c0a00700020080a03b0c0a00700020080a6102c0a00700180080a058144e5f700020080a6082c0a00700010144305814884170006010040181c160570001014c00382c0a5f7
  | 7, 0, 14 => 0x111c07058140048700020080a3d8144e00700021a00a0382c0a007000219e0a0382c0a00700020080a0382d9c00700010146b03814005b700020080a6682c0a00700020082e058148a00700074100a058144e00700020080a0382d98007000111c072702c0a0070032c10042481c16057000201407058159400700020080a029091800700020080a17014840070002008076481590007
  | 7, 0, 15 => 0x7430080501c0a42700020080a05815aa00700010142e3582c0a007000111c07058148a007000581407058148800700010bc0a038040a00700020080a05815a800700021a60a0382c0a00700010148e038148400700010145405815a400700021a20a0382c0a007000200803038040a0070006010043d01c16057000601004051e00e0b700074ee080501c1600700060ec08020280e0b7
  | 7, 1, 0 => 0x1014071182c8800700020080705815b800700021b60a0382c0a00700020080a2902c0a00700020080709815b400700020080a038fc200070002008d90382c0a007000601004050b81605700010140705815b00070007430080382c0a45700020080a080144e00700020080a03b5c1600700020080a03815ac00700010d20705814005f700020080a0391c16007000202c0a1702c0a007
  | 7, 1, 1 => 0x101a070581400e370002008490381484487000200807059d08a00700190100a0382c0a00700020080a03b880a00700020080a298144e0070002008071b02c8a00700011c20a0382c0a00700020080a03b800a00700020080a039d0840070037c080a038040a00700020080a03b780a5b700058140d0382c0a00700020080a038d884007000200807058144800700020080a05b744e007
  | 7, 1, 2 => 0x154080a3582c0a00700020080a172140a00700020080a7302c0a007000107a210501c160070002008052109c8a00700020086c0382c0a00700020080a039180a0070001014073d8148800700020080a0382d4600700020084d038148400700020080a059284e0070002008210384c0a00700010140705815cae4700074140705814880070002008690382c0a00700060080a4701c16057
  | 7, 1, 3 => 0x1f83a080501c1600700020080a0382d5e00700020080a0589c006570006010040501c6c0b7001dc10040502c4e00700020088b058148a007003b010047581c1605704010140c0382c0a008003a8080a0382c0a007000200886428148a007000202c0a038d81600700020080a45814840070002008e90384c0a00700020080705815d0e770006010044c8280e0b700010420a0382c0a007
  | 7, 1, 4 => 0x1014f20382c0a00700020084d058140041700020080a0382de20070001014070581480007003c0080d0382c0a00700020084e05815de007001540854058148a0070002008ee0382c0a00702028d6ed0382c0a00800010d64d0382c0a00700020087a0394c0a0070006010040501c16747000101407080148800700010148e039ec0a00700154080a2a01484007000200803058144e007
  | 7, 1, 5 => 0x20080a0382df400700010140b3a09c880070001014072981488007000000803038040a006003e4080a05815f0007000601004058144e45700021ee0a0382c0a00700020082e7b02c0a0070002008290382c0a0070006010042681c1605700010148635a140a00700010146b0382c0a0070001014077a815e8007000601004050148427700011e60a0382c0a00700010e2210384c0a007
  | 7, 1, 6 => 0x20080a03c081605700022020a0382c0a0070006010040522c1605700020080a4781c0a00700020080a0581600007001dc30080201c164570001014077f8040a00700020080a1714c0a00700020087a058144e007001cc0807008148a00700020080a03815fc0070002008fd05815f8007000601004052190a05700020080a7d82c0a00700010140d038400a007001dc3008020280e427
  | 7, 1, 7 => 0x2009072702c0a0070006010043881c26057000201407058140106700248080d0382c0a00700020080a0385c0a00700020080a038160a007001bc082d0681c1600700012080d0382c0a007001bc080d038148400700020080a05816064170002008c60382c0a007000200849039ec0a48700060aa0405150160570002008c00382c0a48700020080a4d8144e5b7000100e052111488007
  | 7, 1, 8 => 0x101a0705816220070002008710388c260070002009102702c0a00700020080a0382e1e00700060e6040501c02057000100607058040a007000100607058148800700020080a039ec0a007001dc080a0382c88007000101407008161c0070043410040501e1805700010150b058161400700020082c0181c16007001cc2c0a038040a00700154080a058161200700020080a0382e10007
  | 7, 1, 9 => 0x600807058148a447000200807058163000700020080a03a841600700010148e058144e00700060080a038148444700020080a291180a007000601004053081605700020080a8b82c0a0070002009160382c0a0070002008692902c0a00700454080a038040a0070000008210384c0a00600020080a0382e280070044c080d0382c0a00700020080a459ec0a00700020080a8901c16007
  | 7, 1, 10 => 0x101407058164000700060de040681c1605700020080a0289d3400700020091f0382c0a00700020080a038400a00700010f407058148800700020091e0382c0a0070001014140382c0a007000200852058148a0070007430080502c0a277000200807058163a00700020080d0388c1600700020080a8e02c0a00700020091b0382c0a007004680807058163200700020080a2901484007
  | 7, 1, 11 => 0x20086903814840070001014074d814885b700021580a0382c0a00700020080a058165328700020080a038164e00700020080a0382dba007000124c07058164a0070002008f60382c0a00700074ee18040280e0b700020080a038164923700020080a9102c0a00700020080a17014005b7000200869039180a00700021520a0382c0a007001cc080a03814360070002009210382c0a007
  | 7, 1, 12 => 0x2008350382c0a0070001042070584c0a00700020080a0394c0a007004ae54040501c1605700020080a1b02c4e007
  | 8, 0, 0 => 0x7430080501c1605004000080a0382c0a4522002010040501c9c0b02800b72000401014900382c0a00800020080a0382c0b190040001004052380e0b0280200008020280e0b02bd001000040114c0a038148400800020080a03a2c160500400000080201c0a4222801c0008020290c074281401000378101407058148800800020080a03bd4160500400010040501c160572802000040501c16130291001000040100e0b0289c8a008
  | 8, 0, 1 => 0x60c008020280e0b02c000007704010140705801c0008020281605138008300004010140702c908400800020080a9701c16050040021a08020280e0b0280200008020280e0b968140100037810140d0382c0a00800010e20a0382c0a4400400010040501c16055b80200008020280e0b86014010002a81014072a02c0a00800020080a0382cb8050040001004960280e0b0280200008020280e0b0801401000020280e0b02910005b8
  | 8, 0, 2 => 0x20080a0382c0aef004000001804010140702909c0008023f4140705814010000401014077f82c0a0080002008980501c160500400010042481c9c0b028020000802028d0070581401000398200807058148a00800020080a0382ca6050040003008020280e0b0289e000040501ca80b008140100004010140705814012f8001cc10040501c0a4200400010040501c160569002000000401006070581400e00020280e540581488008
  | 8, 0, 3 => 0x2008490382c0a45004020080a06a180e0b0280240008020280e0b98814010000c02254040501c160580000010043d01c16050038001004248280e052100200008020280e0b02ba0010000401014070581576008001f410040501c16050040000018040100e0b02915c00080201c160521114010000401014079802c0a00800020080a7581c160500400010040501c16057c002000f904010140b0289c010000401092070581400488
  | 8, 0, 4 => 0x20080a0382e64050040001004838280e0b028020001804010140b0289c01000040101407058160600800010140705814880020c0003008020280e0b0290a000180401014073e02c0b0002a820080a2a02c0a008000001004050b816050038001004051a40e0b028020011504010140705814010000c1cc10040501c1605800020080a4302c0a270040025608020280e0b02802000000401014074d814b6e00040101407058161c008
  | 8, 0, 5 => 0x80a4701c1605003800e608020280e0102802000550401014070290801000040101407058156400800020080a3702c0a270040026c08020280e0b0280200008020280f3505814010003b86010040501c160080002009100501c160500400030080212414070581600008020280e5205814010000401014070581400e7800020080a03cd0160500400010040501c173302802000080213c144e058140100004010140705815f8008
  | 8, 0, 6 => 0x200807058040a4500400010040382c0a452200200008020280e850290801000040101a072702c0a00800020093a0501c160500400010040501c020521002000000e860100a0382c0ae0076020080a0382c0a00800020080a4301c0a002dc00010040501c0a422200200008020280e9b05814b700004010140b0289cda0080015410040382c0a450040001004054e40e0b0280200008020280e0b02802710009b820080a0382c0a008
  | 8, 0, 7 => 0x20082d050340e0b0040000008020280e0b3a001c0008020281a07029080100030020080a058144e0080002008076482c0a450040000008020280e3605801c0004052180e0b029100100004010920a039ec0a008001bc10040681c16050040001004053000e0b028020000802028860705814830009e020080a0382c0a00800020080d0382c260500400010040382d0a05228020013b0401014070581401000040101a070581400488
  | 8, 0, 8 => 0x1004058144e450038001004051980e0b02802000080202886070290801000040581407058040a0080032c10040501c160500400010040501c16054880200000040109a070581400e000c0101407058148800800020080a0382c0aa700400010040382c0a458c802000000401014052109c00e000c15410040501c160580000010042481c160524380010040681c160522802000080213c0e4e05814010000401014070581400e38
  | 8, 0, 9 => 0x20080a0382c0ada00400010040501c0a420017e00008020281605138025100000020080a4582c0a00700010140705814880072400010040501c173e02802000080213c0e0b02914010000c020080a0382d0a058000001004052190a050038003008020280e0b00816000080210c0e0b02914010004e020080a0382c0a00800020084f0501c0a4200400010040501e7a0b0280200018040101407058148900038020080a0382c0a008
  | 8, 0, 10 => 0x300802028160513b801f208020280e0b02802000080202816052109c01000040101407058140123800020080a0382c0a1b0040000008021c40e1302801c000802028860b02800830002a820080a4302c0a00800020080a0381484bb00400010049f8280e0b028020001804010140d0382c0b00039820080a058144e008003c010040501c1605004000005502028a80b02801c00080201c160522800bf00004010d007058148a008
  | 8, 0, 11 => 0x20080a4302d0a0500400000770c020080a0382dc000802084140705814010000401014720382c0a008000601004278280e0b02c0021a1804010140705816000003981014070081400e00020280e0b0289c880080002008072702c260500400010040501c1740028020001804010140705c300b0000c020080a2181c1605800020080a038050a05004000c0040501c160522002000080201c160574114010003982008030382c0a008
  | 8, 0, 12 => 0x200807058148a0024400010040501c16053380200008023a414070581401000000100e0b029148800700020080a0384c0a420040003008020280e0b0297e000080201d360b0291401000040100e4e058148a00800020080a03814840024400000040501c0a4222001c0008022189a070581401000024981407058148800800020080a03a6c0a4200400010040501c9c0521002000080202a8207058140100004010920a058144e008
  | 8, 0, 13 => 0x44c10040501c160500400010040501c16058880200008020280e0521000b700004010e2070584c0a00800020080a3581c160500400010040501c0a4222802000550401014072981401000001bc080d0382c0a007001bc10040382c0a45004000fa1804010140705816000180401014eb0382c0b00049020080a0382c0a0080002008070584c0a4500400010040501c16056400200008024101407058140100037820080a0381484008
  | 8, 0, 14 => 0x180080a0382c0a002fc00010040501cdc0b02802000180401014074d82c0b0000c020080a0393816058004ac3008020280e0b02c00010040501ca8052100200008021c40e0b02914010008d020080a0382c0a00800020080a2702c0a0020c0000871108280e0b0280200073020280e0b0081401000040101407a102c0a0080002008710501c0a4200400010040382c0a450016e00073020280e0b0291001000040100e0b0291400e78
  | 8, 0, 15 => 0x20080a0382c0a00a34000000802028a40b02801c0008020280f4505814010000c020080a0382c26058002f010040501c1605004000080a0382c0a44850020006004010140705814bf00004010140705d100a0080006010040501c16052440001004039501605228020000802028060705814010002a820080a058144e0080000030040501c16052238001004a18280e0b02802000040501c160521110010000401014070581400e48
  | 8, 1, 0 => 0x20080a058165227004000080a8581c16052200200018040101407058148b00004010140705b780a00800020080a0382c0aa500400010040501c460b09802000080202816850289c0100004010148a0382c0a00804010140705970020500480008490501c160522002000080202816010289c0100004010140b0289c8800800060de08020280e0b02c00010040501e8e0b0280200008020280e0b3a09c0100004010140705814da008
  | 8, 1, 1 => 0x10920a4701c16050040001004930280e0b02802000ec0c020080a0382c0b00000020080a2182c0a4170006010040501ca80b02c00010040501c021302802000000401014072301400e00040101407058151200800020080aa401c16050040001004050341605138020000802028a80b02800830000c02008710501c1605800020080a0382c0a830040000008021a40e0b02801c000802028f40705814010000c020080a0382c0a5b8
  | 8, 1, 2 => 0x200807058148a0020c000112a020280e0b0280200008020280e0b028029900004010140700814005b800020080a03d2c160500400010042782816051380200008020280e05210008300004010140705d280a0080002008a60501c160500400010040501c1605848020000802028860b0289c0100000020084f2702c0a0070002009490501c16050040000004108280e0b02801c0000040105a0a0382c00e002a820087a0382c0a008
  | 8, 1, 3 => 0x20080a0382c8c0500400010040502c0a277c002000040501c1601029100100000010146b0382c0a0070017410040501c1605004000de08020280e100280200008020280e052100247008020280e4e058040a0090002008fd0502c0a27004000080a0382c0a449280200008020280e0ba70140100004010140b0289c005f800020080a0382c0b2400400010040501c1605004a200008020280e0b028029b0002a81014070581488008
  | 8, 1, 4 => 0x20080a1701c16050040000008020280e2305801c0004050340e0b00814010000c020080a0382c0a41800010140d0382c0a4400400010040501c160585002000040501dea0b0291001000040101407058141e00800010140705815ca4400400010040501cf80b0280200008025401407058140100004010142e058040a00800020080a03ac4160500400010040501c16050053e000040501c16850291001000000202c0a0382c0a007
  | 8, 1, 5 => 0x200807058148ac800400010040542c0e0b02802000080202816051380091000040110c07058148a00800000080a058144e44003800100424829160b02802000080201c16052299c01000040101407058140094800020080a4d82c0a27004002a408020280e0b0280200008020289c0b0289c0100000180080a0382c0a5f700020080a4301c0a4200400010040501c160554002000040501c1605223d0010000401014070581401518
  | 8, 1, 6 => 0x20080a058144efc00400010040501c16050055600018040100e0b029140100004010144d0382c0a0080000010040501cf6050038001004248280e0b029220001804010140702908010000401014070581401548001bc10040502c0a2700400010042f0280e0b02802000000e82014070581400e000213c1407058148800800020080a03b14160500400010040501c16050054e000080202816130289c010000202886070581488008
  | 8, 1, 7 => 0x18010043481c160500400010040501d36050016e0000802028a80b0289c010006f820080a0382c0a008000601004052180e0b02c0017808020280e052100200008021c4140b0289c01000040101407058145e00800020080a4302c0a0020c00234080201c16052280200008020280e360580401000020290c6b0382c0a00800020080a058144e002dc000080a0382c0a440017e00008020281605139140100030020080a2902c0a008
  | 8, 1, 8 => 0x20080a038148489004002ac08020280e0b0280200008020280e052109c01000020280e9b05814880080001014072702c0a4400400010040501c167b0280200060040101407029080100004010e20a0384c0a00800020080a0382c0b2500400010040501c26050016e00008020280e05212940100030020080a039180a008002d410040501c1605004000080a0681c16050017e00008020291407029080100000020080a038400a007
  | 8, 1, 9 => 0x10040501d920b02802010040501c160102800832000401014070581652008000101407058148800244000000802028167413801c00000401014072981400e00300200807058148a008
  | 9, 0, 0 => 0x4010140705814004180401014072a02c0a00804010e20a0382c0a00804010140705814005b8040101407058148a00837820080a0382c0a0080401014070584c0a008040101407058140048800010140705814880070401014074d82c0a0080401014072702c0a00804010140705814005f8040109e0a0382c0a0080401014430382c0a00800020080a058144e00704010140d0382c0a008
  | 9, 0, 1 => 0x4010140705a140a008040101407058040a00804010140705814880082a820080a0382c0a00804010920a0382c0a0080006010040501c16057040101407058148400839820080a0382c0a008000200807058148a00700020080a0381484007040101407058144e00830020080a0382c0a0080c020080a0382c0a0080401014860382c0a008
  | 10, 0, 0 => 0x20080a0382c0a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c1e00fc000ff003f87f81e1fcc0ff87e0307003c300e1e1e19f8de0381c6039b8cccb3366665559ac0000000000fffff0001fffff800fc001f80003f0003c00787801e300000000000033000cc1f80507e3000000000000f0f03c7800000003ffffffffff00000000000000000
  | 0, 1 => 0x3ffffffffc0fffc3ffffffffffc0000000000fffff0fe1fffffff3fc000000003f0003c00000000000000780000003c3c0f1ffe0007f000001f8f3e00f0f03c7f87999e3bf007ffc000fc000f001fff807fcfffe1f8f3e3f0f0fc38787999e3bfff8000000ffffffffe00000000
  | 0, 2 => 0x1f800000f0f03c78000000000000000000fffff0f1ffffff800fc001f80003f0003c00000000000000000000003c3c0f1e0000000000001f8000000000000787801e33f000003ffffc000f0000007f803ffc01fffc03fff03ff8007fe003c00007e000003c3c0f1fe1e0078c
  | 0, 3 => 0x3fe000fffff0003c007ffe01ff00f007fc0ff03fc00fe001f8780c00000000003fffffffffffffffff80e07180e600000000000000000ffffffffffff0f0fc387fffffffff000000000fc000f00000000000fc3fe00fc03f00ffc07ff81e1fcc0000000000fffffffffffffffff
  | 0, 4 => 0xfc3e1ff03fff00ffc07807e1e0300007ffffffffffffffe00000000003fe0003fc000fc007ff801ffc00fff81ffff03fff0ffe1e1ff873e0381fe039b8cccb3367e7d55fbc0000000000fffff0fc1fffffe63fc000000003ff0f3fc78000000000000000000fffff0cc1ffffffe3
  | 0, 5 => 0xffffe07ffffffffffff8787fe1cc0f07803f0003ffc0ffffe0787f3fc381c6039bfcccbf366665559aff0e07f80e6ff332fcd9f9f557efffffe07fffff0f0fc380787fe1cc0f07fe03f8003fc00fe1fe1e07d00001f8000000000000787801e30000000000003c3c0f1fe0000780
  | 0, 6 => 0xfc01fff00000fffc3ff8001fe00f80e07180e6e3f3ecfdf9995566bfc000000003f0003c00780001e03f0f87fc0ff03fc00fe1fe0787f300001f8f3e3f0f0fc380786661c7f0f801fc07ffc03ff01e01e1f8200001f8000000000000787801e300000000000fffff0cc1fffffe63
  | 0, 7 => 0xe0381fe039b8fcfb3f7fe7d55fbc0fffffc00003fff0ffffff807fcfc381c6039bffcfbff7e665559affff8000000000000001ffffffff03c1e00fc03f00ffc07807e1e033f00781fcf8ffc3cff1e1e1e60720001e070c1c0f0f03c78786661c7ffff81c30703c3c0f1fe1e6678e
  | 0, 8 => 0xff003f87f81e1fcc00007e3cf803c3c0f1e0000000003fe000fffc0fffc3ff8001fe00c0007ffffff000000001ffffffffffffffffffc0ff003f87f81e1fcfffff81c307fc3c3f0e01e19987103c1e00fc00000000000000000000fffffffff003c300e1ffffffff
  | 0, 9 => 0xffc1ffffc03fff03ff87fffe1ffc0007800000000000001fe0007f00001ff80000000000007ff801ff00000000000fffff0fe1fffffff3ffffe070c1fffffffff8787fe1cff0e07fc0e6ff332fcd999fd566fffffffffffff0003c007ffe01ff3f007ffc00000000000000000000
  | 0, 10 => 0xfffe0000c1fffffffff80006600780e07fc0ffe3332ccd999fd7e6fffffe00fc03ffffffffff81e1fcc0f0000000003fc00fe0000000000000000f0000f0f03c7f80181e080f07803f0003fc00fe00000000000000000003ffffc0007ffffe00380e07180e600000000000000000
  | 0, 11 => 0xfffe000000000000000000000003f0007e3cf8ffc3cff1fe1e6678efc3e1ff03fffffffffffffffffffffffffffff03c3c0f1e0000000000001f8f3e0000000000000000000007fffcf8000000001fffe67fe00001f8f3e00f0f03c7ffffffffc0000000000fffff0f01fffff800
  | 0, 12 => 0x3c0000fc000ff003f80001e000c0f007e3cf803ffc0fffe1e6678efc3e1ff03fc000000000000000000000000000ffffffffffffff800fc3fffffffff000fc007ffffffffffff81c307fc3c3f0e1ffffffffe0381fe039800000000000000003ffffffffffffffffffe00000000
  | 0, 13 => 0xfffffff0003fffffffffffe01ff3f0f87ffcffffc3fff1fe1fe7f8e00001f803e0000f00078078180300007800000fc000f001fff807fc03c000000000fff03ff800000003f0f87fc0fffc03ff01e00000000fc01fff0003f0003c000000000000fff803fff03fff0ffffe07fff3
  | 0, 14 => 0xe0381c6039bfffffffffffffffff80e07180e6fffffffff9995566bffffffffffc00000000000000003f0f87fc0ffff33ffcdf99fd7e6ffffe1f8f3e3fffffffff87999e380f07fe3f0003fc00fe1ffe787fffc01ffff3e3ff0f3fc7ffff99ff80007fffffffffffffffffffffff
  | 0, 15 => 0xfc3e1ff03fff000fc00007e1e03380e07180e6fffffffffffffffff03c1e00fc03ffffffffffffffffc000000000003fc00fe1fe0787f300001f8f3e000000000787801e33f007800000fc000f001fe0007f00001ff8ffe0000000007ff9f9fff80e07180e6e3ff2cff9ff97d7fb
  | 1, 0 => 0xf0000f0f03c78000000000f07fe3ff803ffc0fffffe7e7ff0000000f0000f0003c0780181e0800007e3cf800000000000000000000000000000fffc3ff8001fe00c000000000003f000fc19805066303c1e00fc000000000000000000000007e3cf803c000f01e1e6078e
  | 1, 1 => 0x1f8f3e00fff03fffff9f9ffffff8000000fc000f000000000001fc7e01fc6473334cc98182aa0400f07803f00003c000e01e01807103c1e00fc00000000007f8001fc3ffff81ff07fffc3ffe1fe1f9ff303c1e000c0000f000380780601c400007e3cf803c3c0f1fe0060782
  | 1, 2 => 0x1f8fffc0f0f03c7f879ffe3f80e07f80e6e3332ccd99995566be0381c6039b8ffff3ffe665ff9ac0000003c000000000000000000003fe1fffffc0fffc3ff807ffe03ffff87e0000fffffffffe1e0078cfc3e007001ff000fc000006060000007fe3cf803c3c0f1fffe667fe
  | 1, 3 => 0xe0381c6039b8cccb3366665559aff0f87fc0ffffc3fff1e01f8780c000000000000cc003307e0141f8fffff81c307fffffffffffffffffffffffffffc0f0f03c7f87999e3800007e3cf80003c001e01e0600ce0381c6039bfcccbf367fff55ffff007ffc000ffc3cff1ffff807fc
  | 1, 4 => 0x3f0f0fc380786661c7ffffffc307fc3c3f0e1fff99ffdfc01e070003f0003c000786001c380e07180e6e3332ccd9f99557ebfc3e1ff03ff8cccb3366665559ac0f00003ff803ffc0ffe0007e003e0381c6039b8fcfb3f7fe7dddfbff007fe0000fc000f001ffe007fc
  | 1, 5 => 0xfc3e1c6039bfccfff37e665559affff8000000ffc3cff1e00000000fffe007001fffffffff8006060000000000000fffff0f1fffffff8efc381c6039b8cccb3366665559ac0000000000033000cc19805066300000000003fffffc007fffffff3fff87fffffffffffffe01fff80f
  | 1, 6 => 0xfffffff0ffff0fffc3f87fe7e1f40ff8003fff03fff0fffffffffffffffe00fc03ffffffff800000003f0f87fc0fffc000f00001f8000ce0381c6039bfffff3f7ffffff9ac0000000000000000001ffffffffffffffffffc0ff003f800000000000007e3cf803fff0fffe1e7ff8f
  | 1, 7 => 0xfc3e1ff03ffffffffffffffffffc00007e3cf803c3c0f1fe1e6678efc381c6039800000000000000003ffff81c307ffffffffe1e199871fffe0000003f0f0fc38000000003ffff81c307fc000f0001e180070fc01fff0000000000007ff801ff07f1f8e7f191c0c13020666aa994
  | 1, 8 => 0x3fe000f3e00fffc3ff80019800bf0ffffc0fffc000f001fff807fcffffffffffc000000007f8001fc3f007ffc000fc000f001fff807fc00001f8f3e00f0f03c7f87801e300f07803f0003ffc0fffffe7e7ff03c1e00fc000ff003f87f8001fc3fffffffffffc000f00000000000
  | 1, 9 => 0x3ffffc3fffffffe00f80f87180ffe333fccdf99957e6b03c1e00fc000fffc3ffff81fffcf80e07180e6e3332ccd99995566b03fe000fffffffffffffffffffffffffffffff00000f0e0000007ff03fe1f8fffc0fffc3fff879ffe3c0000003cf803c3c0f1e00066002
  | 1, 10 => 0xe0381c6039b8fccb3f66665559afffff81c000fc3c3f0e01e180070fc3e1ff03ffffffffff807ffe03ff0f87fc0fffc03ff01fffffffff00000000003ffffc0007fffffffc00007fc0ff00000000001f8780c00000000003fffffc387ffffe1c40000000000ffffff01ffffff80c
  | 1, 11 => 0xfffe000f003fffffffff80181e0bffffffffff000000001e1e0078ce0381fe03fb8ccfb337e67d5d9bc0ff8003f0003fff0ffe0007800300000000003ffffc0007ffffe0000ff8000307003c300e000019801fc01fff0003f0003c00787801e300007ffffff000000001fff807fc
  | 1, 12 => 0x3fe000fffc000000000000000000f07803f0003fc00fe1fe0787f3ffffffffffc000000007fffffffc0007ffffff00000000000000000fffffff00000000000000000000000007e3c0003c3c0f1fe1e6078effc00000003ffff3fff80000000000007ffcff03c3c0f1fe1fe7f8e
  | 1, 13 => 0x3e00003fc000fc00780001e003f007ffc000fc000f001ffffffff0000000000000000000000000003f007ffc000fffffffffffffffff00000000003f0003c007ffe01ff3fff8000000ffffffffe0007f803fc01ffff3e3f0003c007ffe01ff3ffffffffff03fff0ffe0007f803
  | 1, 14 => 0x3ffffc0007ffffe0000007800000000000001fe0007f00001ffffffc0f0f03c7ffffffffc00007e3cf8000000001e1e6678efffe0000003fff03ff8000000003fff800000003ffc0ffe00000000e0381c6039bfcfcff3e67e7779efffffffc000ffffffffe00000000
  | 1, 15 => 0x3c0000f0000ff003f8780181e0bffffffc3fffc3c3f0e01ff9f87dfc3ffff03fff00ffc07fffe1fff3f0007fc000fc000f00001f8000c03c1e00fc000ff003f87fffffffc0f1f8e7f1900ccd0326666aa994fffe1ff03ffffffffff807e1e033f0f8000000fc03ff01e00000000
  | 2, 0 => 0xffc1e00fc03fff03ff87f81e1fcc000000000000000000000000000ffffe070c1ff0f0fc38000000003ffffffc000fc000f001fff807fc00000000003f00ffc07807e1e033ffffffffff0000000000000000000000000003ffffc0007fffffe000f07803f00003c000e1fe0787f3
  | 2, 1 => 0xfc3e1c7039ffcccff366667579ac000781c3070000000001e19987100001f8f3e3ffffffffffffffffc000000000003c3c0f1fe1e6678e03c1ffffffc0ff003f87fffffffc0007803f00000000001fe0787f3fc3fffffffff00ffc07fffffffff80e07180e6e3332ccd9ffffffff
  | 2, 2 => 0x3c1e00fc000ff003f87f81e1fcff007800000fc000f00000000000fffe1f8f3e3ffffffff80000000380e07180e6ff33ffcdf99fd7e6fffffe000003ffffffffff8001fc380e07180e6e3332ccd99995566b0000000fffc000000000001fe00fff07ffff00fc000f001fff807fc
  | 2, 3 => 0xfc3ffff001ff000fc007ffe07ff3f007ffc307fc000f001fff99ffdfffe007ffffffffffff8007fe00c0f07803f0003fc00fe1e0060782fc01fff0003f0003c007f8001fc3fff8003fffffffffffe0007f80303fe00000000fffc3ff8000000000ff8003fff03fff0ffe00000000
  | 2, 4 => 0xffffe000c03f0f0fc380780601c7f007fffffffc000f001ffffffff0001fff0000000000007ffe01ff3fffffffffffc3c3f0e01e199871ffffe070c1c000000000000000000f07803f0003c000f01fe0607f2fc01fff03fff0003c007ffe1fff00007ffffff03fff0fffffffffff
  | 2, 5 => 0xfc01ffff3e0000000000000000000f07fe3ff803fc00fe1fe0787f30000000000000000000000000003ff07fffff8ffffcffffffffe7fffffe0000003ffffffffffffffffc0000000000ffffffffe00000000ffffffffffff00ffc07807e1e033f0f87fc0ff00000000000000000
  | 2, 6 => 0xffffffff3e3ffffffffffff99ffbffffffff00fffffffffffff87ff00000000000000000000000000000007803c0003c000f01fe0607f200001f8f0000f0003c0787981e380f07803f0003c000f01e0060782ffffffffffc0f0003c0780181e0bfff87e3cf803c3c0f1fe1e6678e
  | 2, 7 => 0xffc00000003fff03ff8000000003f007ffc000000000001e1e0078cfffe00000000ff003f8000000003ffffffffffffffffffffe0787f3ffffffffffffffffffffffe01ff3f007fffc00ffc00ff01fffe07feffffe00fc000ff003f87f81e1fcc000780000000000000000000000
  | 2, 8 => 0x3c1e0000000ff003f87f8001fc3ff07ffff000000000000000000003c1ff8ffe00f0f03c7f87999e3800007e3cf803c000f01e0060782fffffffffffff0f3fc7ffff99ffbf007fffcf803c3c0f1fe1e6678effffffffffc0fff03fffff9f9ffffff800000003c3c0f1e00000000
  | 2, 9 => 0xffffe00fc0000000000000000000000000000003c000f000000000000001f80000000000000000000000f0000000000000000000000000fc01fff0000000000007f8001fc00000000000000000001e0000780ffc1fff0003fff03ff87ffe01ff3ff07ffff0003fc00fe1fe0787f3
  | 2, 10 => 0x3fffffffffffffffffffe1e6678efffe1f8f3e000000000000000003f000000000000000000000000000000000000000000000000000003fffffe3ff8fffffffffffe7e7ff03c1ff8ffe000000000000000003fffffffffffffc0ffe1ffff87ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bd1e4afc892ff02bf87f81e1fcc99d17e0b0725697558be1e19f8de0783c6179b8cccb3366665559ae489225524dfffff0001fffff800fd015f82003f5553d5afaf801ef12545928d224b740ade1fa0507f3248a12082409f0f17c7a82800a33ffffffffff92aab0a95555ffd43
  | 0, 1 => 0x2feedffffc0aaac2a55557ff50f49d2b5d76ffffffade1fffffef3fd011200003f5553d5aaaa800af1b62fdaa8906fd7cff7ffea007fc248a5f8f3e09f0f17c7f87999e3bf407ffc800fd554f56bfff807fcdb754d871a360f0e83852d1994cbfffc482090ffffffffeaaa002bc
  | 0, 2 => 0x248a5f8a2409f0f17c7f87801e32daba6d72ddfffff5f1ffffffa8cfd015f82003f5553d5afaf801ef1b62c4820906fd7cff7eaaa002bc24005f8200095051542f87801e33f40448176ffd554f56aaaa7fabfb6d01b5dc8adaa516a2807fe003c92297e289027c3c5f1fe1e0078c
  | 0, 3 => 0x2fe000dffdbfffffffaaa9feafd2f4425604d4bfc0afe0ab587ab092248954937fffffd5afffffeaf3c9f2f5d7ef92aab0891555ffc43db75edf7dbf60f0e83857d7ff5cff62c482090ffd7cff7eaaa002bcb42ef6a7ecad00fd407d529e153c00000000006d554f56aaaa002bc
  | 0, 4 => 0xb42e1b50376d00fd407807e1e0300003b7df6f6d554f56bffffffff492fe4a2375255ae95d7f801ffc00bfa81f7ff02aab0a94141ff843e4787fe379b9dcdb776fe7d55fbf4bd2b5f76ffffff8fc1fffffee3fd8b1208243ff5f3fdfaaa800af349d3b7df6ffffff8dc1ffffffe3
  | 0, 5 => 0xdbffa07dfff6afaeabd0787fe1cdbf6fdabfb26fffcfffffea787fffd793e6179bfdddbf7eeeed55bfff5e5ff8de6ff776fdfbfbf557ffdb75a075dbf60f0e8380787fe1cdbd6eec83da6c3fcf0fe1fe1e07d6d015f82001b5553d5afaf801ef092295a289027c3c5f1fe0a0078c
  | 0, 6 => 0xfd01fff20024000000055560150393e8f9a5f6e7f3edfdfb9b556effd015682003f5553d5afaa801ef2d0b86d40ddd956ba574ab587ab0248a5f8f3e12a5a2a9d52d1994ca4291137c2593c030f01e01e1f82248a5f8a2409f0f17c7f87801e336dd6b5d76ffffffade1fffffef3
  | 0, 7 => 0xe4fa7feb7db9fcfb7f7fe7d55fbc0bfbb7e89002aab0a9555580540fdfb3e697dbffdfbfffeeed55bfffffc48209092aab0a94000000004bd1e4afc889aa516a2d529e153f662e81f4f8da968aa741e1e6072248ab278e5c9f0f17c7ad2e66b376dd681c307b5697558ab4b99acd
  | 0, 8 => 0x405024214892dd02b786e8141bcc92297e3cf827c3c5f1fe1e6678e02fe000dffc0aaac2a50001fe00c0003b7df6f000000001555ffd43fffffffffff6ffaebfd7fd7fffcf6dd681c307d83c3a0e01e1998714bd1e4afc880aa002a05501e150c09d3b7df6f002830081555ffd43
  | 0, 9 => 0xffd1ffffc8bfff53ffaffffe1ffd240792880049540a561fe0007f06d01ffa2001b5553d5afff801ff2489225524dfffffa561fffffab0db75a070c1f60f0e8380786661c7d1e0fdc5e6f7336dcdb99fd566ffffffffffffffffffffffffffffff407ffc80090000000155580540
  | 0, 10 => 0xffff1208e5fffffffffaaa866af781e0f5c5efe3332ccd999dd7e6bfffff6afecbffffffffffa9e1ffd2f440020004bfc0afe0aa0002b0248a568f2c09f0f17c7f82981e392f4792bf224bfc0afe1fe0787f3b6249b54937ffffd542fffffea3393e8f9a5f682a2a0a9511155443
  | 0, 11 => 0xffff12082424aaac2a5000000003f62d7e3cf8ffd7cff7febe667beb42e1b50377f55ffd5faafe1eaf3ffffffffffb7ebf5f9ff5ffffcf248a5f8f3e00a0a02855051994080003b7dc68000000001555e6542248a5f8f3e09f0f17c7f87999e3a4a9225724dfffff0f01fffffa80
  | 0, 12 => 0x2d0000dc880aa002a00001e000dbf6d7e3cf86fffcffffebe667bef47e3f717fe488ac22544575f10e489225524dffffff56bfffffabc9024edf7dbe4000c0005557ff50f6dd681c307d83c3a0e01e199871e4787fe379a0888822454555550ffffffffffffffffffffffffffff
  | 0, 13 => 0xfffffffa243fffffffffffe01ff2d2b97f7cfdb7c3f5f1fe1fe7f8e240a1b00360900f140780781803124079288006d554f56bfea007fc6fdb1208241bfff3fffaaa800af2d0b86d40ddb403f501e01f8780cfd01fff2003f5553d5afffe01ff12fff92bfff4bfebaff5fe07fff3
  | 0, 14 => 0xe0783c6179bbdddbf7eeeed55bff81e0f185e6ef776fdfbbbb556ffffffffffffedfafd7e7fd7ffff3fd1f8fdc5fff733fdcdf99fd7e6fffff5f8f3e3fffffffffaf999ef9bf47febf226ffd4ffebffe787fffd8bffff3e3ff5f3fdfffff99ff80003b7df6f6d554f56bffffffff
  | 0, 15 => 0x902409501364000c00000561e003c9f2f5d7efffffffdfbfffffeff4bd1e4afc89bff53ffaffa9e1ffc000000000049540a560aa0002b0248a5f8f3e09f0f17c7f87999e3bf407da8800fd554f56bfea007fc0000eda7da8000000005551f950f81e0f185e6eb772edf9bb9556fb
  | 1, 0 => 0x248a568f2c09f0f17c7f82981e39bf6ffebffa6fffcffffffe7e7ff0080448f0800f0003c0780181e0892297e3cf827c3c5f1fe1e6678e0000000000000000000000000001034090a52243f008fc1b80506e34bd1e4afc892ff02bf87f81e1fcc92297e3cf827c3c5f1fe1e6678e
  | 1, 1 => 0x248a5f8f3e1bf5f3fdffaf999efbfffc482090ffffffffeaaa002bc1b87801c864623248890182aa0412f4792bf224abc0aae15e0785734bd1e4afc892ff02bf87f81e1fcf6fd793ff27dbfc3afe1fe1f9ff34b51a020c0920f028380780601c492297e3cf827c3c5f1fe1e6678e
  | 1, 2 => 0x248a5f8fffc9f0f17c7f879ffe3f91e1ff8de6e3332ccd9d9d5576be0783c6179b8cccb3366665559ac0201123c20028000a014006050202fe095dffc0aaac2a50057fe00ffffd7e2890fffffffffebe007bc902400500164000c000000606001b62ffebcf86fd7cff7fffe667fe
  | 1, 3 => 0xe4783e6179b9dcdb776ee6d55bbed2b86d60ddb7c3f5f1ea1f87a8c405064a34890dc023707e0141f8f6dd681c307fd7d7f5eabeb99afdffffffffffedfafd7e7fd7ffff3c92297e3cf82683c5a1f41e6650ee0783c6179bbdddbf7eeeed55bfff62fffe890ffd7cff7ffff807fc
  | 1, 4 => 0x1205028180280000c3fdd7ffcb07fd7d7f5ebfff99ffdd901a070003605028180786001c381e1f38de6e3732cdd9f99557ebf47e3f717ffcccef33766775f9ac0b680037fa02aa80a940007e003e0783c6179b9dcdb776ee6d55bbff407fe8800fd554f56bffe007fc
  | 1, 5 => 0xf47e3e617dbdccff737e66d559bffffc482090ffffffffeaaa002bcffff1258257ffffffffaaae06af2489225524dfffff550bfffffa8cfd793e6179bccccb3366665559ad25449085224b740ade1ba0506f392248954937fffffd5afffffeaf2dbf86d77ffb6abf5a9e01fff80f
  | 1, 6 => 0xff7fbb70f7ff0fffc3f87fe7e1f40bf80037ff02aab0a940007f803fffff6afecbffffffffffa9e1ffed0b86d40ddb403f501e01f8780cf6febf7dffffffff7f7ffffffbbc000000000000000000000000000fffffffffff6ffaebfd7fd7fffcc92297e3cf827c3c5f1fe1e6678e
  | 1, 7 => 0xf47e3f717fffddfff7feeff5fbfdb62d7e3cf86fd7cff7febe667befd793e6179a4888822444455510ffffec9e397ffffffffebeb99afddb75000000360f0e8380280000c36dd681c307d83c3a0e01e199871fd01fff2003f5553d5afffe01ff06c17065a09180c12020464aa910
  | 1, 8 => 0x2fe000d3e00aaac2a500019800bf4bfffc8ddfd57ff57ffff87ffcfffffffffff6ffaebfd7fd7fffcff62fffe890ffd7cff7ffff807fc248a5f8f3e09f0f17c7f87999e392f4792bf226ffd4ffebfea787ff4bd1e4afc892ff02bf87f81e1fcffffffffffffffffffffffffffff
  | 1, 9 => 0x92248954937ffffc0007ffffe00381f8f185ffe333bccdd99957e6b4bd1e4afc892ff02bf87f81e1fcf93e8f9a5f6e3b3acedd9995566b02fe000dffdbfffffffaaa9feafd2545928d2200000a0e00000057326fe5f8fffc9fafd7e7f879ffe3c02280034f8028280a1400066002
  | 1, 10 => 0xe0f83c6979b8fccb3f66e6555baf6dd681c000d83c3a0e01e180070b42e1b50376d00fd407807e1e032d0b86d40ddb403f501e01f8780c92248954937ffffc0007ffffe000000025404d0000000000158780092248954937ffffe8187ffffe0c2489225524dfffff500bfffff80c
  | 1, 11 => 0xffff568f2c3fffffffffaa981efbffffffffffb7ebf5f9ff5ffffcfe47a3f617fb9ccfb737e67d5d9bc0bf80037b202aab0a9400078003db258954937ffffe9587ffffeac009d000030700283008000019801fd01fff2003f5553d5afffe01ff00003b7df6f000000001555ffd43
  | 1, 12 => 0x2fe000dffc0aaac2a50001fe00dbf47dabf226ffd4ffebfea787ffffffffffffe4aaac2a55557ff50c0003b7df6f000000001555ffd43fffffffa2424aaac2a555560150092297e3cb027c3c5f1fe1e6078effdb1208243ffff3fffaaa800af092297f7cfd27c3c5f1fe1fe7f8e
  | 1, 13 => 0x2e0000374000ac00500001e003f407ffc800fd554f56bfff807fc6d011200001b5553d5aaaa800af3f407ffc800fd554f56bfff807fc00000000001b5553d5aaaa800af3fffc482090ffffffffeaaa002bcfd8bffff3e3ff5f3fdfffff99ffbffffffffff92aab0a95555ffd43
  | 1, 14 => 0xb6ae9b5cb77ffffc2857ffffe001b407da88006d554f56bfea007fc248affffffc9f0f17c7fd7ffff3c0001361c6800000000141466502ffff1208243ffffffffaaa800af3fffc482090ffffffffeaaa002bce0783c6179bacdcbb3e66e5559efffffffe890ffffffffffff807fc
  | 1, 15 => 0x4bd1448f0812ff02bf87a8181ecb6dd6a5c34fd83c3a0e01f59f871fd2ffff2377f55ffd5ffffe1fff2d0006d4000b4014500a01f8000c4bd1e4afc892ff02bf87f81e1fcc0a1b067a19008890204444aa900ffff1b58377ffffffffaafe1eaf2d0b8480090b403f501e00a0000c
  | 2, 0 => 0xffd1f6afc8bfff53ffaffa9e1ffedaba6d72dd92aab0a15555ff800db75a070c1f60f0e8380786661c7ffffffe890ffffffffffff807fc0000000000090051402802800033ffffffffffdbfebaff5ff5ffff39224cdd6937ffffc1407fffffe012d47929f22483c0a0e15e078573
  | 2, 1 => 0xf07c3c7179fccccf3366667579ac000281c30700000000014199841248a5f8f3e1bf5f3fdffaf999ef8000000000025414550aa0a0028c4bd1edffdbd2ff02bf87fd7fffcc0003929f2200000000154078543b42efff7ffed00fd407d57fff53f81e0f185e6e3332ccd99995566b
  | 2, 2 => 0x6fdbf6afec92ffa2bfd7f81e1fcff407da8800fd554f56bfea007fcffff5f8f3e3fffffffffaf999efb81e0f185e6e7336dcdb99b5566ffffff6aa243ffffffffffa801ff3a5e4f185e6eb772edf9bb9556fb00000005dbc000000000001fe00fff47ffff22fffd4ffebffff87ff
  | 2, 3 => 0xfd25fff2017f555fd5afffe07ff3f407ffcb07fd554f56bfff99ffd92fe005dffe4aaac2a50007fe00d2f4792bf224bfc0afe1fe0787f3fd01fff2003f5553d5afffe01ff3fffc4837ffffffffffeaaa7fabf02fe00082400aaac2a50000000000bf80037ff02aab0a940007f803
  | 2, 4 => 0xdb75a020c0b60f0e8380780601c7f407ffdf6ffd554f56bffffffff0000edf200000000000555601503ffffffffffdabebaaf55f5ffd73db75a070c1e40a0c0200506661052f4792bf224bfc0afe1fe0787f3fd01fff2137f5553d5afffe1fff00003b7df6f000000001555ffd43
  | 2, 5 => 0xfd8bffff3e24a0a0285555799509bf6ffebffa4bfe8aff5ff47e7f32400120000095051542a82800a33ff6ffffffaffffcffffffffe7ffffff1208243ffffffffaaa800af000000000006d554f56aaaa002bcffffffffffedaafd6a7d57fff53ed0b86d40dd9002b001401587800
  | 2, 6 => 0xffffffff3e3ffffffffffff99ffbffffffffb2fffffffffffff87ff49010000001255029582a8000ac1260792bc204bd40af61fe0607f224805f8f0809f0517c2f87981e392f4792bf2203e800f81f40787c3ffffffffffe4faac3e57d57fff0ffffd7e3cf8b7ebf5f9fe1e6678e
  | 2, 7 => 0xffd11208003fff53ffaaaa800af3f407ffc800b5414550bf5f807ccffff12082436ffaebfd2a8000ac3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff607fffc20ffd54ff6bfffe07fefffff6afecb6ffaebfd7f81e1fcd240792880000000000154000540
  | 2, 8 => 0x4bd1e4aa0012ff02bf87f8001fc3ff47ffff2292a800a81555f85436fdbffaffe89faf17e7fd79f9f3c92297e3cf803c280f15e1466782fffffffffffffffffffffffffffff62ffffcf8b7c3c5f1ff5fe67cefffffffffffffffffffffffffffffffc482090b7ebf5f9ea0a0028c
  | 2, 9 => 0xfffff6afeca4aaac2a55501e150c020000200003c000f00a000028024005f82000000000005050014012f4400200002a800a8000000000fd01fff2003655029587fd601fc00001120800014000501e0000780ffd1fffa003fff53ffafffe01ff3ff47ffff22dbfc0afe1ff5f87f3
  | 2, 10 => 0x3fffffffffffffffffffffffffffffff5f8f3e24aaac2a550519940bf40448000090000000000000000248a12082400a0a0285000000003fffffebffafffffffffffe7e7ff6fdbffaffe80aaa02a55551f950ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 343 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 343 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 343 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 343 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 28
  | 7 => 460
  | 8 => 468
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfcc73906f792e894f5389e9af122a658df180709de286f56ceede554c57362dbc1ed3c40be67bfb3bdf32c63ba540b84a6dae61f9cef7f369675d52a941b8b30843d21507dfaf39f7a3aa21477e0581a61bfc0895d88dc4e5cd618f9409ae5e33f4582c023200de61b4fce3806e4dad0
  | 7, 0 => 0x1e502afe1e4bb9171df2033f1dd37b561cadccc41c60ea6b1c58d3871bf5e1041abab8251aa030a6195cd326190d62d61881bb0a18780cfb1874ded01823ad1117bf34b4175808f0166030cc15c96317153e33c3152e337514ba806414a27132149189b614039190137d159a13525e1412c267c91288ee5b12373fbc1101aadf106f59aa0fb4034e0f9bb3750f03be340e586b1a0e150fb00dba13390ce706bd0cde70a10c902a490c56ccd00c51f0e90bfe21200b918e6c0b66c6c60aec1de60a35e04f0891d3ec076ca8b50752c675070a751206eb86ba06e51c2a05d5497305a4cc090453a716037872b202df34f902af43b60218019b0104198300bd3370
  | 7, 1 => 0x446036eb4398d6e6438a343e42281bed41c1df4a41ac323140bdba3d404457483f61959f3f5ad71c3f0ca2f23d2e7dc53c763adf3bb7bdcc3b56b80b3a15bdcf395d73d236c2c61036630e693652973f34dbcbf6328181fc323ea4b33226858531e4291430fc9c9530be63352fce003c2ea2529b2e51cea52d9f33e42c680b9e2bbf38c12bb3d4342b57f9062b46e2812b03cfe62ae907422adb17f528a985ec28727a44283e128928124cda278a8ea8278a5c5027658a0526cf67d326c4706526bb0ee126668a432650a4c82634f4c425fbf885252993fe24d1ae5b248f15d723daaaca23668a52233cdc41227764612273fc4021811b9d20ef212b208cfc25
  | 7, 2 => 0x6548fcf364e4a61b63e0daa362f9466b62f2ad8e62e9a1cf62d1bbfe6236c44d61b2090b5fd6473d5fc444005f57bf115ef28c9d5ec9502f5e53586b5e0501665dfd2e695d2738d75c8581a55c6f06355c4423e25c19f3645c13b8715b2f385c5a9e3d925a25d20559b96e775973576b58ee55845821f3d65801c42a57896fd056b5173b5627727b560ede9a560b0546550f262354ff35225442c47553637f59529eb81251d60f3150ffbcde50163bdf4fe997fa4eddeff44ec40e8a4e04f6154d3320ad4cdeec904cd8aeda4cd215fd4c83a5fa4bf6ce9c4bd606374abd17144aa167104a1cc89e495d7fa1493727804884a17c48805e2248471d16464e6ea4
  | 7, 3 => 0x9114064c90fb7e4b90c20f4b905fae468f4736618e2cdb3d8b8c1a448abe55c88aa8e5f589b5f8108955c375875bae1686d2dcde85b558cd847892e4846045eb8422344c83c67bf483bdb7d7836a57f88338b34d82c43cda8215a0808114bdd581123de17f0d5c5f7e1641fe7e09bf007caee35a7c8e66227bf5e21c7b35e33179269ed078af36c17897571877d0a0647756b3d076ce39f6768628ac760eb67b7567283f750cc31e74f1ac8e74c34c0c7473effc72b66a12715faa2e713b168570f069656eb3f09e6e57fb536de78ef06c8448876c0ef7276bf508ef6bcd3a716b7f01cc6af397156a9dabb869840b4f673ef015672a9d2f6602c52a65539065
  | 7, 4 => 0xb7abe818b777c4cfb7599c14b739b4d9b55bb435b500b7beb398956eb390fb10b2df2d80b2789a5bb2115aa0b17be717aef18a41aeac7f4fae996afaae322b3fad062a91acc4bd5cacb0f4eaac523555ac2c6002ac20b071ab5dfb1eab1e6490ab15b541aafa63baa9a9145ba9998792a964a337a73e3472a67bea5ba4cde5cda4a9a228a3c6529da323c780a17419bfa13bc272a0c97d86a0b572eaa04b1ff39f3b1ca49ee8402f9e3c8ef89db3b2ca9d94ea5e9d693aad9d1992669cbee8b19c9face29b02a3d699d39a8b993a630597bb0c79979656a29709c67596a425cb96908a20967bdb7196319dc494aba7e193dbdd189254013c91a1805b919a97cf
  | 7, 5 => 0xdb126aabdaf1cd85dac79d07d9e84218d9541a87d8b3a6c1d76134f7d74b9fccd6cf9d79d63f6913d5fe0f03d4d75b0cd4b8aee9d3e51f19d3984e2ad2f06e18d2b03036d234f3ead17678aed168923cd15ac8aad14c61b5d0100f4bcfb91ec9cf007eb0ced100d5ce860bb7ce85770acd97494dcd7b9949cd3d5fe9cc63f5ddcc3a8fe7cb214f4fc8c84686c861f688c83e3575c7d6f5bac62dc337c5ce7ccec5c6048cc57678aac52bd675c506b13dc2d78657c2d18c7bc1e6d52bc18604b2c17e92afc0ad2d79c03691f8bfb78c9abf6b63e0be80d422be4ea189bdc48788bda6d551bb8b5491ba28122bb9012b50b8dfe71fb8c36772b7b5fe2fb7ae08a2
  | 7, 6 => 0xfb48ea22fb3c0fc5fab9d6acf7f4781ff7ae3510f75ce064f65f197bf64e45d9f5dd898ff47c8197f41548bef3e928d1f2713c5bf26323a3f1fdc921f1cc1a80f180fe26f16413b5f0f98832f0efa983f008d9a9f002dabeeff34a12ee5ea42fee5c41c7ee330f85ecad6d1cec953893ec3446d8eb8a9a0eeb7388ebeb31f22aeae381f2ead661acea993233e95de944e8bdf12de875cb50e804970ae7e0b397e73c13c8e63a5bb8e4b57172e4b06ecde42b15fce25b2778e252651de24d3f82e1e899f6e0cbc117e0466f40df281c36de83f0e0de495e59de096a95dc3ecb7bdc185a64dbef145fdbb49797db8b9fa6db89aee9db8828b0db640746db5565ae
  | 7, 7 => 0xffdf9f6affa8cb86ff68985bfed01455fe9888c1fd3b8b21fcef2995fcd4e632fc6ae0b8fc16a82bfbec77adfb762a92
  | 8, 0 => 0x27335ae826e82b01263c19f42629e4ba254a64ef24ebbc0224582c842406283b23771c992337f35b224ab559216a7a5e20413c611f6c42e51f598dcd1df557b81cb620801c4f9d401b7a5e6c1aea0a4d1a69146e1a19358c18f6971717beeb92168f19c1165c07191634e8be1398ef5013741cbf13172ba712afea60127e08431212504612034bf411aa665d0fd78a7a0f3ad1d20dd52f760dcb36fc0d82bce40c773f860ab35a530a7c280e0a6e173a0a39349c0a332f510a2c156509c00ece074f616d072b442106f85203068a022605576b58053879fc04c06354048b09aa02aad2c5029f3d0302364b0c019e5401012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x44a1f912449bf73f4424224d43ef3faf428f55044273a13c41bedf3841579f7d41063c8740cb0052404bf1993f96d4a93f3c68383ef803273e70b6583d421e443ceb48163c5548163bef7fd43b6409d33b6203c23ac240543a93fdb63a4adc8f394fb8b438e13390378e462f37839df3375cae6737599ab236b8da2f3674907336703943357b3705353ad8eb351f28e73517af453415ef49340a2dc33380ffa7326090e231cd2cc2316461b02efb36e42ee480802e8161812e5e87332d85324f2c76797b2c54b4db2b6edaf12b61d0852a7f57d22a709c152a4383fa2a03bd0c29bd37e2298a64c9292cd5a028f77bf628c93b4a28501ec7279ef90527700177
  | 8, 2 => 0x696c7d4d68cac957689a8b93687be4eb686b79bd67fe4364670c27f9668492776673a3f3661c891c65a3f96a658d4dec657e3cb16548fcf365141a55648b31c7641f140363e0daa3632cf898623d59bb61cbcfb861c4ca0960de9ed75f0070025ee1b02f5e7a70745e46c38d5e10b92b5d9313835d7a22bc5d16d8ca5b642e405b0a368f5abc8ed05a3189ca5a04d7e258afec95582b812f5709eed657071c3856cab3625648323b562090c7547a381d5288adbf4f8361d94f23b3f54ddd2f934d654bd94c3413564c197ce34beff0934ba432784b8bd0864982a83a48c49ed04881287348729a8748262bfc4729fcca467d24f3465f8381462a81b7460f7327
  | 8, 3 => 0x878f7c00873abcfc869920c3863e8dca863dcb3485d3cf8785a5fba684cb225e848e7339847d64f584515c628379858d8338b34d8059a252800163fe7fd0a08c7f3218677f19460a7e29b6107e22d36f7ddf8e827dc3de7e7d8efbe07cd1c3137c5139427c29ac4f7be224367b6994847b34b1e67b0410d47a73dcc57a72d5957a4a86af79eac4a4781b5a2d7703944876f5200b7610422375f5044775a33844758352767433b9e773f2d57473d6544573c806ee739aba4d72973ea3723112c2722f1a60716e180b712eded3706ee5426ff842d26fdeeb236efb5b9c6ecdba586def1a866d58edfc6c7230226c2af9786c21c35c6bdfc9916b6945db6aad1ab5
  | 8, 4 => 0xac0707d9ac03c689abd1ae2faba72f48ab5143c1ab24231eaaab0016aa8f5ebaaa0ea173a9fe99aea9dcb0daa8b166afa86d7689a854886da8249728a7b45779a7a52599a7325707a6cad64ca6c36e48a641cd3da6132c8fa5e1048ba595d4a4a4c972f6a45d8df3a2dc573ea2bcd0bba23a47c4a12276089fe86e8d9fdffdca9f7083209d5b548d9d4e86f59d4346a798a02c33971b78fa95cf9faa9575775e94ba15be93ef512a93bc194992e93b1e925f47ca9193bfe8916cbbed913ca0a890ca03d590bff9e990bdf752904481bd8ff294fe8fd5b8278f76f72b8e51afca8d8d8c8c8bd5dd3d8b44b64e8af104c38a80765f89bf663988d9bf08887d9a7e
  | 8, 5 => 0xcd75390ecd087d4bccf611f9cc48fdc4cb9ed109cb56f0a8cb4cccc0cb0bf4d2caea6e3dcad798a1caada87dca5fb61aca247a61c9d64155c8ca003fc8056c20c705df31c6baaf4ac6ac745fc6961c3bc5abd254c57678aac541960cc4c3a943c31a71ffc2797b39c2054b3fc1c961a3c1c7c6d9c01f313fbffa6377bf45b7d7be46a967be447e4cbe3cff8dbdadf2e6bda79e73bceb6dddbcd86f7ebcb2b5c1bc61b383bbe65413baf6b536ba7e2584ba5dd02cba193071ba0fad65b91526ddb7f3667ab6e81122b6074455b5f3d32ab5c96880b428e0a8b3a73663b36f1e86b2eae545b1e4d48fafe6373aafb0dd90af18598aada8e087ac905a35ac36fad4
  | 8, 6 => 0xf2b86089f1c13b9ff16dda4df1551f9cf110d2ecf0cb414af0c94cbff09436cef02010b5efa70086ef56e089edc89cd9ed4cb68cec49cb77eb6e52dfe9ece1f0e9c11186e9b0e5b2e955a311e90c618ae7b46f4be7489cb8e6c9add1e6666fb2e646e807e5b9d19ce5439b84e4f1973be4ee52bee4c3df4fe2b31bb3e2699555e25122e0e1daa23be144e1cae079795be052c65fdff6d8e6df80c0bcdf6958f2df632782df3590d5deea97d0dd2676c2dcdb46dbdb34880bda3e4308d7575791d72c1efbd54dbb4ed4f48d21d4029aa7d3803890d3261dd9d303e22ad170931fd134612bd12c9509cfe6e6c3cf7e006acf56029bcf2bfc21cecdbb2dcd8669b3
  | 8, 7 => 0xff4ee851fdae81a5fd7c02acfcd07d12fba678c4fb7f6cb6fb615ed6f9cf5244f7e6f7f4f7e43a7df7705476f6b1a46cf5fca222f5d284e5f589f083f4a87c20f3e99500f3af6996f2d80fa1f2d2750b
  | 9, 0 => 0xfbec77adf4ea3e47dec9a6b6ddcd7784dac79d07d292fa8ecbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707be7163e7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc3dd5d1c12a92cbe4227957f715d593211467593813753dcd12859ef0120d0f3e0a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x423004a9806110c434c07088621a6038041105300c221886980a0118204c01382ca006010460105300803108098010118104c0300842126009c16500300e2202801804110c310c05888c18a602c4460c5301c02108498031118314c0608c620a60304631053018231882980c6084254c01008c1026010062101300c02108498020118204c0230200826010062101300
  | 7, 0 => 0x140710080118214804000c814402006050c201001b0429008000a038804000b014402000000000100310809000000602880400629884020005806200001b04290080181410804000000000200354d42010000c05100800d535080400c222a400002540a2010023020900000d502880400c09884020042109201001b28010000019028804008c08240000000000000020a051000010842480000c0a084020045115201
  | 7, 1 => 0x210849008018025480000c420a4000000000000000048a9000001203880400c682c40000421092010002a09100000062148000000000002000580a200000240310080000000000008282c40000620d52010002a0a10000180454800000900c40000620d5201003088a9000001600880000c082c4020062115200001084290080184204800008a22a4000000016100001300310000105410804004210a4020005812200
  | 7, 2 => 0x12a0910080118204800006a82440200610952000020a821008000000000400c082c40200415042010012a0310000000000000002a8a84000000000000000a80310000000000000000000000000460852010032a86100800000000040003082400000580a2010002a0a10000180454800006298840200654022000002c0510080000000004008621a40200314c4201003108a900000000000000042210400004540a200
  | 7, 3 => 0x4051000018c454804002c8144000000000000003020b1008000000000000c682c400006540e201002288a900000d9400800000910a4000046041200002306a9008010c43480400c020a400004609520000218869008011502880400c422a4020005915200000240710080012038804000a200400000581220100000000000001201880400090044000060109200000240310080000000000004210a4000016500200
  | 7, 4 => 0x8000001840000c682c40000260412000010801100000d5350804000100c40000151042010012a4a10000188404800002c824400000480620000108401000018845480400641924020000000001002288a90000095048800008c18a402006050c201003108a90080054048800000000000200048412000002c091008000000000000c020a40000254942010031a0b100000c4410804000b0244020061115201
  | 7, 5 => 0xb080800c8324804000000000000460c5201003028610080188414800002a81440000620d52010012a4a1008018425480000000000000025494201000aa0110000184454804008c10a402000580a200002304a90000000000000002a8a8400006111520100080209000000000000000c622a402000491520100000000008001600880000c622a402000000000100108051000000602880000c012a4000041406200
  | 7, 6 => 0x3086a90080012008800000b0aa4000026041200000aa0310080118214804004a92840000611092000022a0310000180414800002ca004000000016101002304290080101400800002ca00400000480a201003108290000084058800008a22a402000580620000102401000019502880000c0988402004310420100000000008001505080000000000000060109200001906490080019028804008220a40000460c5201
  | 7, 7 => 0x5505880400c282c4000000000000003086a9008000000000000c420240000000061000030886900800120288040000000000000480a201002288a9008018d058800008a22a402000000000000000000000019502880400c212a400004210920000000030800011835480400c0988402000000000000000000008011825480000010144000010041200000000b08000012028800000920a400001540e201
  | 7, 8 => 0x2a0a1000018845480000c221a402000540a200000802090000184434804000000000000000000010000c071008000000000000ca212402001640a2000002a011000000000000000030144000021085200003108290000098104800000922a40000008062000002c0510000095250800000002c202000640a201003088a9000005940080000c221240200265042010002c011000001604880000c21aa4020000016100
  | 7, 9 => 0xaa0310000002028800000000000000054162000000c0710080016018804000101440000051002000002c031000009503880400071aa4020020480200001084290000184424804004a80c402003540620100230409000001902880400c620a40200611092010012a4a1008001a21080000c082c4020060416201000b2801000010441480000420a84000065085201000aa2a100000d821480400c022a4000061095200
  | 7, 10 => 0x132821008001601880400c422a40200421092000002c4a900800163548040000000000001545420100014429000000005840000c620a4020021085200002304a9000018c414804000110a400000480a200003020b100800d9400800000000000000000000010031a0b10000118104800006c10a4020063109201000240110000184454800000000000000411052000002c0710080118254800000301c4020040500200
  | 7, 11 => 0x40104800000000000000460d5201003004a9000018445480400c682c40000058122000000c051000018c42480400c622a402000000000000130209000018c424804000512a4000000806200000a80510000084048800002081440000048062000002c0710080095250800002a81440200254022000002c071008005400880000000000020045115200000042090000016018804000b00c4000015454200
  | 7, 12 => 0x302821008018042480000ca80c4000005895200003108a90000016150800000000000000430c42010002c2090000195048804004ca084020041105200000000308000099410804006421840200000000000022a0710080059008800008c0824000063416200003084a90000055150804000322a4020000000000000aa091000005515080400c21aa402000588520000000000000018445480000000000000000000001
  | 7, 13 => 0x12028800004210a402000280e2010002c8a9008001200880000c020a4000005406200001b0429008005504880400030144020021085200001aa6a10080118354804008c1024000061101200000aa2a10080101400800004212a4000000000000002306a90080195018804002c8144000065412200000aa2a100000190288040000000002000580620000000000000010c43480400c022a4000020480200
  | 7, 14 => 0xb080001883548040001014400004140220000000030800018025480000000000000000000000003188a9008008421480400000000020000000000
  | 8, 0 => 0x8a080000003144040000014200000010110000000000000000000000000000042000000006100000000b0800000004840000000000020000016100000000108000000400400000010a200000009510100000010800000005840000000aa200000000a100000004208000000000000000000c20000000061000000001080000004044000000000002000009410100000820800000000000000000000000000006100
  | 8, 1 => 0xa880000002104000000190202000000a10000000090800000000000000000142020000006100000000308000000018404000000420000001151000000042880000000484000000014200000008510100000420800000005840000000042000000000000000000908080000250404000002a200000009410100000070808000000000400001aa2020000115100000000b08080000018400000000c2020000095100
  | 8, 2 => 0x428808000002840000000000000000016100000000908000000214404000002c2000000016101000000708080000000000000001c20200001091000000082880000000184040000014200000000610100000400800000005840400000000020000016101000000108000000048400000002a20000000941000000020080000000000000000024200000001210000000000008000005840400000000020000016100
  | 8, 3 => 0x308080000028404000002c2000000002100000008a8808000042040000000000020000000001000000000000000058404000000c2020000104100000000000080000000000000002c202000000a100000008288000000404400000002c200000010c101000004088000000204400000000c20000001001000000009080800001004000000000002000001210000000000000000005040000002002000000000000
  | 8, 4 => 0x8a88080000028404000000c2020000104101000008a88080000254404000022820000000021000000000000800002544000000218202000000a100000000508080000038404000010a200000000000000000000008000025440000000822000000055100000000308080000018400000000c2000000012101000000708080000048400000002c2020000016101000002a0808000005040000002182020000055100
  | 8, 5 => 0x508000000000004000020a200000000000000000050808000003840400000142000000006100000000000000000038404000001c2020000002100000000708080000058404000000c202000010810100000030808000000000000000042000000006101000002a08000000018404000020a2020000012100000000000080000000004000002c202000000e10100000000000000041440400000142020000006100
  | 8, 6 => 0x30808000042440000001902020000105100000000908080000038404000020a2020000095100000000000000000018400000021220000000161010000005080800004144040000080200000000610100000000000000020040000000000020000100100000000908000000000000000012820000000121000000009080000003544040000000002000001510000000840800000021040000000142020000085101
  | 8, 7 => 0x8a8800000002840400000aa202000000a10100000840800000035440400000aa2000000054100000008208000000000000000000000000000d510100000030800000020440000000000000000012100000000b08000000000000000001c2020000041100000000000000000058404000000c2020000016100000000a08000000420400000002c20200000161010000003080800000184000000000002000000a100
  | 8, 8 => 0x908000000028404000021820200000061010000009080000004344040000000000000000a10000000620808000005840400001082020000000000000004208080000410404000001420000000d41010000084080800004504000000004200000001610000000090808000004840400000aa202000000000100000010800000005840400001002000000012100000000000080000424404000010a2000000016100
  | 8, 9 => 0x10800000002840000000042000000012101000008208080000200400000002420200000000010000082080800003244040000108202000009410000000090808000005840000000042000000104101000000908000000058400000012a2020000054100000002a08000000048404000002a20000000841000000003080000000284040000192202000011510000000848808000003840400000822000000109101
  | 8, 10 => 0x308000000410400000001420000000c4101000008088000000254404000001420200000841000000007080800000184000000014202000000a1010000001080000001544000000102200000000e101000004a88080000058404000002820000000061000000086080800000284000000024202000010c1010000005080800004504040000014200000000a100000000000000000424400000000c2000000084101
  | 8, 11 => 0xb08000000008400000000000000000c410100000030808000000000400000042000000114100000000508080000000000000002c200000011410100000000008000035040400000242020000114101000002a8808000032040400000822000000000000000000b0800000005840000000042000000115101000002088000000324404000002c202000001610000000090808000032440400000142020000095101
  | 8, 12 => 0x6a080800000084000000024202000005410000000090800000035040400000aa202000010810100000090808000032040400000242020000055101000006408080000314404000000c2000000012101000002a08080000038404000022a202000001610000000030808000025040000000142020000000001000008a0808000000000400001aa202000000e101000004288080000028400000021a2020000095100
  | 8, 13 => 0x2a88080000400400000012a20000000c5101000000000000000000004000000420000000000010000009080000001504040000024202000000e101000002a08080000048400000001c2020000105100000000308000000000004000010a200000000a100000008a8800000043440400000242020000085101000000308000000028400000002c2020000016100000008688080000310404000002420000000c4101
  | 8, 14 => 0x8000003840400002102000000041100000004a08080000058400000022a20200000061010000009080000004204040000024202000000a1000000005080800003544040000210202000000a10000000200800000031440400002122020000002100
  | 9, 0 => 0x40000000002000000000100000000008000000000000000000000000000000000000000080000000000000000000000000000010000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000800000000040000000000000000000100000000000000000000400000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 453 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 453 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 407 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 407 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282304568374416591251312052048756736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_102314__k11_aux

theorem PEqualNP.Outside.V_meta_102314__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304568374416591251312052048756736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304568374416591251312052048756736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102314__k11_aux.upper, PEqualNP.Outside.V_meta_102314__k11_aux.lower⟩
