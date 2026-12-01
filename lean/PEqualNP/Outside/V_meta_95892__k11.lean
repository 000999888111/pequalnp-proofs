import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95892__k11_aux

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

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x7ff07ff57ff57ff07ff07ff57ff57ff07ff07ff57ff57ff07ff07ff57ff57ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x337777ff777777ff337777ff777777ff337777ff777777ff337777ff777777ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5f0fff5f5f5fff0f5f0fff5f5f5fff0f5f0fff5f5f5fff0f5f0fff5f5f5fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x577757775777577757ff57ff57ff57ff577757775777577757ff57ff57ff57ff
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x57577777575777775757ffff5757ffff57577777575777775757ffff5757ffff
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x35707ff575757ff035707ff575757ff035707ff575757ff035707ff575757ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x5757577757575777575757ff575757ff5757577757575777575757ff575757ff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x77707775777577707ff07ff57ff57ff077707775777577707ff07ff57ff57ff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x3377777777777777337777ff777777ff3377777777777777337777ff777777ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357077757575777035707ff575757ff0357077757575777035707ff575757ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(11, 3), (13, 5), (15, 7), (11, 9), (13, 9), (11, 10), (13, 12), (44, 12), (15, 14), (46, 14), (43, 35), (44, 36), (45, 37), (46, 38), (47, 39), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42)]
def r1sG : List Nat := [11, 13, 15, 11, 13, 11, 13, 44, 15, 46, 43, 44, 45, 46, 47, 44, 43, 45, 43, 46]
def r2sG : List Nat := [3, 5, 7, 9, 9, 10, 12, 12, 14, 14, 35, 36, 37, 38, 39, 40, 41, 41, 42, 42]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe80fffffafbd6d672d7557f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83f807bc6c67253541f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(11, 3), (19, 3), (11, 9), (11, 10), (19, 17), (19, 18), (27, 25), (27, 26), (58, 26), (43, 35), (51, 35), (43, 41), (43, 42), (58, 42), (51, 49), (51, 50), (58, 50), (58, 56), (59, 57)]
def r1sG : List Nat := [11, 19, 11, 11, 19, 19, 27, 27, 58, 43, 51, 43, 43, 58, 51, 51, 58, 58, 59]
def r2sG : List Nat := [3, 3, 9, 10, 17, 18, 25, 26, 26, 35, 35, 41, 42, 42, 49, 50, 50, 56, 57]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [65125579162371]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdba06a329f6dfa8a8835773e6af8ba2a5c3ca4e9
  | 5, 0 => 0xcf831c9dcf7e460ebc079af29545ce889113e5438c1e741e6ecbae435bafac8c0f0260ba0bb58c45
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000a000a00c0c0c0c0c0c0c0cc0c0c0c00000000808080808080808f0f00000f0f0000f000f000f000f00c0c0c0c08080808a0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f0f0f0a0a0a0af000f000000000000f000f000f000f00000000f0f0f0f303030303030303c000c000c000c00f0f0f0f00000000c0c00000c0c0000
  | 0, 2 => 0x505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4a140448904419cc04188a44188204
  | 5, 0, 0 => 0x1231188a9188d0578c46028c4e301523301aa3118a05188c062a46202d5231180a9199405
  | 6, 0, 0 => 0x9188c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe779bfffffff804defffcbe5cef37ffffcdeff
  | 0, 1 => 0xfffffcec006219000ff00001cef37ff807e5f2
  | 0, 2 => 0x32100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70886deacdb0000603f83e18e730db01c4e57
  | 0, 1 => 0xffcaf8e000e319801ffc90a80c623ff00181a0
  | 0, 2 => 0x3b1a8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_79 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_iso isoMv_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_87 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_87 : Lower dom_87 roots_87 goal_87 6 :=
  lower_iso isoMv_87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (19, 3), (13, 5), (21, 5), (15, 7), (23, 7), (11, 9), (13, 9), (11, 10), (13, 12), (44, 12), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (51, 35), (44, 36), (45, 37), (53, 37), (46, 38), (47, 39), (55, 39), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (58, 42), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [11, 19, 13, 21, 15, 23, 11, 13, 11, 13, 44, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 43, 51, 44, 45, 53, 46, 47, 55, 44, 43, 45, 43, 46, 58, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [3, 3, 5, 5, 7, 7, 9, 9, 10, 12, 12, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 42, 42, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 44
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaedea50f
  | 5, 0 => 0xdd1ba9c6d7f8cb99c01cb694acba7b0b8dc89921714e66e25fdba23b25b251da1ea3992f1b754835
  | 6, 0 => 0xfdf4a2a0fd76da79fd210eb2fac83e9af9a8b337f528b1c9ed92d7bbe6527f1cdcc2c8e0d7f8cb99d205b6aad1e2be24cc724561cbfdef38caf82cfdcad7f953c4ecdd46c2d474bfbebd2cbbbbfbc9c3b4ed1118b18aa1bda9167547a3f8013f933b2ec79298bfd38c0b847c84fccbd17a98c0656fb5b671694eed635883ea505391b86c492e513d43cfd0224303f2f43cc117773bcc4b8e34bd92e330bf5dbd2a82788c27ded5572373bfe10306fda9
  | 7, 0 => 0xf61649e1ee12c54deab44034dcc8f24bc708d5a6bc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346308302b3d66e4243825d017f514e31041e46d957713ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00aa00aa000000ffff0000ffffff00ff0000000000aaaaaaaaaaaaaaaaffffaa00ffffaa00ffaaffaaaaaaaaaaf0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 1 => 0xff00ff55ff55ffcccccccc888888885555555555555555ffff0000aaaa0000aaaaaa00aaaaaa00aa00aa00aa00aa00ffff0000ffff00003333333333333333
  | 0, 2 => 0xffccffcc00000000ffffffffaa00aa0000ff00ff00ff00ff00000000ffffffffffffffff00000000ffffffffaaaaaaaaffffff0000000000ff00ff00ff00ff00
  | 0, 3 => 0xffffff00ffffff00aaaaaaaa00000000555555550000000000ff00ffffffffffffaaffaaffaaffaa0000000055555555aaaaaaaaffffffffffffffff00ff00ff
  | 0, 4 => 0xffffffffffff0000eeeeeeeeeeeeeeeeffffffffccccccccffffccccffffccccffffaaaaffffaaaaffffffffff00ff00ffaaffaa0000000000000000ff00ff00
  | 0, 5 => 0xffccffccffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x2410043d491c1004524704e11491c100d5307040114914100b524204029491c110851c100419431410045
  | 6, 0, 0 => 0x2410045546250040644648904011566090401156257401004658940100464c9044215625014100d64c10045466250044214640100419464c91c1004648940110864c940100b649004010664494010046
  | 6, 0, 1 => 0x24504010a6609401004625004011c64c90403556489401384625004035464c96c100a62501411086405040106648940100d625004011a64891c100462501c1004648c40100464c940134864d00403466
  | 6, 0, 2 => 0x4d00442066889141004625004011d62450401156261401004625004012067c9141004648940101e624240100460091c100454c3401004625004035d6
  | 7, 0, 0 => 0x1325004421a24c940100474c940100455c04d004010664df25004011d325004010a700940504011a54c940100474c940100479d325004011474e425004011c04c940100d64c96d004011d24c940100474e325004011d325004010d7
  | 7, 0, 1 => 0x4c9040115600940100451932684010047012250040119325014100479d325004011d32500660047
  | 8, 0, 0 => 0x4c94010046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa8fdb7fc1fd50007db4001fd5fa8fdb6a01400c573b6d5febfffffbb6fffebfffffffffffffffaf257f3cb5ebc5cdeb8f36b973
  | 0, 1 => 0x57024803e02a5cdeb8f36b9733a8c492a01400fff824bffe02ac573b6d5febffc0039255c0bd5fff824bffe02aa321470c9468c
  | 0, 2 => 0xfedffbea01400ffffffffc1fd5057024803e02a00000015febffffffffea01400fffffffffffffffffffea01400fa8fdb7fc1fd5
  | 0, 3 => 0xfffffffffffffc573b6c0000003a8c492a0140005702495febfffffffffffffff0000000000000c573b6d5febffffffffea3f42a
  | 0, 4 => 0xffffffffff42addffbef7ffbfffffffffb6bd73fffebcffff97bfffbb6fffebffffffffffc1fd5ffffffea0140000000015c0bd5
  | 0, 5 => 0xfedffbffebff7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc000c00c0000fffc001ffff00fc00000000c031b6c0c60fffff1803ffe0c0f03ff6c0c60ff0f003f3c31e3c0cce38f329933
  | 0, 1 => 0xff03fff3ff3f0cce38c0000333fce493f39f00fff00000c6000c0318000c60c0c0018000c00c0fff0003ffe000f331c70cd66cc
  | 0, 2 => 0xfccff8c000000ffffffc0c00c00ff03fc03e03f0000003ffffffffffffc000000ffffffc0c60ffffffc00000000f00fc03fc1fc0
  | 0, 3 => 0xffffc03ffffc0c031b6c0000003fce4900000000ff03fffffffff03ff6ffc7fff0000003f39f00c031b6fffffffffffffc03e03f
  | 0, 4 => 0xfffffffffe000ccffbef3ef9fffffffff329933fffe38ffff933fff1b6fffe0ffffffffffc1fc0f03ff6c0000000000003fc1fc0
  | 0, 5 => 0xfccff8ffe9ff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
  | 5 => 5
  | 6 => 33
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbc37837cadb5c5f18cc0e9ea7b61a87e42a3036f
  | 6, 0 => 0xed36436aecdb2a90db2c04c2da5501c4d8ec7b58d2517d30d11892cec107aa2ebd15572dacd99b96a8fc3611992a25099479d4429191109c902d5b0c6e13b83669904ec960c081b75d3edab75cfc81f05ac80da458bcfd235280fb6551b439c447732a213d7b1e3a30b17a1b2290b61e21f40ce01f601c511e586d1a1ae554350eccb740
  | 7, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc68acfd0c43bc065c0a94172c02871dea0e187959437159c8ff96af68f8b65ae77cbd18269904ec962a89ff74dcf06ac44efaef6448b58423d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x52101200a220240148404802988090052101200
  | 6, 0 => 0x2000000040005080001081000002420000000008008088000000001000000040000840000030800000e10000202200000000040000000800000000001420000000008000000000000001000242000042040000000008010110000000004000000080001080000061000000000400000000000708000000001
  | 6, 1 => 0x0
  | 7, 0 => 0x8000000000000000000000000000000000000020000000200000000000000080000000000000000000000000000000000000000000002000000000000000000000010000000000000008000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 44 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00, 3, 11)] (by decide +kernel) (by decide +kernel) low_87

namespace S_111
def pairsG : List (Nat × Nat) := [(11, 3), (67, 3), (13, 5), (15, 7), (71, 7), (11, 9), (13, 9), (11, 10), (13, 12), (44, 12), (15, 14), (46, 14), (43, 35), (99, 35), (44, 36), (45, 37), (46, 38), (47, 39), (103, 39), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (108, 76), (79, 78), (110, 78), (99, 97), (99, 98), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106)]
def r1sG : List Nat := [11, 67, 13, 15, 71, 11, 13, 11, 13, 44, 15, 46, 43, 99, 44, 45, 46, 47, 103, 44, 43, 45, 43, 46, 67, 67, 71, 77, 71, 75, 77, 75, 77, 108, 79, 110, 99, 99, 108, 103, 109, 103, 110, 108, 107, 109, 107, 110]
def r2sG : List Nat := [3, 3, 5, 7, 7, 9, 9, 10, 12, 12, 14, 14, 35, 35, 36, 37, 38, 39, 39, 40, 41, 41, 42, 42, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 97, 98, 100, 101, 101, 102, 102, 104, 105, 105, 106, 106]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6da4176d3178c671
  | 5, 0 => 0x71320d2e5c584240291340c8
  | 6, 0 => 0x896378b82c92a7901e17f50e1a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000f0000000f0000000f0000000f000cccc0000cccc0000cc000000cc00aaaa0000aaaa0000aaaa0000aaaaff000000aa000000ff000000aa00f0f00000f0f00000f0f00000f0f08888000088880000888800008888ffff0000ffff0000000000000000
  | 0, 1 => 0xff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0fcccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aa000000aa00ffff0000aaaa0000ffff0000aaaaff000000ff000000ff000000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7654432104
  | 5, 0, 0 => 0x782545782ba5982105
  | 6, 0, 0 => 0x982b40672b4d06782410678b4c06
  | 7, 0, 0 => 0x782b406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa00fffa00ad4f48abcf4cd6bcb7d73cbb73b5ff76b5fffd4fe8fbdfedafcf5cafcf5c52b4b75634bbffffff042012
  | 0, 1 => 0x2b0170420125030a35030a3d6bcb7d73cbb73b5ff76b5fffffffffffffffd4fe8fbdfed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff000000f00000f00c62c92c00c8031906d36b07ff80060f8006007cf1c07cf1c00000006301bffffff000000
  | 0, 1 => 0x7f01f07f01ff830e3f830e3c62c92c73c9b31906d300060fff06dfff07ff80fe0f80fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8166842f6bd497413df0cace0e741013
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_79 roots_79 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0000000000000000, 3, 67)] (by decide +kernel) (by decide +kernel) low_59

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 3), (19, 3), (67, 3), (13, 5), (21, 5), (15, 7), (23, 7), (71, 7), (11, 9), (13, 9), (11, 10), (13, 12), (44, 12), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (51, 35), (99, 35), (44, 36), (45, 37), (53, 37), (46, 38), (47, 39), (55, 39), (103, 39), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (58, 42), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (71, 69), (77, 69), (85, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (108, 76), (79, 78), (110, 78), (83, 81), (85, 81), (83, 82), (85, 84), (87, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (124, 92), (95, 94), (126, 94), (99, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106), (122, 106), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [11, 19, 67, 13, 21, 15, 23, 71, 11, 13, 11, 13, 44, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 43, 51, 99, 44, 45, 53, 46, 47, 55, 103, 44, 43, 45, 43, 46, 58, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61, 67, 67, 71, 77, 85, 71, 75, 77, 75, 77, 108, 79, 110, 83, 85, 83, 85, 87, 91, 93, 91, 122, 93, 124, 95, 126, 99, 99, 108, 103, 109, 117, 103, 110, 108, 107, 109, 107, 110, 122, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 3, 3, 5, 5, 7, 7, 7, 9, 9, 10, 12, 12, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 35, 36, 37, 37, 38, 39, 39, 39, 40, 41, 41, 42, 42, 42, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57, 65, 66, 69, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 81, 81, 82, 84, 86, 89, 89, 90, 90, 92, 92, 94, 94, 97, 98, 100, 101, 101, 101, 102, 102, 104, 105, 105, 106, 106, 106, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 23
  | 6 => 211
  | 7 => 739
  | 8 => 416
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb2696caaafe5250f93f3500d40370714399c0a54
  | 5, 0 => 0xe6513146d8db3f02d521be81d5200ae6ca564ab4aad8d5e8a209d4ae8bd65edc8ad40a22891540497fbd9c1c7208a885719cef395c42579e424d4a6138e4a486381a15e335042ceb2f0787bc217a7a5d057706f603b1bd6a00619607
  | 6, 0 => 0x462cb07a45e8d50c436e2804433c5e8342b3806d4212a4e641f3db97403747533fab56563f7236763e72486e3dfda9943b32e98439b7182139683c563888a2f7381293d13527b7dd3148887c30d6b87e30c7b355300ed4a32fd9fc312ce73bba2c434fc32ae49b232631004d25f7e06d23c2c99d22f4fe8b21e5346e203cc2181ec185021eb8ee711d7a71711d39e0361bb95aeb1ad2bbac1a37ddea19b8218f17074a3c1658ae8915c51cb613a9fcd31370dcf3133aa949132162681266f52911fb3c870f1ebff20db5be9e0d4c194c0c5c2f980ba5c38f0b3e35f30ac8c5190a1f22a507d3368a05c13a8004c2637704a30f1a03eb20ac008d9da6001f1190
  | 6, 1 => 0x9b19dbc7992e161a957702a8937e7c509315913292c9bb5991e2103290de743f8ff6222c8f43fce28e1cf1fb86764e768535705884a57a1d846c1dee83bf20ca83a54c9982c4317e80f84f1880b29d6d80b0e9d27f2492e87eea5bc87eb13be87caf5e577b95ee817acdfe0c79fa4f3a77cbabd277641e3674d7d46374613c5471f6eb5570344a7c6f120a046cec78d4697ffe08694633d3688c0e9f668adf3365dbb6056545e1f56544a85864dd1abc6388f50262e74de85e0cd01e5cb52d155b5d7e5a5ac05c0f5a9fb95b5919b348585a9c78578dfcda576118f05705862755f377ee524b096551cb116451b9d5ce51a5fa9b4ac2de854945972548d67ae0
  | 6, 2 => 0xe7efbd4ce6d64d76e6659ba6e65d7e14e442e19ee2f8e439e2ee8586e1c20613ddfadac4dd2f865cdbc50130dac7a674d97d2328d96d561dd9407ed7d6861744d64025a2d611b7e6d5d89806d2b4de0ed219c9b0d0be4dd1d085074dce76b92ccc5070a9cb72171ccad9ad24ca5eab3bc86cc6f1c7f477d8c71088dac48084bbc405e489c369a79dc34b0143c285197dc2395983c2196031c001035dbe32303abd0bc13bba08df59b6856a12b4fc6323b416d9d5b3e81d97b3aefdb7b38a15f5b1f98141b00b247caf925cb7acd52d79abf274f3aa84bdc1a934e455a8cd56b9a820fa6ca7e792fea7974804a59b8b3ea4e099f9a49cbe29a0da6e479f9a6d17
  | 6, 3 => 0xfe129624fd8c7851fd5a15c5fccbce81fbb6de33fba1e4c6fa5e7d91f8ec9f20f7fbe80bf6fe7975f1343ba7f0a320a9eecc632eee74f9beede60980ed9bb16beca11f82ec916bcbe9149ba4
  | 7, 0 => 0x12d48eee12b5ca7b125300e01202f39811bea24011bd425811a581a2115a02a610c72d7c1092f7cb1060eb66102a1e840f9f0bbe0f843c970e8866b00e57e5130e4e2f900e150fb00df507b40da76be70d4098cc0d04dd9a0ccb7c350c7135af0c293a780bfe39940bfe21200ba5c38f0ba50d360b7620ce0aa9374f0a6f002f0a43a2c80a35e04f09ec8617097f3202097e4c1d09380fd408eb2c880800c97f0774de7f075c0165073a9fcc06309847060a6a3f05f63ef70582c91c051eb60d0484cc9b04615061040686ed0395af1e037872b2031edbc602f6ee5302b025d002a8b17401a196cd01a15a89019aa993018456da00eab6cf00b4c46c00b196ef
  | 7, 1 => 0x2a30658a2a26d4ee29b060f8297741182927c68d28e734462813f1072801a0ac27b73d8827ac636b2773033e276891f82763609f26bde4b62694b2782631db7925d2ce66258e4f99251f633f24ab03e12471e40123bc22c322f7fb8622ee679722b048502281c12e2277646120a9d5a3208263721fec59ca1fc12f9d1ef2b0f91e853d0e1d87ca411d59316e1d1005271cc6a2d91cbc460c1c9ff2c11c546f011c1b4f211bcbd4961b2390681aa5aeb51aa15aa41a4e79d319fbe1f919c8433d193dd47b18e33e6c1870e8d0185a2e4e1827dd8517105b501705552616e17237169401cb166030cc15ff762c15a9d4d5157f923a152fb4ee14094de513238380
  | 7, 2 => 0x3f7ea7063f561c583f399f763ef440913e6537303e5a9a453e1ddb083db2c7903d65af293d57ec1e3d0d03423cc098e13cb0218b3c67488a3c3764723c34fd663bfe44923ba96b083b36aaac3a22559e39ef9572398c096639529d453859d1e0380d6a0d38095fd83720881d371e4f5e36891a8e3643263d361734dc3541a3b034bf5296347c9b2f33a2557d3376380232a63d72328181fc31f8008331c6aa7e319230343187d18130bee6b13056d5993054d9c02f2ce4cc2edb727b2ed92bc52ea2529b2df7d7e62d72b0da2d725bdd2d6741732d3de5ef2d147ac22ccf18de2cc663a72c8429ba2c6d3d172c44e2fd2c0bc31d2becf9ce2a994cca2a69856a
  | 7, 3 => 0x564f60c2563dab78557fad3255526f05553ed46f5478ac935428944e542658d0535e8318533c5b155325633852cd7b6552856254525156fe521dd4b851c0a2f0519206525180ed0e51394da94fdeef984fd406c84fa7b8574f26e9a14ebdc10e4e93473a4e8f071c4e60f9c54e03728f4dec75664dd686bd4d6a44e34bc55e5d4ba1a81c4b0558164abd17144a9e4dc54a502a2e4a1cd11248e1b9814748fd8e474270e2471cba9c46af036e45fd60904597c5704537fad1449cab7f4490c7e9446036eb4402d755437aad9d434123f74163bf0d41597799413315254131d7c840383abf401cbffd401a2ca23ff9b4543fdd73f33fdd1e233fcd87a23f9b7e3c
  | 7, 4 => 0x6e61950a6e15f8696daa3f1d6d5406706d523a6c6d39e81a6cc268496c8a5b1b6c1b2c206b3af8f96a52a6e66a31dc94691db11f68e379ff68afb55268a81a0367e71fe96760805466b11b4b66448b1d660b6b3d6544a85864b2fce3645e68b16407f08863d279b563762092636292ca62d7f9ca624348ce620a28ee61d3f54461baae636171610a616ec2ae6094888260504ce85feac0205f9603775f9523c05edcdf055d3e28165cb35aa85c4f0a995c0a7f175bf685265bf3cfaa5bef39315b233ba35b08292759df87b459d781ee59b50b98593f69f958b86ea058929e00586e969a5819090b57fa3fbc57dd024e5786448757815c095717cb6356b5802d
  | 7, 5 => 0x8505c9388496e31e846045eb8329db73831cc39282f4d4ae82d82a3882831ddc8246929581f99a1681d7a2ad80980f6f8066030a805cd3f87f7740317f4c97f87f496bc37ee8dfb77ea8209e7e738c597dfc3e277d65569f7cf9b6de7c86d3a97c4f2cbd7b8e61bb7b783ff27b3f20127adc9bbe7a63a1577a4b421f79e783ce7959983a795538f878a97ba978705bc977d0a06477cbabd2773e988977262e5e76ad3d02758401bd754311e074ca4c4874c8c9f074b47f2074912c6873fda5dd73c0b5f773aa50e97381282472b53d747261a566725cb801725c1598721c273a71f0a6017163e27f709e4ee4705d7914705a60a26ffc1a626ed60e136e7d88a0
  | 7, 6 => 0x98b30fcf98640f42980f77d397d22b9797c577bd97b68f5e97ad9c0c97acbdb1976fc6db96ce4bb09602e4ce95a3c70c95746577953208b3952af70d94f0bfed94c5fc7594b7a00d94822107937441ff92fc5b0692a8f0ed92165aca91701d0491560a88914601db913b93af91132d5b90bcace790abf0e1908d27928ff5ba058ff1716e8fb619a58ed0934e8e44a2518e0b82718da15e9c8d52e4ff8d4fec4b8d0b94698cfe832b8c88c5718c384a368c1f03558ba7fbe18b85b24d8b1ab1fb8b018e928af8dd7489e4ad4e89a19c16888b01258850641c8839f47e87e6404787cf05168794cdf6875cc5a7875bae168721eef28717922586624d3d85cf6f28
  | 7, 7 => 0xaf5c0aa0af476e04ae1cc239add5f9b6ad89a750ad76bce0ad62c5d4acb8afd5aab5e9b8aa79fe6baa3fcdf7a9f6ca55a934e455a8b96270a8b25cb7a8984b13a89574a1a88c6d37a7fb68f1a7a7a77fa7756b86a74c6600a71b6004a61c4c80a619a3b1a54a6107a4f92e9da4e76e44a458f83ba30dd09ba2d4b0bba29e7d11a2853630a23d1d1fa2008de8a1e8076da17bd436a15f104fa0c6a2d0a0aa0458a038e79a9f2ea13a9f2cd8c89ef5815a9eed659b9ebf4db09eb422719e745e409e6e2e249dede79d9d7fe0ee9d68ba619d1992669cc06a8a9ba7816d9b71092a9b02a3d69aabde429a5a1d339a28023099f074099982f66d995bc4f1993a6305
  | 7, 8 => 0xc8939b35c861f688c7ec76bfc6a0f3bec69de180c6639a98c5fd6a31c469f242c40d475ec3bf7ce8c371205ec306fc89c2db919ec1e4bbe9c1d4f210c18604b2c0584cebc0342fc4bfc77b96bee675f9becd9677bda6d551bcc14c03bc76de93bc32a449bbf89eb5bbc58c82bbb77328bb85c4cfbb0f30c3b9fc6f00b934e840b8dcf838b8d4e1f6b8a0a72bb818271ab7df7fceb7ae08a2b76fe95bb7255a9ab7103733b5e6df93b594d415b57f9fa7b55bb435b5242b2eb3ddf453b37666b7b33107d2b3269d65b2de4f3db25f54cbb1e1068fb18643e4b17be717b11cd10cb0eb1d55b0d04163b0a4bdffb07dc9feb06e3ca0b0351cc0afd126deafa095e0
  | 7, 9 => 0xdb346d59db2d59dedafb4d79dae8fa02d9700bc2d83a4ea8d802c73ed7a19b35d6e6c563d69e9c4fd6794582d64025a2d6261308d60f97a1d5d0136cd5723b89d54ca8d4d5402f24d46da0e1d45b1f47d40d082cd40aa0ded33ec618d2ce584ed2a0df49d2586cc5d17678aed1705148d16d7973d157af5fd1272dc2d1238da6d090a10ad085074dd00cfc8bcfc7c5d1cf9b1b1bcf11bd3bcefde20dcee1f6a9cebc9fcbceb9a7c3ce9f1364ce0d0bd6cdd61c36cdbddee3cd97494dcd83a7c3cd787ffecd5319d4cd4a87e3ccfe52ceccf20270ccab5ddbcc1419cbcbe02928cb241b8dcb02c748cad582b5ca9be243ca1d3dfaca0bde64c9dc9992c92b83a1
  | 7, 10 => 0xf50fedf3f4cad83af4b0e968f477ebd1f45160bcf434d739f417d57ff35013a3f31e5fe5f2ec0243f25253aef241e0a7f2418c60f1fdc921f0efa983f0af8180eeeea0d1eed4f82aeec5e248ee33b912ed4b5bdbeba35667eb0f01cdeac15222eabfdbbdea86bbdde9b327c2e963fb27e8cfe071e7e61875e7c76215e651a75de6179b62e60c569fe6036a68e5f53b92e5f51f3ae5e0c669e5affc6ae59abaade514bc35e4cb9d88e3fe676ce243d4c0e229e5eee190cdb1e1843e2ce168fa23e16874dae0f6db5fe0a1a07ae0466f40e02ea024dff4de15df77c03ade672ca2dde10d77ddbde593dc3e8f5edbe4d9c2db6756b3db6679bedb3d6d18db3c7957
  | 7, 11 => 0xffa8eba3ff15231afddea10dfda31b0afd960547fd6ce760fd5bf050fd1a809ffd043d06fcb7da38fbea10dbfb763187fb6e7974faf6789afa6baccefa6b5027f9deadd5f96877c6f931ba3bf91e09bcf8ff485ef8d8aad7f8aa079bf89018c9f88a6de2f822d7f3f7e7fcb5f7aedcd5f778a92bf75f624af6d31acff6a4da74f6393c69f55d0af1f55cdaab
  | 8, 0 => 0x2512917d24ebbc0224d9719d24bf5f0324582c8424088cbf2406283b22a3ecd922646c6f21ac27b42167a44920d3f0cc209f67771f598dcd1f1e53481df284521d62658a1d29cf891c429a3b1b7a5e6c1afe2ed51a69146e1a53f0ab19adf713190b69dc19056fde18d249fc180f4c4a17cf33421526407d14e4c638145035bd137f559c1365c6e613172ba712034bf411aa665d100673930fd78a7a0e6cd5970dcb36fc0c5d09e50c54853d0ab4a1890ab35a530a7b81a90a39349c0a332f5108f35af2078c230207601098072f7f9a06d230d8069910f8068a022604cc466d04802b8e02c61e3b029f3d030208e82500e34df100ddf2a300cfb35b002734cd
  | 8, 1 => 0x4eee4c044ea4dd984e37e7e94dc826234c197ce34bc1e32f4999d4f8498e80824982a83a4858a7fc479eb2bf4709c319465b3de5454ab35b44df8fea4273a13c4210a9cf416b83fa41063c8740bb73743fe11f963d6e44253d5f2e433c5a87423bfeaee53ac24054392c4c5d379bce513783c7cf37839df336b8da2f3688c79735758c3a353ad8eb3517af45344f0f293415ef4933c6600132cb631132a656e6316461b031604e1430f503c12f91b0f82ee480802e4d59812dbc729b2d85324f2d0125432ccf18de2c7a59722b7606152b1fd4852a709c152a4c6ab92a2fc903298a64c9292cd5a028a1f5802813f10727c5066526babd89258b0893254a64ef
  | 8, 2 => 0x7433b9e773f2d57473d3da2d739aba4d724cc6ed71914781716e180b709f29e06ffad12e6f1baf6d6def1a866ddf9bf86ccba2d86c78d0ac6c3fb0cc6c21c35c6bc50eb06b393ebc6aad1ab56a44b4356a2af34b697b8d3668e8ec6067f4ec4c67c3833566a00faf668492776673a3f365dd194a65a3f96a658d4dec6589e6d063edca6b61fde9e961c4ca0961aab76f61586c75611f4c9560de9ed76057ee3b602335375fe8db155ec4e5225df314645dd1ec855d9313835c09abb45b642e405a85d80d5a3f0f8a5a0e8d645843ae2656e4d51855f54d6055cccda354faa4b6547a381d53064a7252c7434052856254500e80a34f76e66f4f3dc68f4f23b3f5
  | 8, 3 => 0x9415222e92e0a5cc924c0e4491b13f58916cbbed90bdf7528f7e85b78eb3789d8eaf71d78e6174548dd20ff78d8d8c8c8d2c92838cf9d90f8cb727038c564a1f8c32cbff8b44b64e8b313f378af104c38abc432d89cff6a7891d8b7387d3419a86ca8c498679d8ee863e8dca8552cf1784a3647c847d64f584554d618315e72a81b5bea880761e008059a2527fdacc907fd0a08c7f4627427f07cb617f01ecf87e29b6107ddf8e827dc0c5337d7277c07c0430ef7be06ce07b6dd1c67b560a617b4b0c7d7b34b1e67b0689127a7d51517a72d5957a4a86af7a3f320a7a27f81c79eac4a4790dfdbf770394487645af6675799391748f851c74558c93744b2fc6
  | 8, 4 => 0xbe3cff8dbdadf2e6bbed526bbb8c1028baf17c84bab74564ba7e2584ba5dd02cb9c254c7b969bc70b917cd8fb8c5c946b806f20db7df36a2b4cd11d0b3ddf453b1c03c6db09a4fd3afe6373aafb0ccd5af9765d9af22ab5caedf1bd4adde4a7cadb40031ad2b887fac0707d9ac040c56ac03c689ab8dad2daaab0016a900583aa8f03e1ea8d2b317a8557bcba8249728a7d6ccb2a741f7d4a707e295a5fc1e2aa4f92e9da437d960a2dc573ea1f93924a1a54eb9a1227608a0580e3aa0191daa9fe86e8d9fdffdca9fa8003b9d4346a79b8539029b09975799e605dd9980045f98b61d0d98a02c33984cf6ba972a67f6971b78fa96d0746a96bfd52d9684ea82
  | 8, 5 => 0xe955a311e8a21715e8509b6ce68b6b72e6666fb2e646e807e5c202e2e5b3348ae4ee52bee42a6347e290784ce2699555dfdf4dd6dfd4dfaadf752a01df333469df3041e7df23b7b0deea97d0ded08536de8f0600de19c3cddcae7700db22e5a3d980a4dad964576dd92f797bd8f8205fd83ae811d744e4e4d70629ebd5a17579d56e1b5dd5459bb7d46d5c29d303e22ad2ef6187d0dfde90d0cad57ccf7e006acf56029bcecd8243cd12eb77cbed43b8cb9ed109cb4cccc0ca44272ec9317ce4c6d9260ec664f7cdc647bb61c5bf7a59c577fa23c401c7bcc35c2706c31a71ffc2838668c267a10bc07263b9c058511fc01f313fbeaa9bedbe9151c1be46a967
  | 8, 6 => 0xff369139fd5e2e2ffbf0e057fb443382f97d5452f96765a9f94f35b3f7705476f584cf2cf50052a3f4a87c20f3f7ad9df3b5d1abf2d80fa1f18e3f7cf1551f9cf0c94cbff099d9e3f08bbb4af041f989f023cf4befe3c371ef9e618def3c85c6ec7fa9a7ec4689c7ec3b263cec2c772dec02065ceb9a0147eb6e52dfea37daa7
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fddcd7784cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faa11191f485e9baae7be7163e7b9511f576ad3d026aa615615c4f4d0e586cdc5d4d8b8bdc4772ad2b4328eb013e1a552c3dd5d1c13d421e4436c21e23343d60ba30be63352a92cbe415d5932112462f1e120d0f3e11f2fca40c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc88cc8888888888cc88cc8888888888ffffaa00ffffaa00ffffaa00ffffaa00ffaaffaaaaaaaaaaffaaff00aaaa0000ccccccccccccccccccccccccccccccccffaaff00aaaaaa00ffaaff00aaaaaa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc8888cccc8888cccc8888cccc8888ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00aa00aa00ff00ff00aa00aa00cccccccccccccccccccccc00cccccc00ff00ff0000000000ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaff00aaaaaa00ffaaffaaaaaaaaaaffaaffaaaaaaaaaacccccccccccccccccccc8800cccc8800f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffffff00ffffff00ffffff00ffffff0000550055555555550055005555555555aa00aa00aa00aa00aa00aa00aa00aa00ffaaaa00aaaaaa00ffaaaa00aaaaaa00ffffffffffffffffffffaa00ffffaa00ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffaaaaffffaaaaeeee0000eeee0000eeee0000eeee000088888888888888888888888888888888cccccccccccccccccccccc00cccc8800000055ff000055ff000055ff000055ff33333333333333333333333333333333f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 4 => 0xcc33cc33cc33cc33cc33cc33cc33cc33eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fcfc0000fcfc0000fcfc0000fcfc0000cccccccccccccccccc00cc00cc00cc00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 5 => 0xcccccccccccccccccc00cc008800880055555555555555555555555555555555ffccffccffccffccffccff00ffccff0000000000ffffffff00000000fffffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaaffffff00aaaaaa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffff0000ffaa0000ffff0000ffaa0000
  | 0, 6 => 0xffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffffffaa0000ffaa0000ffaa0000ffaa0000ffffffffffffffff3333333333333333ffffffffaaaaaaaaff00ff00aa00aa00cccccccc88888888cccccccc8888888800000000000000000000ffff0000ffff
  | 0, 7 => 0xaa55aa55aa55aa55aa55aa55aa55aa55f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff0000000000ffffffff00ff00ffffff0000eeee0000ffff0000eeee0000ff00ff00ee00ee00ff00ff00ee00ee00ffffffff00000000ff00ff000000000000ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 8 => 0xffff0000aaaa0000ffff0000aaaaffaa0000aaaa0000ffaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffffffff5555555555555555cccccccccccccccccccc0000cccc0000ffffffffffffffffff00ff00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 0, 9 => 0xaaaaaaaa55555555aaaaaaaa55555555f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00a800a800ff00ff00a800a800ffffffffaaaaaaaaffffffffaaaaaaaaffccffccffccffccffccffccffccffccffffffffaaaaaaaa5555555500000000
  | 0, 10 => 0xffffffff00000000ffffff0000000000cccccccccc88cc88cccccccccc88cc88ccccccccc8c8c8c8ccccccccc8c8c8c80f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a33333333777777773333333377777777aaaaaaaa00000000aaaaaaaa00000000ffffffffaaaaaaaaffaaffaaaaaaaaaaffffff0000000000ffffff0000000000
  | 0, 11 => 0xffff0000ffff5555ffff0000ffff5555aaaaaaaaaaaaaaaaaa00aa0000000000ffffffffffffffff000000005555555533333333222222223333333322222222aaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffffffffff00ffffaa00ffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaaaaaffff0000aaaa0000
  | 0, 12 => 0xcccccccccccc8888cccccccccccc8888cccccccc33333333cccccccc3333333399999999999999999999999999999999f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffccffccaa88aa88ffccffccaa88aa88cc00cc00cc00cc00cc00cc00cc00cc00000000000000000000ff00ff00ff00ff
  | 0, 13 => 0xffff0000ffff0000ffaa0000ffaa0000ffff0000fafa0000ffff0000fafa0000f0f0f000f0f0a000f0f0f000f0f0a0005555555555555555555555ff555555ffffaaffaaffaaffaaffaaff00ffaaff00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0000000005555555500ff00ff55ff55ffffffffffffffffffffffff00ffffff00
  | 0, 14 => 0xff55ff55ff55ff55ff55ff55ff55ff55aaaaaaaaffffffffaaaaaaaaffffffff00000000555555550000000055555555ffffffff88888888ff00ff0088008800ffaaffaaffaaffaaffaaffaaffaaffaaccccccccddddddddccccccccddddddddffaaffaaaaaaaaaaff00ff00aa00aa00000000000000000000ff00ff55ff55ff
  | 0, 15 => 0x55555555000000005555555500000000dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffffffff00ff00ffffffffff00ff00ffffccffcc00000000ffccffcc00000000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffffffffffffffff5500550055005500
  | 1, 0 => 0xffffffffffffffffff00ff0000000000eeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffff000000005555555500000000fcfcfcfca8a8a8a8fcfcfcfca8a8a8a80000000000000000000000ff000000ff00000000ffccffcc00000000ffccffccffffffff88888888ffffffff88888888ffffffff00330033ffffffff00330033
  | 1, 1 => 0xffff555500000000ffff555500000000ff88ff8888888888ff88ff8888888888aaaaaaaaaaaaaaaa2222222222222222ffffffffffffffff3300330033003300555555555555555555ff55ff55ff55ff00000000ff00ff0000000000ff00ff00ffccffcceecceeccffccffcceecceeccfffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 2 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffffffff5555ffff555500000000fcfcfcfc00000000fcfcfcfcffffffffffffaaaaffffffffffffaaaaffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000fafafafafafafafafafafafafafafafaffffffffffffffffcc00cc00cc00cc00
  | 1, 3 => 0xff00ffffffffffffffffffff00ff00ffffffffff00ff00ffffffffffffffff1111111111111111ffffffffa8a8a8a8ffffffffa8a8a8a811111111111111111111111111111111aaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffffffff5555555500000000ffffffffaa00aa00ffffffffaa00aa00
  | 1, 4 => 0xffffffffffff0000ffffffffffff0000ffffffffffaaffaaffffffffffaaffaaffffffff00000000ffffffff00ff00ffff55ff5500000000ff55ff5500000000fffffffffafafafafffffffffafafafaffffffff00aa00aaffffffff00aa00aa0000ffaa0000ffaa0000ffaa0000ffaaffffffaaaaaaaaaaffffffaaaaaaaaaa
  | 1, 5 => 0xffffffff00000000ff00ff000000fcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa8800ff00ffffffffff00ff00ffffffffffffffff00aaaaaa00ffffff00aaaaaa0007070707070707070707070707070707ffffffffffffffff0033003300330033fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 6 => 0xaa00aa00aa00aa00aa00aa00aa00aa00fc00fc00fc00fc00fc00fc00fc00fcffffffffffffffffffccffccffccffccffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffffccccccccff00ff00cc00cc00fafafafafafafafafa00fa00fa00fa00ffffffffffffffffaaaaaa00aaaaaa00ffff1111ffff1111ffff1111ffff1111
  | 1, 7 => 0x55005500550055005500550055005500ffffffff03030303ffffffff03030303cccccccccccccccccc00cc0000000000ffffffffaaaaaa00ffffffffaaaaaa00ffff0055ffff0055ffff0055ffff0055f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcffffffff55555555ffffffff55555555ffffffff000f000fffffffff000f000f
  | 1, 8 => 0xffffffffaaaa8888ffffffffaaaa88880f0f0f000f0f0f000f0f0f000f0f0f005500550000000000550055000000000000000000fff0fff000000000fff0fff000000000000000000000aaaa0000aaaa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0afffafffaaaaaaaaafffafffaaaaaaaaaffaaffaa00000000ffaaffaa00000000
  | 1, 9 => 0xffffffff000000ffffffffff000000ffffff0303ffff0303ffff0303ffff0303ffffffffaa88aa88ffffffffaa88aa88ffffffffffffffffffffcc00ffffcc00ffffffffffffffff050505050505050533332222333322223333222233332222ffffffffaaaaaaaaffffffffaa00aa00ff00ff00ff55ff55ff00ff00ff55ff55
  | 1, 10 => 0xffffffffffffffff2222222222222222ffffaaaaffffaaaaff00aa00ff00aa00f0f0f0fff0f0f0fff0f0f0fff0f0f0ff33223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8cccccccccccccccc4444444444444444ffffffffffffffff3333333300000000aaaaaaaa88888888aaaaaaaa88888888
  | 1, 11 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0000000000000000055ff55ff55ff55ffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fefefefeaaaaaaaafefefefeaaaaaaaaffffffffffffffff0000000033333333ffffffffffffffff4444444444444444ff88ff88ff88ff88ff88ff88ff88ff8800ff00ff00aa00aa00ff00ff00aa00aa
  | 1, 12 => 0xffffffff22222222ffffffff222222220000eeee0000eeee0000eeee0000eeeeffffccccffffccccffffccccffffccccf5f5f5f500000000f5f5f5f500000000ffffffffaaaaa0a0ffffffffaaaaa0a0000000000000000000aa00aa00aa00aaffffffffffffffffff55ff55ff55ff5500330033003300330033003300330033
  | 1, 13 => 0xffffff0000000000ffffff00ffffaaaaffffaaaaffffaa00ffffaa0000000000ffaaffaa00000000ffaaffaaccccddddccccddddccccddddccccddddffff8888ffff8888ffff8888ffff8888fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffff0000ffff0000ffff00ffffff00fffff0fff0faf0faf0fff0fff0faf0faf0
  | 1, 14 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000000000777777770000000077777777ffffffff00cc00ccffffffff00cc00ccffffffffffffffff0055005500550055fcfcfcfcfcfcfcfcfc00fc00fc00fc00000000ff000000ff000000ff000000fffffffffff0f0f0f0fffffffff0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeee
  | 1, 15 => 0xdddddddd00000000dddddddd00000000fff0fff0fff0fff0fff0fff0fff0fff0ccddccddccddccddccddccddccddccddffffffffffffffffffaaffaaffaaffaaffffffffffffffff0000555500005555ffffccccffffccccffffcc00ffffcc00ffffffff00000f0fffffffff00000f0fffff3300ffff3300ffff3300ffff3300
  | 2, 0 => 0xff00ff00ff00ff00ff000000ff0000fff0fff000000000fff0fff000000000ffffffff00550055ffffffff00550055ababababababababababababababababf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcff00ff00ff00aa00ff00ff00ff00aa000000000033333333000000003333333354545454545454545454545454545454
  | 2, 1 => 0xffffccccffffccccff00cc00ff00cc0057575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff03ffffffffffffffff0000333300003333ffffff00ffffaa00ffffff00ffffaa00aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a800550055005500550055005500550055ffffffffffffffff0303030303030303
  | 2, 2 => 0x3333000033330000333300003333cccccccccccccccccc88cc88cc88cc88f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5cccccccccccccccccccc8888cccc888800000000fffff0f000000000fffff0f0ff00ff00fa00fa00ff00ff00fa00fa00ffffffffaaa0aaa0ffffffffaaa0aaa0fffffafaaaaaaaaafffffafaaaaaaaaa
  | 2, 3 => 0xf0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffccffffffccffffffccffffffccffffffffffffffffffffaaaaffffaaaafffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeecceecceecceecceecceecceecceecc
  | 2, 4 => 0xfffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0ff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0000f000f000f000f000f000f000f000f
  | 2, 5 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffffffffffffffffffccccffffccccffffffffffffccccffffffffffffcccc0303030303030303030303030303030305050505050505050505050505050505fefefefefefefefefefefefefefefefeffffffffffccffccffffffffffccffcc22222222222222222222222222222222
  | 2, 6 => 0x5555000055550000555500005555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaaa88aa88aa88aa88aa88aa88aa88aa88fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fffffffffffffffffff0fff0fff0fff0ffff5555ffff5555ffff5555ffff555533333333000000003333333300000000
  | 2, 7 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffcc00ffffcc00ffffcc00ffffcc00ffccffccccccccccffccffcccccccccceeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffffffffffffff0000fffffff0fffffff0fffffff0fffffff0fffffffffffffffffffff0f0fffff0f0ffffffffffffff00ffffffffffffff00
  | 2, 8 => 0xfffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffa00cc00cc00cc00cc00cc00cc00cc00ccfffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0faf0faf0faf0faf0faf0faf0faf0faf0ffffeeeeffffeeeeffffeeeeffffeeee
  | 2, 9 => 0xffffffffffffffffffffffffff00ff0033003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302c040440302804094030200e00403014040440180802004
  | 5, 0, 0 => 0x80200e140028401e020205d40c0a0101c00a1007808360c505008081a00281814020c8014200d0c0102ea1605008020050300808150028400a020205140c0a0401000a0a0980808005090181402022818220a010114200f0103818a0606808120c5
  | 5, 0, 1 => 0x3404011080140c0d0101040a06068080817508034300e06281814040f80143c030101000a0f0107438005
  | 6, 0, 0 => 0x803c0404060c18200f010105e0c60803c082e0f8018202d06808080c608090040e060b18221007808080c6088401e2b020318541012008080c60788c04040600184a1012060081760802848290200180c1005008080061403c04040600184a100109c180060803c04260e00184a2411808440c6
  | 6, 0, 1 => 0x1b8905604170018200f010041800608090740207031820040607c720061b8d81e020203180c0d020303e0061284004040b8e182024068081c0c60809010070600184a10120082e1961b83c080c0f8018203607808082e607808082e1a8018680f01010180060803c040c198658202419008620c6
  | 6, 0, 2 => 0x1284048021110186e2b02030700061b890560c0c80184a10010107e0060800808140a8018200f1f010180061e8404802020318200a04010280061e03c0404060018203b010c418006080d81e020606581e02060646a006078083a040600180404060e46a006000181402020014200f060643e006
  | 6, 0, 3 => 0x7808080c238018200f01010182060511804040a00184a10121141c0c6080905631170018200f01010800060803c0404061118200f1481018006080d81e021883181e02188306a0060803c04042183182042078ac080c60803c1004060018200f188303e006080280404108018200f0101018416
  | 6, 0, 4 => 0x88401e020606584a1026008860c60b0401a02070318202b1883070006088400404060e583c0d0101042006120c80404060d58204b0101080006030441a020203189410120081c0c6081241a021103188c0f01010180060809064040607d86e24158c418006080900404061218221007808082e6
  | 6, 0, 5 => 0x90181a02020318200f01154180061284048040b87d86e0f15810180060802804140c8018200f0c010180060803c080c2a0018200f01030a60060809056312900184a10120081c1760803c0404170018200f158105c006081444802021058a01012008081760809004042780184a102713428006
  | 6, 0, 6 => 0x1b9081e02020318ae1012008081760802804070a00184a061200808176128404818070318200f01010882e6080d81e040607d81e040607c6a006128404802070b98204207808082e6128404802219018200f01158180060803c040c0c8018200f1583032006088401e02188318202b0203072006
  | 6, 0, 7 => 0x803c040c2e0018200f01010b60062d0401e020203182024010102e2c612840040e060e182c0d0100418006128900401108018200f158c4180061b8d8482b020318200f0101c18006081081e020606582024010105c4862c84048020205d86c0f0101018356128184802020818205807808080c6
  | 6, 0, 8 => 0x8008082e1c801820620118418006030340404170018200f01010186061281848020483186e0f010105c0060809064020203182024190ac080c6128d04802021058203606860080c6081081e02188318be0f010101800608028480202179820241d00808176080901a020205d8200f01010185d6
  | 6, 0, 9 => 0x80900466060018200f01010183360801448020203181a0202030340060802808140f80180c0d0103032006128404802328018200f32010180061b83c040c0c80186e0202030720060803cc604060018200f010b832006088401e040607d82036120ac620c6120ac620c1a80182c1e0500808006
  | 6, 0, 10 => 0x7808080c1a80182036078ac080c6078ac080c1a8018200f3681018006128404802021b18200d01010401460803c080c0f8018200f010c45c00612840d6020205182024350c418006080900404061a584a101211408176340401a180203181402020506a0060803c046706001820020606472006
  | 6, 0, 11 => 0x12840480e0607d8204207810181f6080906402020b984a6f1200808416080284802008018200f27010180063703c04040600182c10068080817608008620c1c801820030101018006280404802070318202415830a6006230901004060018941012008081760302804040600186e0f010c418006
  | 6, 0, 12 => 0x80c80404060e18200f01010440c62b8404802070318940639808080060809064020606582058120ac080c6340401e02020318200f011341800625090041d0e0018200f011c8180061b8906402020318202438808080c60803cd404060018200f01010187062103c0404060d582210120ac620c6
  | 6, 0, 13 => 0x200a120080841608090e80202031822100500808146
  | 7, 0, 0 => 0x81ec48020606400e10120080822060b1c2c1e06808080c0039282024010b83200708090f402020b800e250f090040410801c4a1012004181f003928221012010181f73c8404802020b800e25080900404171e1c9410078ac080c003840ee0d010105c0071281822240101018e101b0900404061d5c2024021d8181f0038900404060d4ea007
  | 7, 0, 1 => 0x128404802188b800e2512030321f1a801c4a3412138080c003a002024010101800708090040406110fee10120084c1c16001c4a101b0900401063894481d020303e007250400404170e000e102483c040406001c2024068089a0c0038942c10120081c0c71284048023f1f400e7c088400404060e1c0010120ac620c00312820243181018007
  | 7, 0, 2 => 0x128406c040607c70e25020303e381a801c4a36120083a04063840488401010180071284048020203106e68080901a0202031c941012190080c003840480202031040070802848020383000e7c08090040417001c4a4c010101835003800221007808080c6250dc48020606400e8108008080c1c001c4a1012008882e0cb894203612030321f7
  | 7, 0, 3 => 0x82241e020203000e100681018140f801c4a3712008620c00392820240101018337440401e020203000e1012034040411031c4a24158101835003840488706810181f734040483a0101018e2508840480226831c221012008082e3fb8946c2401030323571284048024301018e4a1b808080c1c001c4a1001010882e1c38404802021105c857
  | 7, 0, 4 => 0x80900472061d400e2508090040c0ca35c1a02020302835003928204207808080c7128d048022683000e101203c043106001c4a10120081819463894202401010188b7080901a021307000e10120105c1f16001c20243d008181900392820240119c180070809074020208818e7908090040c0c801c4a360101018381ab844202401010188a7
  | 7, 0, 5 => 0x3e04048020606400e2509018480202031d1e1012008082e0039282024010c45c007128404804061043ee2508124c20c0f801c200f01010182e0038406c24010105c2c712008082e1a8b000e101200818330c8b1c4a1012008080c2f3840480202030602c7080d848320101018e1047090040406001c9410010303238003800200a0101028006
  | 7, 0, 6 => 0x128404802020b8c0e1012008080c4a801c943712008620c0039282036120ac080c7250905604060d400e1012034082e0f801d281007808080c003a4c2024490303e007128404804218303ee2512008080c208d5c4a49011841835003894200218830700070803d22020203000e2508840480213071c4a10120080890173840482b020c418007
  | 7, 0, 7 => 0x128905204060d400e2508090080c1007dc20361203404041738901a02020b86a007080901a02060cc32e1012030321f16001c001007808080c003040480d01010183074c04048040607c00e000803c56040600182c1006810181f0038942024010112e2e7080900401060b000e4a0809004520c801c4a96080900404173894202402030881f7
  | 7, 0, 8 => 0x1200818191a8b000e2508090041c4d801c2036120e80404173a604802020306a0070b0406c0d0101018e1012008089a06001c4a1108090082e0fb8404802020b8fe00708010181f1c0b000e1012008082e4c9fdc4a1007808082e00389420361200808407128900404200d400e2512008080c220d5c4a1012008e40c0038942036120a4080c7
  | 7, 0, 9 => 0x80901a020083000e251b83c040406001d3c1006810181f00392820021883070007128404802020313ae0202030703516001c202415811240c003a702024010101800725040484e0203000e4a37090040406001c940612008080c003840482b0203058007080281e020203000e25081cc04140c801c2036120081819163840e60f0101018007
  | 7, 0, 10 => 0x12034040c0c8d400e25378d8480202031d461007808080c0038401a040607c700071284048020625c32ea208008080c1c001c4a240101018a100389420240103032607128406c24010102ee25120084c1d0e001c4a101221c080c0fba8020240101018007129a020242281018e101203418190f801c221012008080c3ab840480d01010189f7
  | 7, 0, 11 => 0x9420240103818c1012008187f0c801c941007808082e003894200f010303200700040840f0101018c250b090040106001d4c1007808080c003840480d15810180072504048023903000e5008090040417001d4a1012008080c3038414824010105c0070802848020207000e25080900404170cdc203612034040c0cb92820243501018007
  | 7, 0, 12 => 0x12840042e0c8e000eab08090040406001c4a1108010181f1c38942024020315400712844204c0101018e5008090300406001c202401010184116389420240101018a972504048021894800e2508091500211031d4e1007808080c0038406c241d0081819706808080c1c0d400e2511930040406001c9410120089a0c003894221012030321f7
  | 7, 0, 13 => 0x12ac048020203000e101b0900404062bdc202401010802c003840480202030882c72504048020208818e1007aa0040406001c202414810182c0039286e0f01010180073c84048a80203000e10120080843060b1c202401010882e3fb840923606808080c7251a020240101018e2512008080c57001c4a101200808ad0038404802020b958007
  | 7, 0, 14 => 0x128dc48040607c00e11080900404170b1c202406820080c00394020240103032007082d048020203000e2508091660202031c9410120084c1c003928200202030720070809004040608058e1012034040406105c4a10122c8040406389420240101018b1734058200d0101018e1108034040406051c200a12010181f003a7020240101080007
  | 7, 0, 15 => 0x80901e040607c00e1012034520406001c3c100509004040038401a02020316e007030401a020203000e1012034040421831c4a100101018b600389420b512008440c7080286c240101018e4a14090040406001c142401010183500389420020203066387080900404061d400e10120e8040406105c2024158101875003928200f0103032007
  | 7, 1, 0 => 0x128184802020b800e250809004040627dc20245d010182c0039282210120ac080c75c8404802021fc00eb808090040406001c942411808080c003894d0101200808177128401e021883000e1012034040420001c202406808080c223894221024808c20c7128dc6c240101018e25081ac480202031c20240103032ac0038404802021d8ea007
  | 7, 1, 1 => 0x250404802060cc32e2508840480202101c20240680808bd063928202401010183074084048040607c00e251208c040420001c4a110809052040639f02002020b87000708840480d010105ce103d890080c0f801d781012008080c0039282024020b83e0071203c0404060d400e25080909c0417001c4abb12008080c003840480d0101018207
  | 7, 1, 2 => 0x88400404060e058e1060090040417001d4a101b0900404063a04203612008080c7408900404060d400e000803c04041700184a103b80808bf0039286e24020303e0070884048020606458ebe08090040406001c4a120809004040638942024021105c1f74c04420240101018e4a080d84802020b9c9424010105c3500392868240101018007
  | 7, 1, 3 => 0x809004041731400e2512008080c0d001c4a061200818190038006e0f01010180062504048020083000e250884048020205dc2024010105c8a003840480202031880071284048020203186e4a0803c043106001c94371b09004040638942024011345c007128900404220b86ae251b090080c0f8d5c4a101201018c200384182240101018007
  | 7, 1, 4 => 0x648406c240101018e1064008080c3a801d8e1012008080c00392820040607c70007000181a020203000c2508138080c1c001c942401074080c0039f020020606470007080903004060b000e11080901a0206065c941026008080c003894202419008080c71284048040631800e25340404802020b9c941012030321f00389420242703032007
  | 7, 1, 5 => 0x1284048020203196e2508090040c65001c94101b008080c1c39280404060e06a0071284098020210000e000803c040c0c8018f81012010181f0038401e0202030380072504048020203000e2508090620c0f801c221006808080c1c392820361200818197000400404060e400c25080900404110b9c9424010303235003894d01012060080c7
  | 7, 1, 6 => 0x8090040c0ca2800e1031090040406001c9410120f8080c003b3c20240101018007128404802020302ee2567090040406001cf8240101018350038404802171fc320071284048020208028e251208c040c0e001c4a101b09004310638944802188306a007250f048020203000ecd08090040406001c4acc08090040406384180240103032007
  | 7, 1, 7 => 0x1284190020203000e2508090040c6a001c4a101200808d3003928202419008080c7128904602020b800e2508090040417349c4a10122a00443063894d01012008181970803c04260203000e2512008080c23801c4a1012008181968b8942002268307000708008082e3f8e000e4a08090040468001c941012010a41f003840480d0c01018007
  | 7, 1, 8 => 0x128404804480303ee25080900404170c1c200d010101821003a4c200f01010180070884014240101018e4a08090620c0f801c4a101235804040638942073020503e007080900404220b858e101b090080c0f8b1c4a1012354080c003890080c0f8d4580072504048020203082e4a08124046106001c4a6808008080c1c3859100d0101018007
  | 7, 1, 9 => 0x1284004260e0e000e1012008082e3a801c9410120a4080c003928203612008620c7250900431060d400e253980808141a801c4a160809004040bb8d84802020306a2c72504048020210c18e4a08090840202031c4a106c8d804040638946824010105c007128404802170cc32e2508008080c6c001c4a1012008080c6bb89420020208818387
  | 7, 1, 10 => 0x2509004040611c00e2406810181f1a801c941012008080c103894204c010303800708091b8020203000e2508090080c4b87dc4a1012008080c6db844202407808080c7128404802020b9b4e000803c0431060018200f0101018190038942024020303e607128900404480306ae4a08090040420001c941012008080c223878200f0101018007
  | 7, 1, 11 => 0x80d8483a020303ee2512008080c4b8d5c202402030fe1f00392820c801010180071b8900404061d400e2508090040117001c4a1007810181f003894202401011ba007250442024010105ce2512008080c300d5c4a10120a40840003894482301030320070809004043b0b800e25120083a0c0e001c20240680808441738406c2406810181f7
  | 7, 1, 12 => 0x1b0907402020306ae2508008c20c70001c4a101200818191838941e02020306a00712840082e0f8e000e25120083a0417001c94101d808080c003a04221012008080c7128409802020b800e36120340404060d5c4a10399380814003b7c20240101018007080900431060b000e2511808080c1c001c4a1012008080c6f38942024170643e007
  | 7, 1, 13 => 0x12840040c1986470e101200818193a801dca1007808080c00384048e4010105c0072504048870101018e2508008080c1c0c1c4a1012008082e4cb8942024158105c0077184048020203000e25080d8480217065c4a1012008080c7138944802170646a00712818e6020203000e251a090040c0c801c4a10708900404063928200202031b0007
  | 7, 1, 14 => 0x12840e6022685000e107403c040406001c2024011d81819003894202402030661f70803404040a0b800e1012034043106001dce1012008080c0038400404060e0ea007080910e0d010105ce1012034040706001c200a12008080c003894480202031cc0071284048040615000e25080d80404170e1c4a02020b8703500389468020203070007
  | 7, 1, 15 => 0x1284048027603000e25120083a0c0c801c4a10010041838003928221001010183871284098020606400e101203c560406001c4a240101018331ab895d61112008080c70803c04041883000e4a0803c080c0f801c20ea12008080c003928221012008181970004048320101018c251b890560406001c4ae90809004040639402024020303e007
  | 7, 2, 0 => 0x12840482b0606400e2501074080c1c001c202401010a4750039f0221012008080c77804048021883000e25080900404208b9c4a1024808c22e003840480202031de007128406c240103818e2577040480202031c4a11080900431063840480202031da007250406c0f0101018e4a07808080c1a801c2024020303eac003894200c0c87c70007
  | 7, 2, 1 => 0x128405a240101018e10288d8480202031c202443834040c0cb840142404010180072504048180203000e9308090049217001c4a10120080843173928202402030a8007128405604060e000ef10803c040406001c4a101b00818191c3840480202030c02c71280818191c0d400e4a08090040c29801c941012008082e0039282024158105c007
  | 7, 2, 2 => 0x7a8400404060e000e1608034300406001c4a1012008080c7a3894202401010402e72504048022a83000e10120085c1916001c221012010181f163a602024010105c0070b0401a02020b800e1012008080c0a801c4a10123cc0404063840480218830ea007250dc482b0203000e1006808080c79001c200d0103028190038942024148105c007
  | 7, 2, 3 => 0x2504048022b03000e9e08034040417001c4a100101018411c38004a10120080817608090740202030c0e2503090080c0f801c9410120ac1819003840ee0d01010180071284048020610432e25081cc480202105c941108090043106389422103980808147080901a0202030c0e4a0809004047b801c20240101018f60038400404170e058007
  | 7, 2, 4 => 0x1284048020611032e257d040480202031c9424020303e35003be420240101018007128909c04060d400e2508090563106001c2024010101833163894202443808082e712be048020606400e1012034042e0c801cf810020303e38003894e634010102800708840480d020303ee1012008080c2e9d5c9410158101838003894202401010188d7
  | 7, 2, 5 => 0x3e008080c1c0d400e000803c080c0f8018be24010101875003840142443808080c7128405204060e000e6828040480202031d30101200818190038401a02020b87000712841f8240101082e1608034040c0c801c144612008080c00389420240101018fb71284004042183070e4a080900404220b9c4a10120088019003928203612010181f7
  | 7, 2, 6 => 0x1284004040608070e10120105c7f0f801c4a1012009fa0c0038942210120085c1970800818191c0b000ef00803c040406001c943612008080c1ab894221007808080c70830048040607c00e4a08160480202031c4a10010108038003894d010120081c0c71284048020608032e2508008080c220e1c202401010184442b84014020203028007
  | 7, 2, 7 => 0x80d84802020b8fee25120089a0c1a801c4802020b8fe35003a78200d0103032007080901a020203066e25088400404170e1c2024020303e8a00384048027f8105c0071284048020617000e4a08090560429001c00101b03c04040630001e02020306a006083f81e020203000e2508091220420001d921012008080c20b8942024268303e007
  | 7, 2, 8 => 0x1297c48020203000e101218c080c3a801c941081008080c003840487a01010800070809004920640400e250809008220607dc9410120ac620c003894202443808181970803c0404061d400e2401010183545001c4a1012008090000389420e112008082e712840480202030bae25080d8480226831c4a101200818196bb894d01012010181f7
  | 7, 2, 9 => 0x1284420240103818e1005091220202001c210612008082e003c14202401010180075104048020203000e1608028040406001c4a2401010440c1ab928221007808080c708300484e0203000e25080904c1c0f801c4a1012008090400389420240c0105c007080284802020b800e001b89056040600184a108181018380038401a020606470007
  | 7, 2, 10 => 0x3415c20240101018e250803c560406001c2c1007808080c003928202401010185d71284048020203210e1012138080c16001c202407808082e00389422100103032387128406c240109838e25120084c1c1a801c941012008185c0038952c1012008080c7128400404060e20ee25080909c4d06001c941012008085b0038946e24010105c007
  | 7, 2, 11 => 0x408404802020b800e2508090300c0c801c200a1200818190038942024010121c007128d848230101018e4a2f890040406001c4a1086808080c003841802401134180071b8901e020203000e2508090040406431c4a101218c080c003c2c200f010101800725040e6020205000e103d890040417001c4a1012008090a00389420020205212007
  | 7, 2, 12 => 0x250dc4802020b800e10120349c0406001c4a3712008181900389420180203070007080280404060e000e1083090040c0c801e201012008080c0038942036120105c1f712890082e0f8d400e251a090080c0f801c4a101203066190fbb9c2024010303200712840490f0101018e2508090080c0f8c1c202406808080c2f3928202401011200c7
  | 7, 2, 13 => 0x128d84802020b86ae101203c040c0c801c4a341b0900404063894204912008440c712890040c198646ae4a0809004040625dc4a37010101838003840487a01030380071284049150203000e4a08090040406181c2024020303e7500389422101200a280c70809004040644c00e10120089a0c16001c941089008080c003c4420240101018007
  | 7, 2, 14 => 0x68080900404060b1c4a1039808082100389420361200a2c0c7
  | 8, 0, 0 => 0x128782024010105c0081284048028c0101800800040480202031580070009420020606470007128406c2401010182e8128900404060b86a00812840040406070700080b040480d01010180087892820240101018008128404802020322e008498942024010105c00800128200f0101018007128404802020316e008128404804060b83e00812818202401010180080014020240101018007
  | 8, 0, 1 => 0x12840491e010101800808474480d010101800812840e624020303e00812c702024010101800812840042602030700080812448020203058008780942024010101800812c6c221012008080c8128404802130303200812842342401010180082504048020224818008128406c2448808080c82504048020203058008128912202020306a008128404802020b8320081284048028c81018008
  | 8, 0, 2 => 0x8124480d010101800812840480202032400081284048290101018008128782024010303200812b942024010105c00844040480202030580084f094221012008080c812840480202030ea00812840e63612008080c84989420020203070008129cc4802020306a00825040480d010101800812844202401010c20c84989420240103032008128404802020323e00800044202401010182c7
  | 8, 0, 3 => 0x128203612008080c712840480202031a0008001284802020306a00725041fc240101018008538942024020303e00812841f83612008080c8128404804061483e0087812820240101018008001f02002020307000700044202406808080c725094221012008080c8128442024010101838812840040406064700081287820020203070008001282024020303e007000940c240101018007
  | 8, 0, 4 => 0x9420240113418007000404802020b8fe00725040480202030ea00812c8c202401010180081284048020203202008080900404060b24400853894203612008080c8000418024010101800712840480202032420080809122020203058008250404802020302800800000200f010101800644040480d010101800812844204912008080c812840e6242701018008080900404060b858008
  | 8, 0, 5 => 0x12840480202030420081284048020203080008128404802020b858008128406c2454008080c8128915002020306a00812840e624011341800800094d01012008080c7080901a02020305c00812b94200202030700081285910240101018008081cd802401010180080004048020203114007788942024010105c008128404802020b8fa008128404924010105c00812b9420240103032008
  | 8, 0, 6 => 0x948942024010101800878894202401030320081284048020203250008938942024010101800812844202448808080c825094202415810180082505820240101018008000942024010983800712844202401010182e8128424c240101018008128423a240101018008128404802020324a00800094202401010440c7081cc48020203058008128404802022485c008080901a910101018008
  | 8, 0, 7 => 0x9420240103066197128404802020325600812844207312008080c8000942024010101830712840492a010101800812840922454008180081284048023f010180084f12820240101018008000942024020b83e007128416a3612008080c81284048020606458008250404802021841800808028480d01010180087889420020203070008081cc480d010101800812840480d010105c008
  | 8, 0, 8 => 0x942024010041800700128221012008080c7128406c240101018608000404802021d818007083fa0c2401010180082504092240101018008129cc6824010101800812840480d0103032008128400404060e16e008128404802020505c008080915002020305800800040480202030ea007250404802020307000800094203612008082e7000944802020b86a00712841fc24010105c008
  | 8, 0, 9 => 0x12841b22401010180080009420361200818197000944802060646a00712841fc240103032008128406c2401010181c8128900404060706a00896894202401010180082522020240101018008080901aa801010180080009420040607c700074a09420240101018008128404802020325800800094204c01010180071284048020203244008000942024060643e007128404804060703e008
  | 8, 0, 10 => 0x1285820240c01018008250404802020305c00812cbc20240101018008000401a02020302800712cb8221012008080c812844202454008080c800040488706808080c71289150230101018008128582024010105c00812840480202031e4008128404826020303e00812840480202031ee0080009420360101018387000940404060e06a007128404802060503200812841fc020203070008
  | 8, 0, 11 => 0x128782024020303e0084f0942024010105c00849894203612008080c8498944802020306a00812840480202030882e84a12820240101018008128404802021845c008128404802060666000812840ee2401010180082504048910101018008000404802020b858007498942024020303e00812840480202031c0008128406c2401098080c8128900426020306a0081284014240101018008
  | 8, 0, 12 => 0x40480d010105c007128900404060646a008250942024010105c0080024c20240124818007128404802020b870008128582024010303200800094202401010860c712878203612008080c8530942024010101800812842643612008080c851894202401010180080012820241581018007128404804060643e00812cc42024010101800800094202401010184170009420490118418007
  | 8, 0, 13 => 0x94202401010182070004048020606458007128409224010105c00812841504c010101800808090040406070580080026020240101018007408942024010101800800058200d010101800712858200202030700080009420240101080007000942024010101844725040e624010101800800094202414810180071284048020203212008128406c2401010181981284049330101018008
  | 8, 0, 14 => 0x12b94203612008080c81284048029b0101800800278200d0101018007080900426020305800812a202024010105c008519282024010101800812cd42024010101800825040480f01010180081284048023f0105c0084f0942024010303200812b942024020303e0085c8942024010101800800094221012008082e71284048020203268008000400404060e058007250946e240101018008
  | 8, 0, 15 => 0x8124f624010101800812840922401030320084984048020203058008000401a02020307000725094200202030700081284048020606650008128404802020326e008539282024010101800800094202443808080c725040480202030a400800040480d01030320072509420240103032008080901a0202030380081284048020606470008531282024010101800812840480202030b6008
  | 8, 1, 0 => 0x1284048a80101080008788944802020306a00849840480d010101800812a202024010303200812ce4221012008080c800094221001010183870809004040606458008128404891010105c0082504048a801010180080f04048020203058008080901a02130101800800094221012008181979c0942024010101800812840e6020203028008128409202020307000812844202401010181c8
  | 8, 1, 1 => 0x128406c2401010440c8000420c2401010180079d894221012008080c8128404802060b83200812840e624010105c008080901a020203032008250942024010c4180080f040480d01010180080004014240101018007129a0203612008080c812ce820240101018008128404804490303e00812844202401098080c812a20200202030700081284048040607c5800878894203612008080c8
  | 8, 1, 2 => 0x12cc42024010105c008128442024010101819812841220202030700081284048020203136008128583c240101018008441e4202401010180081284048029e0101800800040480f010101800712840480d020303e00812840ee24010105c008128404891010303200812bac20240101018008128400404060b8700081285820730101018008728404802020305800849894221012008080c8
  | 8, 1, 3 => 0x12840e602020307000812cf820240101018008001286e2401010180071284048a8010303800800094202401010882e700094203612010181f70009448040607c6a00712840e62401030320081289004260e81018008084f4480d0101018008538942024010105c008128404802021485c00872840480d0101018008002042024010101800700040f6240101018007001282024010105c007
  | 8, 1, 4 => 0xb14020240101018008001282024010303200700040487a01010180072504048020203038008001e420240101018007128900404060506a00812d00202401010180081284048a8010105c0085c8942024010105c0081287820240100418008000946c24010101835712841fc3612008080c812bf84802020306a008128404802020327e0087884048020203058008128404804060503e008
  | 8, 1, 5 => 0x80900404060b28600878894221012008080c81284049420101018008128582024020303e008128404802020b97e00825040480213010180081284049410101018008538942002020307000812a2020245401018008001f020240101018007000942024010c41800778840480d010101800853894202401030320081284048020614832008001282002020307000725094200f0101018008
  | 8, 1, 6 => 0x128427a240101018008000406c2401010182c7000900404060d458007083f84802020305800825078202401010180081284048a84881018008128404804308303e008128400404060e28a0081284150020203070008129a0221012008080c80004048040607c5800712858203612008080c84992820240101018008a20942024010101800800128202401010a40071284048a80103032008
  | 8, 1, 7 => 0x128428c240101018008000942024010101860708091507a010101800800040480d020303e00712b9420245400818008250942024020303e008128406c2401010184181284048040607c700084f0944802020306a008080900404060b8fe00800094202401011200c7128900404308306a008001282024010c418007250404802020303200800094207301010280074f0942024020303e008
  | 8, 1, 8 => 0x942024010b83200725394202401010180081284049240101018008000406c241d008080c7128404802020705c00800094221012010181f700040480202030fe00700094200f0101018007000406c2406808080c7000901a02020306a00725094203612008080c8083f8480d0101018008250944802020306a008128409224020303e008128900404060e06a0080009420240101018977
  | 8, 1, 9 => 0x9420240101018337a4894203612008080c812a20203612008080c8128404802130105c008129a02c1012008080c81284420240101018148250404802020c4180080b040480202030580081284420fe12008080c81284048020606690008000942002020b870007128404802020b8fe0081284048021303038008a38942024010101800812840923612008080c8129244802020306a008
  | 9, 0, 0 => 0x12a202024010101800800094221012008080c7128409224010101800800040480d0101018007250942024010101800812840480202030700084f09420240101018008128404802021841800800040480202030580071285820240101018008128404802020302800800094203612008080c7000944802020306a00712841fc240101018008000942024020303e00712840480d0101018008
  | 9, 0, 1 => 0x12b94202401010180081284048020203032008128782024010101800849894202401010180081284048021301018008000942002020307000700094202401030320071284048020203038008000942024010105c0071284048a80101018008538942024010101800812840480202030a4008001282024010101800712840e62401010180081284048910101018008128404802020305c008
  | 9, 0, 2 => 0x128404802022481800812840480202030580087889420240101018008
  | 10, 0, 0 => 0x9420240101018007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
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
  | 0, 0 => 0x5cdeb2f36b9675cdebc7cdae5e7fffb8c3ffebd8fffb9b3fffaf7bfffffffffffffffffffffffd0d65cdeb2f36b9675cdebc7cdae5e7ffffed3ffffd8ffffdfbfffff7baf257f3cb5ebcaf257f8f2d7af85cda92f36a9675cdab87cdaa5e7fffffffffffff00002040000084
  | 0, 1 => 0xfa8fe53fc1fc8fa8fcd9ff07f295cdeb2f36b9675cdebc7cdae5e7fa8fe52a01400fa8fcd9a805000c5739ed5febffc573bb757fafffffffffffffffffffffffffffffffffffffffffffffffffffffffff5cdeb2f36b9675cdab87cdaa5e7af257f3cb5ebcaf257f8f2d7af8
  | 0, 2 => 0xc5739ed5febffc573bb757fafffffffed3ffffd8ffffdfbfffff7b000000000000000000000000000c0038415c0bc8c0038915702f29fffb8c3ffebd8fffb9b3fffaf7bffffffffffffffffbbb7fffafffffffffffffffffff8326fff80d6fff8083ffe010fff8122fff8052
  | 0, 3 => 0x50da80c34a14350da8070d28507fffb9efffebfffffbbb7fffafffddf80837fe010ddf8122dff8052445292d16a9674452b8745aa5e75cdeb2f36b9675cdebc7cdae5e7000473c001427000464c0005084a3214d0c94698a3214383251a18af256d3cb5e98af255f8f2d7a78
  | 0, 4 => 0x59aea8335595059ae8e1cd56531ddffbef7ffbffddffbf7dffefffffffffea01400fffffffa805000fa8fe53fc1fc8fa8fcd9ff07f29fff8083ffe010fff8122fff80525cdeb2f36b967588eac5cd065a5c5738c15febd8c5739b357faf7bc5739ed5febffc57032657f80d6
  | 0, 5 => 0x5cdeb2f36b967588eac5cd065a53a8c612a014003a8c448a805000fedff7ffebfeffedffdfffaffef00000015febff000000057fafffaf257f3cb5ebcaf257f8f2d7af8fffffffffffffffffffffffffffef77fffdfffffef77ffff7ffffffff8083ffe010fff8122fff8052
  | 0, 6 => 0xfff8083ffe010fff8122fff8052ffffffffffffffa8feddff07fad0007f7c001fef0007edd0007fadfff8083ffe010fff8122fff8052fffffffffffffa32163c3251a9cffffffffffffffa8feddff07fad5cdeb2f36b9675cdebc7cdae5e700000000000000007cd90007f29
  | 0, 7 => 0xc0038415c0bc8c0038915702f29af257f3cb5ebcaf257f8f2d7af8fa8fe52a01400ffffdfba8fd052fff8083ffe010fff8122fff8052fa8fe53fc1fc8fa8fcd9ff07f29ffffffea01400fa8fedda80500005701ac03e037057032600f80d605701ac03e037057032600f80d6
  | 0, 8 => 0x7f7c001fef0007edd0007fadfff8083ffe010fff8122fff8052af257f3cb5ebcaf257f8f2d7af8fffffffffffff3a8c64ca8050845cdeb2f36b9675cd8306cda80c6ffffffffffffffa8feddff07fadc5739ed5febffc003a955702fadc5739ed5febffc573bb757fafff
  | 0, 9 => 0xc5739ec000000c573bb70000000af257f3cb5ebcaf257f8f2d7af85cdeb2f36b9675cdebc7cdae5e7fa8fe53fc1fc8fa8fcd9ff07f29fa8fe53fc1fc8fa8fcd9ff07f29ffffffffffffffffffffffffffffedff7ffebfeffedffdfffaffeffffffffffffff3a8c64ca805084
  | 0, 10 => 0xffffffea01400fffffffa8050005cdeb2f36b9675cdebc7cdae5e75cdeb2f36b9675cdebc7cdae5e750da80c34a14350da8070d28507a3214d0c94698a3214383251a18c5739ec000000c573bb70000000fffffffffffffffffffffffffffffffed2a01400ffffdfba805000
  | 0, 11 => 0xfff8083ffe010fff8122fff8052c5739ed5febffc003a950000084fffffffffffff00002040000084a3214d0c94698a3214383251a18c5729ad5fe977c572ba757fa5f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8326fff80d6
  | 0, 12 => 0x5cdeb2f36b9675cdebc7cdae5e75cdeb2e6952985cdebc79a54a186652d3d96ad676652f8f65ab5e7af257f3cb5ebcaf257f8f2d7af8af257f3cb5ebcaf257f8f2d7af8fedff7ffebfeffedffdfffaffef588ea03341940588e8c1cd065210000000000000057012200f8052
  | 0, 13 => 0xfff8083ffe010fff8122fff8052fff8083ffe010fff8122fff8052af256d3cb5e98af255f8f2d7a783a8c612a014003a8c448a805000fffffffffffffffffffffffffffaf257f3cb5ebcaf257f8f2d7af80000000000000057012200f8052fffffffffffffffffffffffffff
  | 0, 14 => 0xfa8fe53fc1fc8fa8fcd9ff07f29c5739ed5febffc573bb757fafff000000000000000000000000000fffffffb6bd67fa8fedded075a5fffffffffffffffffffffffffff5cdeb2f36b9675cdebc7cdae5e7ffffffffffffffa8feddff07fad0000000000000057012200f8052
  | 0, 15 => 0x3a8c612a014003a8c448a8050007edef3fb6bd677edefcfedaf5e7188c202201000188c0408804000ffffffea3f437fffffffa8fd0d6fedff7ea01400fedffdfa805000ffffffea01400fffffffa805000fffd7f2a01400fffd7faa805000fffffffffffff3a8c64ca805084
  | 1, 0 => 0xffffffffffffffa8fedda805084ddffbef7ffbffd88fad5df06fadffffffea014003a8c64ca805000fffffffffffffffffffffffffff00000000000000000000000000000000015eabef000000057aafeffffffffb6bd67fffffffedaf5e7ffffffea15410fffffffa855010
  | 1, 1 => 0xfffc692a01400fffc56aa805000fedff7fb6bd67fedffdfedaf5e7c5739ed5febff81212341250a9cfffffffffffffa20161c3201a8c3a8c612a014003ffc56aa8fd05200000015c0bc800000005702f29fedff7ffebfeffedffdfffaffeffffd7f3fffebcfffd7faffffafa
  | 1, 2 => 0xfffffffffffffc003a955702fadffffffffffffffffc76efffd0d600000015febff000000057fafffffffffffffffffffffffffffffffffffffb6bd67fffffffedaf5e75cdeb2e2010005cdebc78804000ef77fffdfffffef77ffff7ffffffffffffffffff588eac5cd065a5
  | 1, 3 => 0x57012257faf7bffffffffc1fc8fffffffff07f29fffffffffffff220060c2001084fffffffffffffffffffffffffff220041080040022004082001000c5739ed5febffc573bb757faffffffffffffffff3a8c64ca805084ffffffffc1fc8fffffffff07f29
  | 1, 4 => 0xffffffffff410ffffffffffd052fffffffffffffffffffffffffffffffffea01400fffffffa8fd052fa8fe52a01400fa8fcd9a805000fffffffffffffffffffffffffffffffffea3f437fffffffa8fd0d60007f7c001fef0007edd0007fadfffffffffffffffffffffffffff
  | 1, 5 => 0x15febff00000005702fad0007f7c001fef0007edd0007fadc5739ed5febffc573bb757fafff05701ad5febff057032657fafffffffed3ffffd8ffffdfbfffff7b108800020000010880000800000fffffffffffff01202240050094fffffffffffffffffffffffffff
  | 1, 6 => 0x5701ac03e037057032600f80d605701ac03e037057032600f80d6ffffffffffffffedffdfffaffefffffffffffffffffffffffffffffffffffb6bd67fa8fedded075a5ef77fffdfffffea07eddf707fadfffffffffffffc573bb757faffffff8493ffe410fff852afff9052
  | 1, 7 => 0x3a8c612a014003a8c448a805000ffffffea01400fffffffa8050005cdeb2f36b967588eac58804084fffffffffffd8ffffffffffff7bfff8083ffe010fff8122fff8052af257f3dfffffaf257f8f7fffffffffffea01400fffffffa805000ffffffea0b403fffffffa82d006
  | 1, 8 => 0xffffffffffd77fffffffffff5f750da80034a14050da8030d285033a8c612a014003a8c448a80500000000015f4bfc000000057d2ff9000000000000000038910002f2950da80c34a14350da8070d28507fffffffffffffffffffffffffffffffffea01400fffffffa805000
  | 1, 9 => 0xffffffea01427fffffffa805084fff8083ffe010fff8122fff8052ffffffffebfeffffffffffaffefffffffffffffffffebe7fffe5f7fffffffffffff10882040800084a3210c0c94298a3210303250a18ffffffffffffffffffffff07fadfa8fe53fc1fc8fa8fcd9ff07f29
  | 1, 10 => 0xfffffffffffff81212341250a9cfffb9efffebfffa8ba95ff02fadaf257ffcb5ebfaf257fcf2d7afca3214d0c94698a3214383251a18c5739ed5febffc573bb757fafff5cdeb2f36b967188c2448804084fffffffffffffa32163c2001084c5739ed16a967c573bb745aa5e7
  | 1, 11 => 0xfffd7f3fffebcfffd7faffffafa00000000000003ffc56aa8fd052c5739ed5febffc573bb757fafffffffffffffffffffffffffffffffffffffffffff00002041250a9cfffffffffffff188c2448804084fedff7ffebfeffedffdfffaffef05701ac03e037057032600f80d6
  | 1, 12 => 0xffffffee95698fffffffba55a180007b6c001bef0007ad50006fadfffebaffff977fffebe7fffe5f7bfad7f2a01400bfad7f8a805000ffffffffffebcfffffffffffafa0000000000000057012200f8052ffffffffffffffa8feddff07fad012008001401001200200050010
  | 1, 13 => 0x15febd8000000057faf7bfffb9efffebfffffbbb7fffafff00000015febff000000057fafff5cdef3f36bd675cdefcfcdaf5e7fffa9afffe977fffaba7fffa5f7ffafff3ff5ffcffafff9ffd7ff9fff8083ffe010fff8122fff8052ffafff3ff5ffcffafff9ffd7ff9
  | 1, 14 => 0xc5739ed4b4abcc573bb752d2af8000000049429800000001250a18ffffffea2b427fffffffa8ad0c6fffffffffffff00002040000084ffffffffffffffa8feddff07fad000012c00002700002040000084fffffffeb5ebcffffffffad7af8fffffffffffffffffffffffffff
  | 1, 15 => 0x7edef3ea014007edefcfa805000ffafff3ff5ffcffafff9ffd7ff95cdeb2f36b9675cdebc7cdae5e7ffffffffffffffffffffffffffffffffffffffff000464c0005084fffebaffff977fffebe7fffe5f7ffffffea01543fffffffa805505fff94d3ffe698fff953afff9a5a
  | 2, 0 => 0x5701ac03e037057032600f80d6ffafff2a01400ffafff9a805000ffffffea01400fffffffa805000c5739ed5febffc573bb757fafffaf757ffcbfebfaf757fef2ffafefa8fe53fc1fc8fa8fcd9ff07f29000000049429800000001250a183a8c612a014003a8c448a805000
  | 2, 1 => 0xfffebaffff977fa8eac5ff065a53a8c612a014003a8c448a805000fa8fe53fc1fc8fa8fcd9ff07f29fffffffffffff000161c0001a8cffffed3ffffd8ffffdfbfffff7bc5739ed5febffc573bb757fafff000000000000000000000000000fffffffffffff00002040000084
  | 2, 2 => 0x145000068800014180001a085cdeb2f36b9675cdebc7cdae5e7af257f3cb5ebcaf257f8f2d7af85cdeb2f36b9675cdab87cdaa5e700000015feabc000000057faafafa8fe53fc1fc8fa8fcd9ff07f29fffffffff5ffcfffffffffd7ff9fffffffffffffffffffffffffff
  | 2, 3 => 0x14a14300000000528507ef77fffcb5ebcef77ffff2d7af8ffafff3eb5ebcffafff9fad7af8fffffffffffffffffffffffffffffffffffffffffffbbb7fffaffffffffffffffffffffffffffffffddffbef7ffbffddffbf7dffefffdcdfb6f7ebbefdcdfbd7dfaefef
  | 2, 4 => 0xfffffffff5ffcfffffffffd7ff9fffffffffffffffffffffffffff000280c00014300028050000505bfad7f3eb5ebcbfad7f8fad7af8fffffffffffffffffffffffffff00000015febff000000057fafffc5239e15f4bfcc523bb157d2ff9005000c00a00300500060028006
  | 2, 5 => 0xfffffffffffffffffffffffffffffffffffffffffffebe7fffe5f7ffffffffffd77fffffffffff5f7000000000000000000000000000108800020000010880000800000fffffffffffffffffffffffffffffffffffebfeffffffffffaffef81210c049429881210301250a18
  | 2, 6 => 0x461000140000044480005000ddffbef7ffbffddffbf7dffeffffffffffffffffffffffffffffffc45396d5eabefc453b9757aafefffafff3ff5ffcffafff9ffd7ff9fffffffffffffffafffdffd7ffdfffc693fff410fffc56afffd052a3214d0800400a3214382001000
  | 2, 7 => 0xc5711e15feabcc5713b257faafafffea83fff950fffe9e3fffe573fedff7fb6bd67fedffdfedaf5e7ddffbef36b967ddffbf7cdae5e7fffffffffffffffffffffffd0d6ffffff3fffffcffffffbffffffbffffffffffffffffd7feffffafefffffffffffd8ffffffffffff7b
  | 2, 8 => 0xffffffffffebcfffffffffffafafffffffffffffffffffffffffff045012c02a027045030600a80c6fffffffffffffffffffffffffff000000116a967000000045aa5e7fffffffeb5ebcffffffffad7af8ef27ff3df5ffcef27ff9f7d7ff9ffffbeffffbffffffbf7fffefff
  | 2, 9 => 0xffffffffffffffffffffff07fada201450c80688a2014183201a08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe000000000000e38700000e7fff1803ffe0c0fff1800fff8300f03fce40c60ddf03fc0003180000cce30b3299220cce3c7cca64e7f03fc000c60c0f03fc0003183000f003f3c31e3c0f003f8f0c78f80cc00033280000cc0387cca00e7fffffffffffff00000000000000
  | 0, 1 => 0xf00fc000c00c0f00fc0003003000cce30b3299220cce000cca6400f00fc00000000f00fc000000000c0318e40c60ddc031bb703183fff03fce40c60ddf03fc000318300f03fce40c60ddf03ffb703183ff0cce30b3299220cc0000cca000000000e000001c00003b000000f8
  | 0, 2 => 0xc0318e40c60ddc0318000318300ffffc03ffffc0ffffc00fffff000fc031bf39f220fc0048fce7c00c0018000c00c0c0018000300300f0318000c60c0f0318000318300ffffffffffffffff1800fff8300ffffffffffffffff0000fff8000fff0003ffe000fff0000fff8000
  | 0, 3 => 0xf0ffc0c3ce1c3f0ffc070f38707fff18e7ffe0ddfff1bb7fff83ffccf00033ee000ccf0000cfb80000000000000000000038700000e70cce30b3299220cce000cca0000000e7fc001f3f000e7ff0007cfff331cf4cd66ddf331c383359b180f00003c31e000f00000f0c7800
  | 0, 4 => 0x33e0f731791d033e038cc5e418ccffbef3ef9ffccffbf7cfbe7ffffffffc000000fffffff0000000f00fc03fc1fc0f00fc00ff07f000fc0003f380000fc0000fce00000cce30b329922000e000cc06400c0318000c60c0c0318000318300c0318e40c60ddc0300000318000
  | 0, 5 => 0xcce30b329922000e00000000003fce71bf39f223fce448fce7c00fccff0bfe9fe2fccfc00ffa7f000000003ffffff0000000fffffff0f003f000001c0f003f800000f8ffffffc0c60ddffffc0003183000f003f3c31e3c0f003fff0c78fffff0003fc6000fff0000ff18000
  | 0, 6 => 0xfff00000c6000fff00000318000ffffffffffffff00fc00ff07f00000fffc001fff000ffff0007ffff030003fc6000f030000ff18000ffffffffffffff331c383359b18ffffffc0c60ddf00fc0003003000cce3080000000cce3c700000e70000000000000000ffff0007fff
  | 0, 7 => 0xcfc1b180f80e2cfc184803e03000f003f3c01e1c0f003f8f0078f8f00fc00000000fffffff00f80fffff00033ee000fff0000cfb8000f00fc033c19c0f00fc00cf06700ffffffc000000f00fc0000000000ff03fff3ff3f0ff03fffcffcff0ff03fc03e03f0ff03ff00f80ff
  | 0, 8 => 0xfffc0000dd000ffff00003fff0300000c6000f03000003180000f003f3c31e3c0f00000f0c7800fffffffffffff3fce448fce7c000cce30b3299220cc0000cca0000ffffffffffffff00fc000300300c0318e40c60ddc001800030030000000e000001c00003b700000ff
  | 0, 9 => 0xc0318e7f39f22c031bb7fce7c0000000e3c01e1c00003b0f0078f8000e003301900000e387cc064e7000e003f01f00000e000fc07c00f00fc00000000f00fc000000000ffffffc0c60ddfffffff03183fffccff0bfe9fe2fccffc7ffa7fe7ffffffc0c60dd3fce4480000000
  | 0, 10 => 0xffffffc000000ffffc0000000000cce30b3019000cce3c7cc064e70cce30b0218200cce3c7c0860e7f0ffc0c0c60c1f0ffc070318307f331cf7fffffff331c38fffff18c0318e4000000c031bb70000000ffffffc0c60ddf03ffb703183ffffffc00000000ffffc000000000
  | 0, 11 => 0xfff0003ffff22fff0000ffffc00c0318e40c60ddc0018000000000fffffffffffff0000000fce7c00f331cf40c60ddf331c380318318c0300000c6000c03038703180e7fffffffffffffffffc00fff8300ffffffc0c60ddfffffff0318300ffffffc0c60ddfff00000318000
  | 0, 12 => 0xcce30b3280000cce3c7cca00e70cce308cd66dd0cce3c73359b183300410c10600330078f30418e70f003f3c3001c0f003f8f0c00f80f003f3f39f3e0f003f8fce7cf8fccff080c00c0fccffc703003e7000e003301900000e000cc0640000000000000000ff03ff00f80ff
  | 0, 13 => 0xfff0003ffe000f030000ff18000fff0003cf6000fff0000f3d80000f00003c300000f00000f0c00003fce71bf39f223fce7fffce7cfff03fce7fc7fddf03fc00ff1ff000f003f302183c0f003f8c0860f80000003f39f220ff03fffcffcfffffffffffffffffffc00fffff00
  | 0, 14 => 0xffcff1bff9fe2ffcfc48ffe7f00c0318e7ffffffc031bb7fffffff0000003f39f220000000fce7c00ffffffc000000f00fc000000000f03fce7fc7fddf03ffb7ff1ffff0cce30bf39f220cce3c7fce7ce7f03fce40c60ddf00fc00030030000000000000000ff03fffcffcff
  | 0, 15 => 0x3fce7180000003fce44800000003fce71bf39f223fce7cffce7ce70cce30b3299220cce040cca6400ffffffc03e03ffffffff00f80fffccff08000000fccffc700000000fce3f80000000fce3ff0000000fff03f0000000fff03f80000000fffffffffffff300e400fc07c00
  | 1, 0 => 0xffffffffffffff00fc000000000ccffbef3ef9ffc00f800cf06700ffffffc0000003fce44800000000fce3f800001c0fce3ff00000ff000000000000000003ff00000ff0000003fe9fe20000000ffa7fe7ffffffc000000fffffff00000e7ffffffc01601dfffffff0058018
  | 1, 1 => 0xfffe718000000fffe4480000000f00fc00000000f00ff8700000e7c0318e40c60ddc0318300318318ffffffffffffff001c003301b003fce71bf39f223ffe7fffcffcff0000003fc1fc00000000ff07f00fccff0b3e99e2fccffc7cfa67e7fff03f3fffe3cfff03f8ffff8f8
  | 1, 2 => 0xfffffffffffffc0018000300300ffffffffffffffffe448ffffc000000003f39f3e0000000fce7cfffffffffffe0ddffffffffff83fffffffff329922fffffffcca64e70cce3080000000cce3c70000000cf31bf7cf7efdcf31bfff3dfbfffffffffffffff000e000cc06400
  | 1, 3 => 0xff03fffffffffffffffffc1fc0fffffffff07f00fffffffffffff33004083041800ffffffc00001cfffffff00000ff3300410c1060033004083041800c0318e7fc7fddc031bb7ff1fffffffffffffffff3fce4480000000ffffffc0c00c0fffffff0300300
  | 1, 4 => 0xfffffffffe000ffffffffff8000ffffffffc7fddfffffffff1ffffffffffc000000fffffff00f80ffffcff18000000ffcfc480000000fffffffcf7efdffffffff3dfbffffffffc00601dfffffff00180ff000fce4001fdd000ffb70007fffffffce40c60ddfffffb703183ff
  | 1, 5 => 0x3ffffff0000000ff07f00000e3f8001f3e000e3ff0007cffc0318000c60c0c031b8703183e70ff03ffffffff0ff03fffffffffffffc000c60c0ffffc000318300f0ffc0c3ce1c3f0ffc000f38700fffffffffffff033003800580180fce3fbf39f3e0fce3fffce7cff
  | 1, 6 => 0x300e400601d00303b700180ff0fc03f803803e0fc03ff00e00ffffffffffffffffccffc7ffa7fe7fcfffec0c60ddfcffff703183fffffffff329922f00fc00cc06400cf31bf7cf7efdc001800f307b00fffffffffffffc0318000318300fff0413ffe600fff0408fff9800
  | 1, 7 => 0x300e403f01f00300e400fc07c00ffffffc0c60c1fffffff03183000cce30b329922000e0000000000ffffffc0c60c0fffffff0318300fff031bffe022fff0048fff80000f003f3f39f3e0f003f8fce7cffffffffff39f22ffffffffce7c00ffffffc00e003fffffff0038007
  | 1, 8 => 0xffffffc0c6000fffffff03180e7f0ffc003ce1c0f0ffc000f38700300e400000000300e40000000000000003ff1ffc0000000ffc7ff800000000000000001bb700003fff03fc043c61c1f03fc070f18707ff3fff40c60ddff3ffff03183fff03fce4000000f03ffb70000000
  | 1, 9 => 0xffffffc00003ffffffff00000fffff1c07ffe0c1fff1c00fff8300ffffffc0c00c0fffffff03003e7ffffffffffffffffe000fffe400fffffffffffff30ce4000c20400f3318e4cd60ddf3318303358318ffffffc0c60ddfffffff0300300f00fc03ff9fe2f00fc00ffe7f00
  | 1, 10 => 0xfffffffffffffc0318300318318fff18e7ffe0ddf001800ff003000f003ffc31e3f0f003fff0c78fff031ce4cc66ddf031c303319b18c0018e00c00dcc001bb703003ff0cce30b3299220cce040cca6400ffffffffffffff331c380000000c0318e4000000c031bb700000e7
  | 1, 11 => 0xfff03f00c601cfff03f803180f800000000000003ffe7fffcffcffc0300e00c601cc0303b703180ffcfffbfc0c60ddcfffbff03183fffffffffffffff00000003359b18fffffffffffff0cce040cca6400f00fc03fc1fc0f00ff87ff07fe70ff03fc00601d0ff03ff00180ff
  | 1, 12 => 0xffffffc0c60ddfffffff0318318000fbec0019ff000fbf700067fffffe30bfff922fffe3c7fffe4e73fce7f80000003fce7f80000000ffffffc0c601cfffffff03180f8000000000000000303b700180fffffffffffffffffcfc48ffe7f0003300f401601d03300380058018
  | 1, 13 => 0x3ffffc00000000fffff00fff18e7ffe0ddfff1800fff83000000003fc7fdd0000000ff1ffff0cce71b329f220cce7cfcca7ce7fff0003ffe000fff0387fff80e7ff0fff00c00dcff0fff803003f8fff0003ffe000fff03fffff80ffff0fff3cf1efcff0fff8f3c7bf8
  | 1, 14 => 0xc0318e400001cc031bb700000f80000003ffffff0000000fffff18ffffffc028022fffffff00a00e7fffffffffffff0fc004800e00000fce3fbf39f3e000e000fc07c0000003fc00003f00003ff00000fffffffffc31e3cffffffff0c78f8fffffff3ef9fffffffffcfbe7ff
  | 1, 15 => 0x3fce7180000003fce7cf0000000ff0fff3ff1ffcff0fff8ffc7ff80fce31b3399220fce3cfcce64e7ffffffffffffff03ffb7ff1fffffffffffffffff000e4480007c00fffe30bfff922fffe000fffe400ffffffc0001c3fffffff0000707fff1c03ffe6c0fff1c00fff9b00
  | 2, 0 => 0xff03fc03e03f0ff000000f8000ff0fff0000000ff0fff80000000ffffffc038022fffffff00e0000f031ce40c60ddf031fb703183ff0fc03fbc39e3e0fc03fff0e78fff00fc03fc00c0f00fc00ff003000000000cd66dd00000003359b180fce31bf39f220fce048fce7c00
  | 2, 1 => 0xfffe30bfff922f00e000ff06400fffff1fffffe3ffffc48fffff00f03fc07fc7fc1f03fc00ff1ff00fffffffffffff0001c380001b18ffffc03ffe0c0ffffc00fff8300c0318e400001cc031bb700000ff0fc03180380220fc004800e0000ffffffffffffff031c000318300
  | 2, 2 => 0x1cf40006dd0001c380001b180cce30b329922000e387cc064e70fc03fbc39e3e0fc03f8f0e78f80cce30b3299220cc0387cca00e70000003fffe3c0000000ffff8f8f00fc03cc1ec0f00fc00f307b00ffffffc0c00dcfffffff03003f8fff1bf40c60ddfff1bff03183ff
  | 2, 3 => 0x3ce1c300000000f38707cf31bf7c31e3ccf31bfff0c78f8ff0fff3c31e3cff0fff8f0c78f8fffff0bffffe2fffffc7fffffe7ffffffffffffffff1bb7fff83ffffcfffbff9ffeffcffffffe7fffccffbec0c60ddccffbf703183ffcccfb0b3e99e2cccfbc7cfa67e7
  | 2, 4 => 0xfffffffff1ffcfffffffffc7ff8fcfffeffefffffcffff7ffbffff000fc0c0001c3000fc0700007073fce7fbf39f3e3fce7f8fce7cf8ffffce7ffffddfffffb7fffffff00000000c60dd000000003183ffc0018e00c00dcc001bb003003f800f000c00e00300f00070038007
  | 2, 5 => 0xfffe3fbffff3efffe3ffffffcffffffffffffffffffe3c7fffe4e7ffffffffff922ffffffffffe4e7f031c040c60c1f031c00031830030ce40830810230ce4000c20400cfffbffffffffcfffbfffffffffffffffffe9fe2fffffffffa7fe7c0318e40c60ddc0318300318318
  | 2, 6 => 0xe718001f22000e4480007c00c03f8e73c79ddc03fbb7cf1e7fffff1bf7fffefdfff1bffffffbffc0018000c00c0c001b8703003e70f0e3f3f31f3c0f0e3f8fcc7cf8fffffffffffffff0fff8ffc7ff8fffe71bffff22fffe448ffffc00f331cf4000000f331c380000000
  | 2, 7 => 0xc0300e00c601cc0303b003180f8fffe003fff900fffe000fffe400fccff0b329922fccffc7cca64e7ccffbef329922ccffbf7cca64e7fffffffffffffffffffffff8000ffffff3fffffcffffff8ffffff8ffffffffffffffff03f8ffff8f8fffffffffffc0ffffffffffff00
  | 2, 8 => 0xffffffffffe3cfffffffffff8f8ff3fff7ff7ffdff3ffffffdffff0cc03080280220cc03c700a00e7ffffffff39f3effffffffce7cff00000033299220000000cca64e70fce3fbc31e3c0fce3fff0c78f8cf01bf3cf1efccf01bf8f3c7bf8ffffbeffff9ffffffbf7fffe7ff
  | 2, 9 => 0xffffffffffffffffffffff07f00f001c00cc06c0f001c003301b00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 330 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 330 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 330 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 330 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 163
  | 7 => 954
  | 8 => 695
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe317bc0ac6ae25a1c3ba549c8b41b9b44dd072593a1db9e82c8c4e5221e5346e0e7275c4
  | 6, 0 => 0x5419917852e2883b51d1e9ae5116af9650e5d8f84f0542d34dcf91954d3b873f4c2dd4164becbec54aed52f749e08ee149a1ec1648e56eaf460b0e7f4590a12d4496da7141c4bb9841928dfe404c76813fe4e8e53f9caae83f7ea7063ea5bbc03e6537303d06d2483be4f8133ba760d239e18c933841c7213637363e34f7203034908f7832bb0aeb32a8c30d3200c8b731b108052d3b5aa92b94adae2aeff03e283e21852813f10727524b14246f5d2124493f28232e1e6b1f0bf30c1dbb4e961bb67bae19c8433d173cbfc416f5ed84160cea4914a1325d1439a4c11253a0971158674d11023d610f0124060cda0eb90c7009840655849303fa491101f24066
  | 6, 1 => 0xc6154cd7c522a039c34743b6c2cd66f8c13a898fbf16a43bbe67bfb3bddeb357bd1248a3b9fae1acb9d1f82ab802246bb6b328fdb60182d9b28e0b48b1cdd463ae6af10bacd2ecf3ac584acea97e8755a6c38eb0a421d7daa01f43419d9c1efa9d303c9a98567645935310539170764d9108e8b19004314c8d014f6a8b1a10198a9a2ae08a2eb07f8a00132488f1a408859c1b66858c8bea8324c883801e42247dd343317d7d2dd27a8a782178f2a07978169a8076a622da76993e0174cd285974c8c9f07261a56670ab72e86edf4e626edd31fa6d93e781663cb5146458ed2861560b465eeee6bc5eb35dbd5e77193d59e147c6572b4cc755f1f0d755d1a78e
  | 6, 2 => 0xfaa28721f9c9532bf72abc8af55bafb5f490a673f2100a72f1e0cb44eec73f62ee78ab1cedaadba1ebea33d8ebc8bc5ae9ff3cfde8bd8cc7e883c658e513dfb9e47111bde2e3ef3fe2259ab6e1d0aec2e1283118df0f0cddde254f36dbbe2aacd9801bd3d6b08bb6d6794582d5c100ecd5a4e72fd3d9ececd35020cecea12d9ece1e0f07c82d97b8c6a0f3be
  | 7, 0 => 0x1268587c12462f1e123c6cf712380e4212373fbc122f385d120d0f3e11dea1821166b2f31155d4ae1132116d0f084d450ef1adc50e55b3e30dc19b8b0d3120af0d0c48db0ce1019a0cd661dd0c51f0e90c50b1400c4eb3f30c3741000bab949e0b90d24c0b7efc6a0b5ddb490afc95d40aa1d2650a7fc5a8098bc15f0975d7d20901d23908b20ca8088f503b086b44250863fbfc07d6e7070796f16d07750b4006a902a106702c4b066fe2c1064302cb05b2248e05af99e505adbcb6058dcbef0587632c05521b86054c74f8047f0f410461d6ad03e8afb50395eaeb0353985502dd72760257a05d0208e82501f097fd017534a8016c59040127574300ef0bbb
  | 7, 1 => 0x23283cb822b6e41b22b0844122646c6f21d4aab7213bbbe82111477620ed1b2620a3afea202586ca2022f7f5201b7f3d1fc5d5bb1fa05fb21f9896121f6805141f30f3b61f295e471ef55c2e1ed7b4ba1ed5b76d1ebb6f221e2997161df284521dd253aa1d3a79991c885ade1c463f541c2f00e41c1ef24e1bf5e1041be51b771a683ad21a63583a1a416d9f19dea58d198e6699195c5a3419352012190ee44f19011df918aa08b018a455ac185fba4717e67a6017ab9634173acfc21720c066171520fb16bd0a591699bfe7168978ae1603e69b15fdd88f15568145150a310714a1325d146f223713a9910b138f9ca112f0a6e212c994d312a9864312705f9c
  | 7, 2 => 0x33606037335a973e33215d3932de8ce632cf991732cb631132baa1dc3299656d32483317323c3d3d322ea7cc31bcdfd3318387cf3130ddb9312bd04430e893b330be6335305d900f2fe1f3432fc17d132fa440a72f91b0f82ed47f692ed347fa2dc5cd5b2dab7bbd2d64f8e22d2e21932d0125432cfff2c22cfc51a92c6d3bcb2c5edd722bb7946e2ba14e5f2b8c9e672aaf75172a9d14172a4d2dfa2a2fc9032a23a6d429cea10f29b34711297ddec929689b0729410d6e2920c36128e7c89828e2a5cc28a985ec289256b1286b66a52650a4c8263e44b0254d36b02549d7b12507882b2460eddc245a4ce724565de423f828bc23daaaca23aa15062347ba41
  | 7, 3 => 0x457ff40045569c9145079e5844d0ef7c448f6a4143d8e3b5435eeaeb43354bb94329f26e432185c142aa1d8c428bfec142684e7d4128b85840f555e2406ff8b64062af31404c7681401693d33fc828593fc732ad3f7a90213f12a3aa3e4485aa3e1a552c3e17aa953e02b9c43dcec4d33dab0aa53da1925e3d6d90453d11f7173d0f72d43cdba6723c3901413c1464d73bf15eaf3bdd40a63bd580ae3bcb07e53a9cf1e93a837fd33a0aa44239c92dc2398a3a25395d73d2382a0789380b670e3783c7cf377d4003376dc5563756d8c2366f70bd362b09cc36276278360fe990358211e2356cfdb334a481ec347febe23416970033ad2bb433a0ac74338a6fa1
  | 7, 4 => 0x5554c4da54907275547ddd8e547798215476faa353e2c52953be1ef9537871ea536705d0531b31dc52ffcd5b5293950c52313ac05205269551eb5c38518fe0dd515b7ef15143c95d50d78bef50c39b6d50833f63506e1bf95046531d503135794fe7f0b84eee4c044ebea1d94e868bff4e84aa4f4e520b5f4e3b135b4cafc42b4c81eae24c761c6b4c3883bc4c30b8a94c04ca274bc292644b738f9b4b3064a84afd84554ac9823c4a5f2ddb4a3b6430497f984349432ed8493bd31c4935cbf248d1af4748c16f1048a6f8554896ed0a4847a86448471d1647ca3672479cdda94772ad2b4754165347495d3247131963470b1f8f46163cbf45c41d5d45c40885
  | 7, 5 => 0x67292f50670a92a766bd89e965cc2a05658f397f6524d4b4651dc5fb64e7d4c564e4a61b64b7501c647e4f74644a9cc8643dc7a963e0daa36341eb646333ab206332664b632d2c4362f9466b62d2f0bc6293bf806261d50e61c56d4a61bb2db46145a55360d8711c601628c45ff1b3485efaf1d35eebd2d45ec008105e1180a65e0f23d95e0501665dfc1d035dd1ec855d9a70015cbbb2015c439ef75b9705525b8cfa695b735ab45b71bd755b5bcf4e5b54d5225af6fac45acaf7bb5aa9b1995a85d80d5a7c5bdc5a25d20558fae6d358ee8ee358d6503158990b0c5843ae26577f99e15738079256fee7b256d1f58b565a280c5655fdd455e5f96d55a30f0d
  | 7, 6 => 0x778f12e87787a42876ffd32076d76d80760a71ff75fe789e75f9ddf474ad0fdc749600877477b3817473effc74558c937442312e73f4cb4673dd4e9e73bf77c173a42ebe733b500f7318b3507304484972e28b2371896e7e70f82e5c70e28eb770c3709970bc95de70988420708c04e0707c33a06ec311bf6eb8d1a76eb6ce5e6e87f4876e4aaddd6e295eb96e1219f96dfc4d186de910696d80e6b96d33b51a6d261d496d035f566cab3c426bdbbe3f6bd368986b8f2e4e6b656d6b6b1760cf6abde7ce6aa783276a6ccfd86a4fc7a969ed824b6983ba1368e8ec6068917245683bdcb16810395f67d84dd367c039f3677801c767764c0967690736674dd0a4
  | 7, 7 => 0x87354825872b45f9868e90528627a00085eece8885ad787d85a92f2585a43d05856ed5b2856b7e6685561182854d7a5485325e8684e3961f848f9194840328a083b5fb2483b3d1098395fa1283906c2b8387904d8376031f835c6a12835a6a95834c6f4283289b248323c835830044b182af60f1827d39af81da1edc81cf36fd80f6a1f780b06233804ad9dd7f4627427f01ecf87ea36a2d7e3e80ae7e09bf007ddf8e827ddc7ee47dc6b32f7dc0c5337d6d98b07d5f779a7d4c2e8a7d4a313d7d32d6be7cfd474b7c19601d7c1008897c0430ef7bf0e1537b4e07a07add5adb7a5f514d7a31278c79fd4f8379f6d08479d635997821608f7802883377be808d
  | 7, 8 => 0x98aea37a9879dadc985ee458983b381198053683977ebaaa977eacbc973a72729734bba097332a1496c610f2965daa89962b9e24961813fc95981966955ff46d9538f64595134b6995100f3094b41c9b943f0d86943cb6699429ed2893c5aa75938c4e49938391f791866ff39170764d91549cab913362cd9125cd8290faa97290f1ec09905e07939058e341902bd9f98ff38e718fef2ab18fe67b148f58542e8e7e34e08e5374d58e35f6e38e112fb38deb1aab8dda7e7c8d9ed34a8d86bf6a8cb2c2948c64859f8bc0f1b58b3519de8b21d3018b02c9b08abfe65b8a7e440e8a2c302288db1f0e887ad88e887a3a628836722087fec4f3874f0998873b829a
  | 7, 9 => 0xa9d98de9a9d0842ca960d11da9597478a957772ba94cbc5ba909ccaba8d2b317a890d603a87a93c1a86f5cd3a852ecffa73b2015a70b66daa6920cd4a668c145a659c14ca658f42ca6469128a610798ba60a9571a5d103d1a5c41861a5c13268a5b70c88a5b5c75aa51ec3d5a4a713dea46c77f8a3af0e4da369c4b1a31a7acda2fcbd1aa2b2dd73a27a91eba257c8cfa15a5326a13bc272a11191f4a0d8e4b1a06b35a99f9ed0dc9f929cb29f7f24f39eb10c2a9e64f7ce9e0ff80c9e03b6089dca96289da1da419c8dd2db9c1ba3339bfd82819bfb85349bf03e879bd4d33a9a9a9c9d9a70e3e49a6b8bd29a4a44089986d3b09980675698ee363e98b731ef
  | 7, 10 => 0xbcc9f2d5bc7fd68cbc2d337cbc1a0e58bbe8538dbbe1e79abb5ac399bb2a5285baf17c84ba97fc73b9ed5dc5b9aea48ab9a02ccdb92198a4b91d54abb8bbdcffb8b7c9c7b89a4bd5b87a1d51b7df36a2b7a1f54db777c4cfb7156339b6e288a1b6d16884b65761bdb5ffd66bb5ceec85b5c738d6b5c56513b58c4533b5422f97b4e29900b4cd11d0b3a2831fb398956eb3540f91b2f23923b2df2d80b2d4fcb7b2053b79b1c24a7fb099f784afe18784afa04881af7371edaf6e00deaee6cad0ae8c8948ae536968adde4a7caddb032badc0bf04ac9d4b7eac52b293ac247027ac013418abea5b09abe09f9fabda9852ab1a4f76aafa63baaa193f6aa9e9c4d2
  | 7, 11 => 0xcc57d8cdcc1679cdcc026b57cbbbebbacb8a6b6ccb77d926cb48cbdbcb3ecd41cb214f4fcb10e67ec9f6ecd5c984d3dfc976004fc951df9bc947e251c945605bc923c41cc90f67b6c7eaccb7c7699c7ac768f881c72e71cbc671ebdfc653f241c647bb61c639282cc61e73d1c616cff6c5bcbad1c56630fac53766f3c522a6e1c4715530c46dfcbac45af3f8c4529e39c42f90a5c3e25d53c3936b41c2ac82fec2931cfdc27c6a58c1ef4465c1e30f9cc1a0336cc19dc935c1609695c11e067bc10b3891c10650aac07bc497c047c27ec038cd43bfe392a3bfba1f23bf8c0a66bf2e94b3be8e421abe31eb63be0f41fdbdbb3942bd816734bd767df5bd31b417
  | 7, 12 => 0xdda7b50cdd568e15dce2616adcdc65ccdcd3cf97dc9f5b07dc58bf9fdc2ba2e3dbe5464adbc9c71cdb670c41db368354daebe8cfdabbe70eda08a985d9c165f0d969bdaed8d3cb1dd8c02ba6d8951d7ed85bfd9ed8494277d7a85431d74b9fccd6b8b554d63ff00fd61c71efd6188c5ed5669d3bd4f474f5d425d7e5d41e3ef9d3a1397bd3303415d318acc8d317b4a8d2f24fa6d2dd116ed2b6aafed225369ed130158dd1154594d0ecd712d0c9c0ead02833bad017bc1cd00e1af0cfd85c4fcf1dfca2cf0cfdf0cf007eb0cecd8243ceb9b6ddceace563ce696cdece1ea038ce143b7dcdd53e1bcd886acdcd2d8ac5cd2b2250cd12eb77cd05974acc6c8f2c
  | 7, 13 => 0xf06e3af4ef9e618def537269ef3eaf65ef3c85c6ee96297bee5af4e4edbe51e7edb1d2a7eda552d0ecb47623ecb0f16cec7fa9a7ec356af5ebc76511eb8a9a0eeaf1e320ead00ce4ea9f905bea6ddddfea653816ea5f4cd6e9d2a346e96737fde8a2ac88e89fd68fe85e723ee7dad2e7e73c13c8e7193909e70607bde6ac6e5be69c1567e560b635e4a791c3e48d0c5be485ba91e479324de3ecc48ae3d9d697e3b90755e2b9c617e27caca8e25b7ac5e2465c03e1ec5c4ee1ea5f01e15cfaa1e135bd76e123dac1e0f797ace0f0d7fce0287a1ddfdf4dd6dfb3d40ddfa234acdf5dfbe3de9d7d47de8040dbde6b731ade56cdcbde0c4de9ddf70573ddb07f9d
  | 7, 14 => 0xfff47b90ffd52eb8ff8fe190ff369139fefe296bfec3f0ecfe4105c2fe3e28e3fc7a2c85fc699d43fc3421c7fbf45abefbac7233fbaa49f4fb6c38eefb33ed66fb1a43defb0dc49efaf53487faf196c9fada76a0fa932365fa61d661f9ff19d6f9fe96e8f8fa423df870771ef82bfedbf817d350f7adaf7bf7335d8ef72e953df7231d4af6abdb76f6a47a04f5fdbaaff5edb246f5e8ae17f5aa601df55246cef49e48d2f494a606f48dc47df482416cf3ed51eef3e928d1f3bcc0f0f3b27306f3991c26f33f23e8f32d588bf2facd6ff2f4103cf2eaf353f2e228a4f167fef5f09c7637f09bb439
  | 8, 0 => 0x1795e897177b98cd17200d3a168f19c1168418b21602447c15dc6f6415c9f8f4159d845c143b447a13d5d67112afea60127e08431240e4c811f56dd811c0a858118dea881133706110fb98ac101f7d6e0fc3b1df0f0eb80d0e7cde9e0e76db430e249e6c0e0815b50dd52f760dadfa5a0c0d30c80c041ed40bfe0a830b0609310a944c7d0a6e173a0a1fa6d609ec4ea909d68ccf09b19a3509362f250933bcb008e88cc9089092cb0833f08107b6a0a6074f616d06f173f9060b2a7f04dcbd2404d9263804c063540449746d03b7b653039fa6b50335e21d02aad2c50262d47702364b0c0207384501dbcf0801203cb5011ae94c00e490f20028e6e600274461
  | 8, 1 => 0x2e8161812e5ad0f42e0e189b2ca599e42bf00e342aef8e702adb030f2aa796822a6313172a4594b82a4383fa2a2b821e2a134ad929fa667029d9da5e29cf5f9a29c14690299e18fb2946da2728e43b1e28c93b4a284eb304281f543527b71d74279ec662277001772641a02c2629e4ba2552014f25050bbd248a766323c8f7f1234f5f792337f35b22a83ace224ab55921973671218b9ba120e76f1520e0c95520d8266620d44a1520caa2101f6c42e51ec5cdd51dedaf2f1d7b6f651d4ba48b1d46315e1cf51ab41cca14431c4f9d401bfa5e071b23c1681aea0a4d1ac0a6871a8a871e1a300a051a23b76719cec2211959fc7a194af0fa17beeb92179e9253
  | 8, 2 => 0x48729a8747b97a1f47aa86504747e7a84729fcca4719203d46710d20466ebc01462a81b7460f732745ec0c41455186bb4518904744fa1db344a1f912449706aa4464ac9d43cc318042cb515e426ce24241c6a48641a5e610417b749f4127055140fbaa5140c7e70740883beb404f1c0b404bf199402ec0493ff68f7c3f3c68383e8e344a3e70b6583d5b38783d421e443cecc7523c82caf53b6409d33ab903833a18cd32394fb8b438e1339038b59803378e462f36703f89366502913545ba56351f28e734f241283396ca9332f7a626326090e2321af598320ae77e31e4c1ee316d48f4313adfc0311d5e6430f8a7683011811f2fb62c572f2a78582ecb0af8
  | 8, 3 => 0x5f0070025e76f40d5e48a0085e10b92b5d220a4f5ccd19515b61707b5b104e755af5aeb05abc8ed05ab1743c5a3189ca5a2a1e4758d9d41758afec95587cebf4586cdc5d5783654a573356b75709eed657071c3856f6dacc56cab36256bc14ea5652daa6562090c7560e573b55ce8c7e55ca6f1f557aa3be54e8561753a138d5536d36bc52fb22a852f4ce4052d9dbb352c2d7205288adbf5259d3f651ece45051e8ca4851b693ab51800ebb50a5f51e4fd860234fb656414f47666b4f0792e54efaa39d4ef8d9b44d654bd94d1f0d0a4c976bcf4c75e6344beff0934b8bd0864b7de2204b68370a4ace0da2493fdda948f6e8af48dc8e6448c49ed048812873
  | 8, 4 => 0x7546e97a7506df3b74b531aa7487d28873f5bfea73c806ee7276fc04723112c2715d841070c409cc70a561d7709007b36ffb47d66ff842d26fe334a96fdeeb236efb5b9c6ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16ce1db266c7230226c5c61f96c2af9786be59fe46bdfc9916b6945db6a7dfc4669dfb63469a020e96990f250698745fb696c7d4d6905f1de68cac957687be4eb68745794686b79bd685e33e16822534b67fd978d670c27f96633c4bb661c891c65c41156657e3cb1653f8376640b0b2163e0daa363794d07633a7e58632cf89862e4a82462c0d36d6256236e623d59bb615fcb7161437d3a5faa0f485f8fb3395f78e8c65f26e47d
  | 8, 5 => 0x8d7050208ca08ee28bfe1f158bf9ac1f8a80765f8a59084f890870db8836d17687d44ae6878f7c00878bfb77873abcfc86c9d4be86ac8cc8869920c385618e7785096e7584bd328384b2584b848e73398451120283f51b858379858d82de9adb82912c53826e74648245fc6c81a96b4a81825f16815d8ac980f8674380bf2f29805cdfa17f4e6f717f3218677eb1fcf27e66cd0b7e439ce07df89e587dbe67387d7af2fe7d5434c97c5f19567c5139427bf5a68f7ba151157b8712767b6994847b4f81ea7b0410d479eed83c796de2c779413ee277b1e1af7761408c775fe21d76f5200b769239d87656ba3b7610422375b4b9f875ae762f75a3384475835276
  | 8, 6 => 0xa64c4c6fa6132c8fa5b90342a5979a20a54897d8a5131d6fa4ef49cfa4050625a390573ea34f92c2a310e41ca22ad984a02f27bea025d6c4a01ea3699f8059509f7083209f665d639eca81749e7fde839e2ebeaa9e2240289d99e6009d88b8ae9d7dd3be9d5b548d9d31aa1e9c702a6a9c2c93259af4a6149a6fb1559a5bde5f9a24df759a1ae87b99f3538199e04af999a889eb99563c29971576b396ebd01495f6170295cf9faa95beaa3695a5e4029575775e95152c9b941f9bb893ef512a93ed392e93cd976f92e93b1e92b76c1d92271bc392251e7690222cbd9016997d8fd5b8278ee5c27c8ed83cbc8dec59b18dbb17a38da96a018d9ed34a8d7d2b80
  | 8, 7 => 0xbceb6dddbce3f9d8bc61b383bbe65413baf6b536ba6412eaba15e17db995bea1b94a71c2b94a176eb91526ddb903213fb8d96746b87c35b6b84fe4f7b7f3667ab76a8e48b6e81122b6c6f64cb6b87180b640ec43b5f3d32ab5e71c9fb5416367b3a83e66b3a73663b36f1e86b2ecfe63b2eae545b2840b19b270e6dfb1fbc708b07988ffaf86cb7baf547629aec60e88ae13f666ad3efc7baccc7517ac905a35ac857047aba72f48ab8343f3ab623f55ab5143c1aaaa1b96aaa0bd87aa15d0baa9e83c70a9dcb0daa920f00ca9167427a8c21fe0a82ec5e4a7ed7759a7b45779a787170ba776da72a7451c10a7325707a6ccf1cda6c36e48a69ea38aa68a021d
  | 8, 8 => 0xd8a178c2d8a058a1d87c10cfd76b586dd7575791d6d9413cd64c01abd5e9f6c8d5c491f4d4950c5cd4029aa7d3c19d67d3803890d3360f72d220727dd170931fd0deac72d0a04b2ccfe73cd0cfb04a49cf539ec1cf2bfc21cf23b8d0cf1ff9efcf1dfca2cee4c0d7ce88a557cdfdc547cd75390ecd087d4bcbd11ae8cb2b9d74cb166e46cad798a1caa8a944ca5ab8dac93813c2c92832a7c88e04d1c8056c20c78ef939c78e6c5ac74fc98cc749d4ecc665ab70c5abd254c4fea445c4c3a943c43ae79cc3c94e1ec397ce49c28895cfc24a4dcbc23db30dc1c961a3c1c7c6d9c1a17268c15f4a0cc0eaf36bbf932072bf5cbc94bf043721bd501a59bd29a123
  | 8, 9 => 0xec49cb77eba772bfeb937f53eb6ceaeaea52f08fe9c11186e9b0e5b2e98d012ee970ad47e93f53c7e90c618ae8f8b3cbe8d4bc73e819b351e7b46f4be7919837e7484ecae6c9add1e6b6c017e682d354e6156434e5b9d19ce55f5cede548998ee5439b84e54102c5e527729ee4f1973be4b34988e48b24f7e474394ae3fb291be3e7eb29e3db6be9e39c45fae2b31bb3e2a2b535e1daa23be1b418c1e052c65fe04b7191e009c248dffc3c88dff6d8e6dfdc66f4dfb9ecf3df995cf2df632782df424ec7def13f23de410a85dda70b2cdd4e61d9dd2676c2dd19f566dd1466bbdcdb46dbdb9cc1d4db78ca7cda67937eda3e4308da3bba91d9690896d8bf007f
  | 8, 10 => 0xff42f187fea82cddfe9a5094fe803dfafe1aa226fdcbb131fdae81a5fcfd74c7fcb2d280fc481500fbd7cab9fbb7c077fb8c9ad2fad91c3efa3b72c5fa15893bf9cf5244f9305a69f8df323ff8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f6177178f605fcfef5fca222f5d284e5f5c31063f59ee1c6f589f083f52384d6f4ea3e47f4d53b27f4611a7ff412b20ef4062968f3481209f2d2750bf2721ab8f1d02b41f19e7e90f1960915f1585dc2f11ca230f110d2ecf09436cef00f0daaefbcf3f8ef56e089ef463ff4edaeb856ed4cb68ced407379ecbf1979
  | 9, 0 => 0xfbb07c3ff4ea3e47dec9a6b6d54d50f2d292fa8ecd3d5fe9c2f82f95ac905a35aa83b7faaa179779a31aba409222e770904481bd7c19601d6992b6f763e0daa3506e1bf9475dbbe83f2081f131caa44b2efa42272eaf1240227957f719d9378513753dcd12859ef00ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4063101302001c4354c830200004631013028054c464c0400001c0354c83028054c464c04008054c464c040000000000000018054c464c0400
  | 6, 0 => 0x63141200001c1631413000000000000001001813014c300000001010120200000060d520200000000000030000062101202000006210120400000621012040000000000001001813014c3000018c61541300000000000000100000621012040018861141300001cc504c1300000000000000100000610d52020018c31541300000003154c200001cc564c03000018c6214130000000404042020018c61141300000000000000100040631413000018d631413000019c21541300001813014c3000018c621413000000000000003
  | 6, 1 => 0x1cc50406300000000000000100002631413000001e6314130000000631012020000062101204000006054c200000006210120400000610d5202000006310120200188641413000018c645413000018c6414130000085631413000015c42485300001016314130000000000000010000063101202001cc50402300001cc564c03000018c6214130000012631413000000000000003000d84608530000000000000010000000000001001056314130000000000000010000a63141300000000000000100000000000030000063101202
  | 6, 2 => 0x14c464c030000000611012040000063101202000000000000100000000000010018c64141300001813014c3000001e631413000018c6114130000002631413000018c61141300000000000000300000621012020000000000003000d860085300000006014d20200000000000010000000000001000005054c200001886114130000041631413000018c61141300000006310120400006631413000001e631413000014c464c0300001804608530000000000000010018c641413000000063101204000002104020400000600d5202
  | 6, 3 => 0x300000621012020000000000001000126314130000000600d52020014c6010d300000004104020400188641413000000a6314130000000354c820200000631012020000000000000000006310120200000621012020018c0494130000000621012040000000000001001cc5040a30000000621012040018c611413000000000000001000000000000100000000000010001263141300000000000000100000000000030008163141300001cc564c03000018c6214130000006631413000001e631413000000000000001
  | 6, 4 => 0x631012020018c625413000018861141300000000000000300188611413000001263141300000006114d2020000063101202000006110120400000000000030000a63141300000000000000000145631413000000061101204000000000000100000000000010018861141300000066314130000158600853000001e631413000014c464c0300001c5631413000018c64141300000006314120000085631413000000063101204000000000000100000600d520200002631413000018864141300000000000000100000600d5202
  | 6, 5 => 0x18c6114130000188641413000000062101204
  | 7, 0 => 0x80620000000000041020000000000000000000010110200000000000010000056002200000000000000300000631412000000000000001000000000610400000000000050000000084104000000000000000000048c120000000000000030000000000001000000000000000000000000060000000101102000000494c2000000063141200000005640e20000000000000050000063141200000000000000300000000000080000063141200000000010c1020000000000001000006314120000000049412000000031412200
  | 7, 1 => 0x620c1200000000000000000000000000010000000000006000000000e10400000560c9200000000480a20000000000000080000004941200000000000000000000600852000000000000003000005640e200000006054c200000000000000500000001081040000050416200000000080e200000000010c102000000480a2000000020402200000000080e2000000000000001000005040a2000000062101204000003608520000000000951040000000000000000000000000100000464c020000000000000030000000000004
  | 7, 2 => 0x5054c20000000000000030000063141200000000000000100000610c12000000056002200000000000a1020000000000001000000000a10200000000000010000000000007000005610d2000000000000006000000584020000000631412000000000000006000000000000500000560c1200000000081220000000000d5104000000000000800000610c12000000000000005000000000000700000631412000000000000006000000000000300000000000010000000000000000000000000500000000000060000000095104
  | 7, 3 => 0x6000002040e20000000000000010000000000001000000010810200000564402000000000000003000000000000400000610c12000000000000005000004140a200000000008410400000000000030000031416200000000694c2000000003806200000006310120200000000d510200000000d510200000204062000000003806200000000000000200000560c5200000000000000100000560c120000000504022000000000000000000000000000500000000951040000036016200000000000e1040000000000005
  | 7, 4 => 0x100000000021020000000000003000006008520000000000000010000000000001000000000000300000000000060000000000004000000290120000000038122000000000000002000000000000400000000000050000004806200000001044020000000000000010000000000005000000000000000000001441020000000040104000000000000500000000021040000064141200000001014c20000000058c120000000215412000000000000001000000380a200000000480a20000000000000010000010440200
  | 7, 5 => 0x10000000000004000000000000600000214122000000000002102000000010d10000000000000010000000000002000000000000300000001401020000000000006000003054c2000000025508204000000000000600000000000030000000012104000000580e20000000000000000000000140102000005040620000000560852000000000000001000005610920000000069412000000063141200000000000000100000000d5102000000010c1020000000000003000000480e200000003154c2000000000000005
  | 7, 6 => 0xd51020000000000005000000000e10000000000061040000000000001000000000000100000000000050000004802200000005640e2000000000101102000005640e200000000000000500000000000010000000000005000005640e200000000000000100000000c410000000515442000000000095104000005040a200000006114120000000464c020000000000000010000002802200000000000000700000000000020000000000002000000000210200000000000030000051541200000005040e2000000000000001
  | 7, 7 => 0x100000000061020000056002200000000641620000000059052000000000000001000000000000400000000000010000062541200000000000000200000460c1200000000580a20000000560c12000000000000001000000000000000000000000020000050540200000006314120000000000000010000000000001000006214120000000000d510200000069412000000000108104000000094c2000000000004102000000000000600000000000010000000000006000000001210200000000121020000004941200
  | 7, 8 => 0x1000000280e200000000000000000000000000060000000000005000006314120000000000000070000000000008000000010c102000000010c10200000360852000000000000001000000000000100000000000000000061141200000000000e10200000300c1200000006054c2000000000000000000000280620000000000000050000005812200000003601620000000000d51040000000000000000000000e100000000600e2000000061101200000000000000800000000c410400000000000030000000101104
  | 7, 9 => 0x200000000000020000000000003000006314120000000000000060000000000001000000000000100000000000080000021440200000001040a20000000000000040000062141200000000480e2000000000000002000004154c200000002141620000000000d51040000000108104000000000000100000000000060000000104104000000000000000000000000050000063101202000000294c2000000000006100000002140220000000164022000000000000001000000480620000000059012000000000006102
  | 7, 10 => 0x5000000080e2000000000084104000000008410400000101412000000006885200000000000000100000531012000000000000006000006354120000000000000030000031485200000000000000100000000000010000000000006000000000000300000000401020000005802200000000080620000000560022000000000000003000001041220000000631412000000000000006000005640e20000000000000010000000000005000003014c200000000000000100000621012040000000012104000000494c200
  | 7, 11 => 0x51544200000004608520000000000000010000031541200000002140e20000000000951040000000002102000000000e1040000000000006000000000000400000610d52020000000000003000000000000000000001081040000000000003000000000000100000314c420000000000000050000062141200000000010c10200000000000010000000000000000000080a200000002140620000000314c4200000000000000000000611412000000056440200000002154c20000000000000030000051402200
  | 7, 12 => 0x63101202000000000210200000000000060000000000001000000010c1040000000000000000000000000300000000000030000005806200000000014c100000000000000400000564c0200000004354c200000006314120000000000000050000006941200000006010d200000006008520000000504c12000000000000001000005610d200000000014c1000000026440200000001600e2000000000000002000005300220000000000000050000000000003000000081220000000000041020000063101202
  | 7, 13 => 0x280e20000000058412000000000000004000000010110400000360852000000000000005000000000210000000000000010000000000007000005140e200000000000000500000000c0100000000280620000000560852000000000000001000000000000100000001081020000000000006000000000e1040000000000003000006154120000000000000010000000000000000000580e2000000062101204000000694c200000005140620000000038062000000006416200000000000000500000001041040000063141200
  | 7, 14 => 0x1000000000610200000215052000000000000001000000010c1020000036085200000000394c20000000000401040000000040104000000480e20000000000000010000000002100000000000000300000504022000000020412200000000480e200000000000000100000000000000000000000000000000000000700000000000030000000000000000000000e102000000000000600000530062000000000000007000000480620000000000000030000000000003000000280e2000000061101200000005354c200
  | 7, 15 => 0x30000063101202000000000a104000000580220000000000000010000000000000000000010c102000002644020000000641412000000000000001000000000000000000000000050000000000005000001054c200000000000e10200000000000000000000000003000000000000100000000121040000000101102000000000000700000000000000000000101102000000000000500000000000010000000000001000001044020000000000000070000000006104000003014c200000000480a2000000063101204
  | 7, 16 => 0x10810400000001011020000000000003000005040220000000314022000000000000002000005040620000000000000020000062141200000000394120000000049412000000000000001000000000000400000000000010000000002100000000000000200000000000020000000000005000005640e2000000000000002000000000000400000000000040000000000006000004154120000000631412000000000000001000005040a20000000000000030000000000005000001000220000000464c02000000000000003
  | 7, 17 => 0x58062000000064541200000000000000500000641412000000000000000000002154120000000564c0200000004354c20000000000000060000000000002000006314120000000610c120000000560022000000060085200000000000000200000560c92000000000000007000000000000100000000000030000030402200000000000000600000264402000000050501200000005040e20000000560c1200000000094c200000006054c20000000631412000000000000007000000000000200000000000010000000012104
  | 7, 18 => 0x6314120000000504062000000031406200000000000000300000560c52000000000002104000000080e200000000000000300000504022000000000000003000000000000100000001011020000060085200000001000e200000000000a102000000000000100000000000050000000000001000000580e200000000694c2000000005881200000000580e2000000000006100000000010110400000000000060000000000006000006314120000000000d51040000000000001000006314120000000360162000000000000003
  | 7, 19 => 0x500000000000050000061141200000002054c200000000394c20000000000000010000000108102000000010810400000000000010000064141200000000004010400000000000050000030406200000000480a200000005040e2000000000000002000003140e20000000460412000000005812200000000000000600000530062000000000000003000000000000100000611012040000010440200000000000000400000000000010000000000006000005644020000000560c5200000005354c2000000000000001
  | 7, 20 => 0x9052000000000000006000000494c200000000380620000000505402000000050406200000000080a2000000056085200000005610920000000000c810200000000000060000000000003000006054c2000000000101104000000000000100000000000000000000000001000000010c102000000000000100000001081040000000002102000000000e10200000000000010000061101200000000000000300000000000060000000000004000000000000100000038c120000000000021040000000000008000000394c200
  | 7, 21 => 0x100000000000010000061141200000000000000100000000000060000006941200000005640e2000000000000001000000000210000000000000050000000000001000000000000100000611412000000000002100000006310120200000000000010000003802200000000081220000000000000030000000000003000000000a104000000380620000000000000010000000004102000005040e2000000061141200000000000000600000000000010000000000003000000000000100000000000050000000108104
  | 7, 22 => 0x10000062101202000000000e1020000000000000000000000000100000611012000000050540200000000000000600000000000060000000012102000000000a104000002140220000000064162000000000000000000000000a104000000004010400000560c92000000000006100000000000610200000000061020000000000001000006210120400000214122000000000000007000000000000200000009012000000000000006000000010c102000000000000100000000061040000010541200000006054c200
  | 7, 23 => 0x1000005040220000000300c1200000000000000300000631412000000005812200000004140e200000000380620000000048062000000000000003000000000000300000001011040000000000001000005140a2000000000000006000000280e200000006114120000000000121000000062101204000004140620000000631412000000036085200000000010410400000000000000000000104104000000000210400000000000060000063141200000000580a200000000280620000000000000010000000000006
  | 7, 24 => 0x3014c2000000000000005000000294c20000000300c120000000631412000000000000001000000480a20000000000000020000000000000000000190120000000000000020000000000001000000000a10200000564402000000000000003000000010c102000000000e1000000051412200000000480e200000005640e2000000000002104000006314120000000000000010000042485200000000000000100000000000010000000000000000006154c2000000000000008000000000000300000560c52000000061141200
  | 7, 25 => 0x314c42000000000806200000002148120000000001011020000000000000000000000a1040000000000003000005600220000000000000070000063141200000006314120000000000000000000006416200000000014410200000000000010000000000000000000000a102000000494c200000000000610400000000000010000000000005000002140e200000006314120000000058022000000063101202000000004010200000000d510200000000000010000000000000000000390120000000641412000000000000001
  | 7, 26 => 0x10000026440200000000094c20000000000000060000000000001000000000000100000000000010000051544200000000010c1020000062101204000005040e200000000010c10200000000000010000020541200000005040e20000000000951040000003802200000000000e104000000014d1020000000000001000000000000600000611412000000000000001000006214120000000000d51020000050406200000005608520000000214162000000063141200000006314120000000000000010000056109200
  | 7, 27 => 0x40000000000006000000000000600000505402000000000000001000006314120000000504122000000051416200000000580e2000000000000003000005610d2000000000000000000000014c1000000004941200000002154c200000000000000500000000000050000000000001000000010c1040000000000002000000000000100000000841040000005806200000006110120400000564c0200000005040a200000004354c200000001040220000000600852000000056085200000005640e2000000062101204
  | 7, 28 => 0x10000000000001000006114120000000300c120000000000000000000053006200000000581220000000000d510400000000000010000063141200000000004010200000000000010000000000006000000000000100000000000010000000012102000005354c2000000000000001000000694c2000000000002104000000380620000000000000000000046085200000001000a20000000631412000000000000003000000000000000000000401040000062101204000000580a20000000000000010000000000001
  | 7, 29 => 0x28c12000000000012104000000000000600000000061000000000000000000000294c200000001040e20000000000000000000000000007000000000000100000600d5202000000001210000000000000000000000108104000005040a200000003140a200000005154c200000000394c20000000000000010000000101104000000000000100000000000010000010406200000000000000400000000000020000010012200
  | 8, 0 => 0x2000000000210000000000000010000000149100000000000000400000000000060000000000006000000014c10000000001081040000000000003000000000000300000001011020000000000003000000000000300000000d51040000000041100000000000000300000000000040000000000004000000000000400000000000010000000000000000000000000300000000c01000000000000002000000000000600000000000020000000016100000000000000100000000000040000000002102000000000a104
  | 8, 1 => 0x30000000000001000000010d100000000000e10200000001011040000000141100000000010410400000000000000000000000005000000001210400000000000020000000006102000000000210000000000d5104000000000610000000001441000000000000000000000000000600000000000010000000016100000000000210000000000000020000000101104000000000000100000000000020000000000004000000000000000000001441000000000000003000000014c10000000000161000000000000002
  | 8, 2 => 0x14d10000000000000030000000000004000000000610000000001081040000000141100000000000000600000000000000000000000007000000000e10000000000c4100000000000000600000000000040000000000004000000014c1000000000016100000000014110000000000061000000000002100000000004010000000000021000000000000004000000000000600000000000010000000000000000000010810400000001411000000000000002000000014c100000000000000100000000121000000000000000
  | 8, 3 => 0x6100000000000000400000000c01000000000141100000000014c10000000000d51040000000101100000000014c10000000001411000000000012100000000004110000000000c9100000000000000200000000000010000000040104000000000e100000000000000500000000000020000000000004000000000e1000000000000002000000000000700000000000020000000000002000000010c10200000000411000000000141100000000000e10000000001011020000000006100000000000a100000000000e100
  | 8, 4 => 0x121000000000000004000000000e1000000000000003000000000000400000000000050000000000000000000010910000000000121020000000002104000000000a10000000000000020000000016100000000000610000000001011040000000101100000000000000400000000851000000000000004000000000e100000000000210200000000c510000000000000020000000000001000000000000100000000000020000000000002000000000000600000000c510000000000000030000000145100
  | 8, 5 => 0x60000000085100000000000210000000000000050000000105100000000000000400000000000030000000000001000000000000500000000811000000000000002000000000000400000000000020000000002100000000000610200000001411000000000000000000000014c100000000010d10000000000000020000000141100000000000000600000001011040000000000002000000000000400000000021000000000095104000000000e1040000000006102000000000000000000000000040000000000002
  | 8, 6 => 0x20000000141100000000000a10000000000000010000000000000000000000a102000000000000600000001411000000000000002000000014c10000000000d5102000000000210000000001491000000000002102000000000a1040000000000002000000014d100000000014d10000000000000020000000000001000000000e10400000000c41000000000002100000000000a1020000000000001000000000610400000000000000000000000003000000001610000000000811000000000000005000000000e102
  | 8, 7 => 0x12104000000000610000000000c1100000000000e1000000000016100000000000000100000000c510000000001491000000000095104000000000e1040000000000001000000000610000000001011040000000000001000000001210000000000d51020000000002100000000000000000000000c110000000000021000000000000003000000000000400000000000020000000000000000000014c1000000000000005000000014110000000000000060000000000003000000000e100000000000e1000000000000002
  | 8, 8 => 0x6100000000000a100000000000000100000000000060000000000002000000000000000000001511000000000000004000000000000300000001401000000000000004000000000e1000000000016100000000000e1020000000109100000000000000100000000000010000000000004000000000000000000000000040000000141100000000000610000000001441000000000000006000000000e1000000000006102000000000000100000000161000000000002104000000000000200000000000020000000000005
  | 8, 9 => 0x100000000000060000000081100000000000000300000000000040000000085100000000000610400000000d5102000000000000200000000021000000000000002000000000000600000000121020000000000004000000000000400000000021000000000000006000000014c10000000000000040000000000000000000000e100000000000000100000000000020000000108104000000000210000000000000040000000002104000000000a102000000014c10000000000000030000000000002
  | 8, 10 => 0x6000000000000600000000c01000000000006100000000000610400000000851000000000002100000000000a1000000000000004000000010c10200000001411000000000002100000000000000600000000000020000000000000000000001210000000000c9100000000000a10000000000000020000000012104000000008410400000000000000000000016100000000000e100000000001210200000000000030000000000000000000000a10400000000d5104000000000a10000000000c11000000000000000
  | 8, 11 => 0x60000000000006000000000000200000000000020000000000002000000000000100000000000040000000000001000000000000100000001411000000000000003000000000a100000000010810400000000000020000000105100000000000e1000000000000004000000014c10000000000851000000000002104000000010c1020000000000003000000001210000000000c1100000000000e1000000000145100000000000a10400000000000010000000006100000000000000000000000000020000000012100
  | 8, 12 => 0x4000000001610000000000c5100000000004010000000000000040000000000000000000000610400000000000070000000000001000000000000600000000000010000000000003000000000000100000000000050000000151100000000010d100000000000000300000001401000000000000004000000000e1000000000000000000000000e10000000000d5104000000000000100000000121020000000141100000000000610000000000000020000000000003000000000000200000000021000000000000005
  | 8, 13 => 0x10000000000005000000014010000000000c4100000000000000100000000000040000000101104000000000e100000000000000300000000d51020000000141100000000001610000000000000010000000006100000000014d100000000004010000000000161000000000000004000000010110200000000000000000000000006000000008510000000000c410000000000000030000000012104000000000a102000000010c10200000000121000000000000001000000000a10400000000000010000000141100
  | 8, 14 => 0x4000000014c10000000000000020000000000002000000000000400000000c0100000000014c100000000000a10000000000c510000000000161000000000000001000000004010000000000000050000000000000000000004110000000000951040000000000002000000000e104000000000000200000000000020000000000006000000000000100000000000010000000000005000000000a100000000014c1000000000000006000000014110000000000000020000000002100000000000e1000000000000002
  | 8, 15 => 0x121000000000101102000000000e102000000000a100000000000a1020000000000004000000014c1000000000006100000000000610000000000021000000000000001000000014c1000000000000004000000000000300000001011000000000109100000000000000100000001091000000000000006000000000000400000000951040000000000004000000010110200000000000020000000000001000000000000600000000000050000000000003000000000a100000000000000100000000000060000000145100
  | 8, 16 => 0x3000000000000300000000c910000000001051000000000000000000000000000400000000121040000000012100000000000000400000000811000000000000006000000001210000000000000060000000081100000000000610000000001511000000000000001000000000000400000000000010000000000004000000000a1000000000006100000000000210000000000121020000000012100000000000000200000000d51020000000000000000000010110400000000000040000000141100000000000e100
  | 8, 17 => 0x2000000000a1040000000000002000000000a10000000000161000000000002104000000004110000000001081040000000101102000000000000000000000c110000000000000060000000000003000000000000400000000000060000000000002000000009510400000000000040000000000001000000000e10000000000021040000000000001000000010c1020000000000000000000000e1000000000000006000000000000600000000161000000000002100000000000610000000000061000000000040100
  | 8, 18 => 0xe1000000000000001000000000000100000000000010000000006104000000000000100000000161000000000002102000000014110000000000061000000000012100000000000000000000000401020000000000000000000001210200000000d51040000000000001000000014910000000001451000000000000000000000001210000000000000050000000095104000000000e1040000000016100000000000000500000000000060000000000004000000000a10000000000121000000000000002
  | 8, 19 => 0x6000000000000100000000000030000000000006000000000000400000000021040000000000002000000000000100000000d510400000001011000000000000001000000014c100000000000000500000001411000000000002100000000000a10000000000021020000000000006000000001610000000000000030000000144100000000000a104000000014110000000000000000000000151100000000000610000000000000010000000140100000000014c100000000000000400000000161000000000101100
  | 8, 20 => 0x2000000000000200000001051000000000000004000000010d10000000000951040000000000002000000000e1040000000000006000000001210000000000000050000000000007000000014c1000000000000003000000000000300000000061020000000002102000000014c100000000010510000000001411000000000000006000000000000300000000000010000000000002000000000000100000000d510200000000121040000000085100000000014c10000000000121000000000000003000000010c102
  | 8, 21 => 0x10000000016100000000001210000000000c9100000000000e1000000000006104000000000e10200000001451000000000108104000000000610400000000161000000000000002000000001210400000000000030000000006100000000000000100000000061020000000000001000000000a100000000000000200000000161000000000000001000000000e102
  | 9, 0 => 0x4000000000000200000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000000002000000000000200000000000040000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000004000000000000400000000000000000000000000000000000000200000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 5 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 7 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 8 => checkCutEntry dom_59 roots_59 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 211 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 211 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 739 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 739 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 416 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (4439565246096627823593433670148904959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95892__k11_aux

theorem PEqualNP.Outside.V_meta_95892__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439565246096627823593433670148904959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439565246096627823593433670148904959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95892__k11_aux.upper, PEqualNP.Outside.V_meta_95892__k11_aux.lower⟩
