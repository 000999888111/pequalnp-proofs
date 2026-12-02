import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128590__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5faf5f0f5faf5f0f5faf5f0f5faf5f0f5faf5f0f5faf5f0f5faf5f0f5faf5f0f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x474747470f0f0f0f474747470f0f0f0f474747470f0f0f0f474747470f0f0f0f
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x574757475f0f5f0f574757475f0f5f0f574757475f0f5f0f574757475f0f5f0f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xefef4747afaf0f0fefef4747afaf0f0fefef4747afaf0f0fefef4747afaf0f0f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaf5f0f5faf5f0fffaf5f0f5faf5f0fffaf5f0f5faf5f0fffaf5f0f5faf5f0f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffef57475faf5f0fffef57475faf5f0fffef57475faf5f0fffef57475faf5f0f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (4, 12), (13, 9), (13, 12)]
def r1sG : List Nat := [4, 5, 4, 13, 13]
def r2sG : List Nat := [0, 1, 12, 9, 12]
def mpG : Nat := 0x1f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x63fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x728a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (4, 12), (5, 21), (13, 9), (13, 12), (20, 16), (20, 21), (20, 28), (29, 21), (29, 25), (29, 28)]
def r1sG : List Nat := [4, 5, 4, 5, 13, 13, 20, 20, 20, 29, 29, 29]
def r2sG : List Nat := [0, 1, 12, 21, 9, 12, 16, 21, 28, 21, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 13
  | 4 => 70
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeee79c15e3941092db477102d48802f6c8699308ba61ef0dabe0ff876eddfd8a5fd1efee436bb7044152b77a39d616be100fb4cb
  | 4, 0 => 0xe9601681e8a74740e41c5aaae3941092e2ea7789e2ad2193e20582c4e14b216bdc9a0b92da8a0e89d9eee153d7564fbbd33d0093d10bfb52c4ad1d07c2bd6baec1df868bb850764db5efa0dab293a696b25d3a2cade290bdaa5271b9a9981060a89ed4e6a5fc9022a4e6fa879fa33eb09b89ef889a1151bd989df5a3931e10559188b59890e558fd8cd79fbf8a321c1e8793e3e87184a9af6c950e63655230a262a03cb3618f55705eb4483a5d0e4fc05b9741e95b6aff4a593118515300c8ea4ea4f45b3c885887378d279733ab6be82d9855e72d78590c2cb77ecd280668f423c90f5522c2ad1d1fed79861e67fd4d11a1f25e059b6c0503022fce00a5feb3
  | 4, 1 => 0xffd2784afee28888fd9a8e9bf0d483acee112c5aeda2b1e5
  | 5, 0 => 0xe14b216bdc9a0b92d7564fbbd1c462c8a05e836f9d29867a9655067c95e37367931e10558ff037468c6034cc872b0d7a865805667f3a6b5974bc402668219fae57a08a914ea4f45b369599932e4aa4b611a1f25e0a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc022202200c0c0c0c2222220000cc00cf3330000cc0ccc0e0202020
  | 0, 1 => 0x888888880300030cc88cc0220022000c0c0c0f0003000888880020202000
  | 0, 2 => 0x444444440003333cccccc033333000c0c0c0020200000444444cf3003322
  | 0, 3 => 0xccc0cc0333322004c4c4c4c0330000cccc444622220200000888a2220000
  | 0, 4 => 0xc8c8c8ca3232323cccc0c0f3003000c0c000033223322404040422202220
  | 0, 5 => 0x33332222ccccc0c00003030c800c80000000330ccc0ccf3303330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x715131c510d014f31c524c200e334530c710b314a10c528931c520c714631440cc20403
  | 4, 0, 0 => 0x873cb414f0dc408500346c715740855c3408715a41c5600414f60341c53d941c561741cf2d6454528f408528f450714f41c54cf41c50124
  | 4, 0, 1 => 0x1c58c0450528f41633c340a414f41c58d740a214c408528040871614085297408716047c714f414a3d8478714f45473cb408715d434714f4
  | 4, 0, 2 => 0x16328f40a81c040813cb41c501640879c0414f0d6408798b408700b41c55d640853ce408f2c340875cb49473cb41cf60b41c53c4454714f4
  | 4, 0, 3 => 0x5453c340a828f45471574007144314a3d646c714f4087166408714040853c340ab14f408a3cb4087157494714f41c53ea41c560c40853e94
  | 4, 0, 4 => 0x1c53ec41e33cb454714440871444547140408114f4
  | 5, 0, 0 => 0x8714f0142a0714f50151c53d021e714f508714f5d421c53cb50021c53d2e08714f5b421c53d421c53c3500714f59000873cb40071633d021c53cc500214a3d0288714f5
  | 5, 0, 1 => 0x21c501000853c340021c55d001c53d845421c53d421c528f5
  | 6, 0, 0 => 0x8714f4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe30e30fffe301cffc0e30e3a
  | 0, 1 => 0xe3a1cfe30e30000e30e30e30
  | 0, 2 => 0x1c503fff0ff0ff0e001cfe3a
  | 0, 3 => 0xff0ff01c51c0fc5e3a03ae00
  | 0, 4 => 0xfffe3afc0e30fc0e3a1c5e3a
  | 0, 5 => 0xffafff03fe3000f1cffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd34698bac6982cbfc8d77288
  | 0, 1 => 0x69a288fbc410453924688288
  | 0, 2 => 0x965037ffcfecbac288967d36
  | 0, 3 => 0xfbcfd8d772c8fed688012688
  | 0, 4 => 0xfbe6dbfdbd24b88fbe924698
  | 0, 5 => 0xfdafec024d340036dbfbc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
  | 4 => 15
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecbbbbbeec73bb34e646525bde9ba60ed1c462c8b6fa207da5b2e2ae8ca667118658056682d36d7a57a08a91420e420736959993159ce3aa0873600e
  | 5, 0 => 0xdf04d5e26b7d44eb64e0fdab43d60cad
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
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (7, 3), (35, 3), (6, 38), (36, 32), (35, 33), (37, 33), (35, 34), (36, 38), (39, 38)]
def r1sG : List Nat := [4, 5, 6, 7, 35, 6, 36, 35, 37, 35, 36, 39]
def r2sG : List Nat := [0, 1, 2, 3, 3, 38, 32, 33, 33, 34, 38, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 7
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xccba089cb11ff710acc81f928caa62724457c77d42f884ac3fb6096f
  | 4, 0 => 0xb6f5a4a59b5b93198caa627276e5fe7b4bb5933c3e9727f529f1a578
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055880000000033000000fffc000000f0aa000000aaf0000000f0cc000000008800000088
  | 0, 1 => 0xffff00000000cc000000cc0f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1383217321632133235341332103
  | 4, 0, 0 => 0xa9384a297402133a293429134293b4a2904
  | 5, 0, 0 => 0xa2934
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x465a9056ffffb9ad6fa90a98
  | 0, 1 => 0x2ffd0abc290
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe650001dfe2019ac20e20018
  | 0, 1 => 0x1ffe0e3c3df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 4, 12)] (by decide +kernel) (by decide +kernel) low_39

namespace S_55
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (7, 3), (35, 3), (5, 21), (6, 38), (7, 23), (20, 16), (22, 18), (20, 21), (22, 23), (22, 54), (36, 32), (35, 33), (37, 33), (35, 34), (35, 51), (36, 38), (37, 53), (39, 38), (39, 55), (52, 48), (52, 53), (52, 54)]
def r1sG : List Nat := [4, 5, 6, 7, 35, 5, 6, 7, 20, 22, 20, 22, 22, 36, 35, 37, 35, 35, 36, 37, 39, 39, 52, 52, 52]
def r2sG : List Nat := [0, 1, 2, 3, 3, 21, 38, 23, 16, 18, 21, 23, 54, 32, 33, 33, 34, 51, 38, 53, 38, 55, 48, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 23
  | 5 => 41
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf910ff83f8e89286da112955d8a29a18d2c53fb4c5cba029c5b0dfdcabe207eba269f2bc926c51818a41d5e47661a03c6b5cc4744c210c5733b2b367318e99333184b4cc2f2139e22def6d461ff4374c1c57eca314f4f1a21436297d
  | 5, 0 => 0xfc89f3b2fa14fe08ef3b6342ef0fd540d647c573d44e7f1ac8582b79ba0a573ea269f2bc97ae9bff93e7046c936795648f1cbef1820c535281b750a67fc925a97f334f977c469fea7b894f9779ebcb456d03cca36cf22bba6cdb5fa66b66dd1d69788b9168111a2b5eeb8f225ccb8dd256438df555636821553afb24538e1b1d50307fd64eae918e46c0099440e79bb33ffe12903e50664131d366d82aa6ab6016ea88c3
  | 6, 0 => 0xfebc5b5afc6186b5fab4a6aeede69525d8f9f269a3f876e69661eed3963660d144608fe23ed527902932dee32659db28236d2b7b165cbfdc11927a610322b61c
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000fa800a800a000a0fc00fc00f000f0c000c000000000ff000000ff0000cc00cc00000000aa00aa00aa00aa030003000f000f
  | 0, 1 => 0xee00ee00aa00aaa800a800a800a8cf00cf000f000fff005500ff0055f000f000f000f05500550055005530003000f000f033003300ff00ff
  | 0, 2 => 0xaa00aa00a000a088008800000000fa00fa00fa00faa000a000a000a0cc00cc00800080ec00ec00a000a0f800f800f000f0c800c800000000
  | 0, 3 => 0xff00ff0033003333003300330033ff00ff00f000f0f000f000000000ff00ff00cc00ccfc00fc00fc00fcff00ff00000000cc00cc00cc00cc
  | 0, 4 => 0xc000c000c000c000000000cc00ccec00ec00ec00ecfc00fc00000000ee00ee00ee00ee88008800880088ff00ff00aa00aafa00fa00000000
  | 0, 5 => 0xaa00aa0000000000000000ff00ffee00ee00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc508a40cb04840cb4c140c204940cb48140d108140cb40140c53c140cb08e40cd081430b08a40c120940c120740c508640c510140c20404
  | 4, 0, 1 => 0xc504840cb28840cb3d6430b08140c228740d509440cb0864
  | 5, 0, 0 => 0x6432ca794390b60150cb08405590cb8e2500314205000cb08a40cb08129610cb08150e02d805432c205450cb081215f0cb05e5743718055b0cb08150da2c205590cb6175
  | 5, 0, 1 => 0xcb081a94360204750cb05ea5590c178750cb08179432e8601564c2d805432c29c150030811d032cf081564360a1d43158081564355851432d808a50cb60199590cb9415
  | 5, 0, 2 => 0x190c560150cb08159432c204750d52c2055930b60a57c32d8054314b08150cb60121400cb0484
  | 6, 0, 0 => 0xcb08140190cb60a56432d804a66432d805466d90cb60166432e360166432d8047664354b60166432d808166432d806a66432d805e66432d89c160190d804750032d808150190cb05e57590cb6016
  | 7, 0, 0 => 0x190cb6015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1a0080ef02ebfffffe300000e00f800cd0040778174000000
  | 0, 1 => 0x1de05d0ef02e8668021c43f45fe5ff7f10fd17997fdfccbfef
  | 0, 2 => 0x1de05d0cd0043fffffe3880aa19a04c0ef02ebfffffe334010
  | 0, 3 => 0xfff299f32948ffffffffca000fffd6e7ffffffffc020335adc
  | 0, 4 => 0x180d660006b3077b5fdffe0101ded7f0cd0263ffc175ffe010
  | 0, 5 => 0xef0040003fde3bc010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x21f18faa832837e39c1341040f50fd04dc410155997440e31f
  | 0, 1 => 0xdfee7d2a832e2efe6bfff3fe5de0e70554cd15101940c8efbf
  | 0, 2 => 0x55665008800037db9f4a80ca09b8c606fc73837c39c1361040
  | 0, 3 => 0xfffab1b23948ffff9c1bc1040fffd6e6fc7bf3ffe081371adc
  | 0, 4 => 0x9a0c600002a737e3df9bf1040dfef7f0882263fff9f5bed040
  | 0, 5 => 0x2ab0000001f7fbfd040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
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
  | 4 => 18
  | 5 => 24
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfebc5b5afb05017df9b6b0d5f641d15cd2d3790cd2ab0c0fcf5e9993cf362c96aa5819bba9c239d275bd0f81710ab87c5563682132a1172d1fda03a71c65242e1356ad7800694699
  | 5, 0 => 0xba7d3909b6423f83a5e2e6eba22b8d0ea0dd3c669d685ced93ccd0c79057f14e8f028b4c8b8dabd38a0f6f677c2c6c4579d197a078b78ccc765cb8276b233b5767ae5bde616d54f3591584923f9a6a39187225b61831440d17cb1ca5130778c3
  | 6, 0 => 0xbef1a836ba2e0454a5e2e6eb67d0cec22352f7d61fde185d1249c6e80ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc01000001420000018400000108000000000001882000013040102621003100a20062004401013108020062100214c420020988400123108018860100244c4200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1094200701cc02900310820
  | 5, 0 => 0x82d8c7bd6b7396b6adab5ad6c5b16a
  | 6, 0 => 0x18c6318c6318c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333333300000000, 29, 61)] (by decide +kernel) (by decide +kernel) low_29

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (7, 3), (35, 3), (4, 12), (5, 21), (6, 14), (6, 38), (7, 23), (13, 9), (15, 11), (43, 11), (13, 12), (15, 14), (20, 16), (22, 18), (20, 21), (20, 28), (29, 21), (22, 23), (22, 30), (22, 54), (31, 23), (29, 25), (31, 27), (29, 28), (29, 61), (31, 30), (31, 63), (36, 32), (35, 33), (37, 33), (35, 34), (35, 51), (36, 38), (36, 44), (37, 53), (39, 38), (39, 55), (43, 41), (45, 41), (43, 42), (43, 59), (45, 44), (45, 61), (47, 46), (47, 63), (52, 48), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [4, 5, 6, 7, 35, 4, 5, 6, 6, 7, 13, 15, 43, 13, 15, 20, 22, 20, 20, 29, 22, 22, 22, 31, 29, 31, 29, 29, 31, 31, 36, 35, 37, 35, 35, 36, 36, 37, 39, 39, 43, 45, 43, 43, 45, 45, 47, 47, 52, 52, 52, 52]
def r2sG : List Nat := [0, 1, 2, 3, 3, 12, 21, 14, 38, 23, 9, 11, 11, 12, 14, 16, 18, 21, 28, 21, 23, 30, 54, 23, 25, 27, 28, 61, 30, 63, 32, 33, 33, 34, 51, 38, 44, 53, 38, 55, 41, 41, 42, 59, 44, 61, 46, 63, 48, 53, 54, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 173
  | 6 => 1927
  | 7 => 2423
  | 8 => 519
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbbcdc2c64adb97470b03db74
  | 5, 0 => 0x6100b81b60b249885f0115c95df7f03f5dac36bd5d2031865bb16f155b2eccad59df37c551bce1394e4709a3472cd8cf46fcb34c46ac16b3459c730c440450df43fbf51a43e09bec42ef99ba42e6bec83f83f7c63ee1b2493a56e58e39bc0ca13863c6f834a1d3bc338a9285326bbd7a31e1e0f830837fa32ef185222ebeb76c2dbd76f92d66826a2cdebd512c2fd4fb2afcc43028253b1427818dc72705d64f26f16574248f3bad23b62f9b201f0fc11dd47aea1c1b2d7a1b515ce21a077bf217cf479117bb364112f31853123f0e75108747290f1a202d0e6f4dd00cb7af950c140d640be1b3b70bd185f20ae91c770901bb10084918ff0817a0f706c7365b
  | 5, 1 => 0xc7daa337bf8a81debf87192ebe040037bda2a367bcee5eb3bbd458d5bbbf99cbba46b6d7b99eb7ffb915f6f3b7bad9f3b3f7471ab194c22fb075a14dadf46acdabe45bf8aa3d73dfa952b6f1a798be06a68d770aa5f9e9d1a5011d64a4e4edaca43eee49a2bdcc73a098e99aa08a055ba03ee4a19e89f2769dba88cf9b4801e099f895939968ef42986b777b96a08b3c96474c9795a6fc06957d4c65932a0c2791674d0089303c808797be7b85c010487eb96e1c7e1ac7b87b5365da77c0c6b576a3be9575f92b53759353dd72f79aae72f350d56dfac0206de6a65a6d025a8d6c41d3e26b0b907369c796ce67c1023366ef03fa66d2fb3b638d113c6123fb0a
  | 5, 2 => 0xfbb314e6fb97559efa892a5bfa009838f97599a0f9267d3df76d14fdf70c836ef62109aef5f3c191f4e0bf33f4372a75f3cf984ff1a10810f1810f8ef1175511f0b89d84f0ac9e02f044a8eceeab5bd6ee83ca36ecd5c4bbec7ce5b3ebbc17cbe97e1c47e66532dde5d1a5a4e4c420a2e416aa1ce171f44ddfd8a322de61ae49dd156133db88e5cddb7a7b41d9ecd943d844cee9d843334ed5eb1d57d56c802ad4ab8b88d4180f00d1067b96cec247aacc2ec46f
  | 6, 0 => 0x92ab9d708dcf0a508d45fa208811ef40872a4550833a7bb082b55d7082a1dbb08265c8d080a3e6d07cf847e07c9039907acb04d076aee61074157cb073c0d49071bcfcd06a037c5068ac90206071a8105b3731805849337057134b0055eb9d5054e9db3054c2c58052da8c80524aa2c04e4526b04be5c2c04a7639804997954047fcb140451af040441714203e8417903dc851903d88c7403d6d76103af884c03ac8c3d0397b9a6037d3d780369f8730360c75a03601f3a0329e5fe0314456602798c1a021b1f7b021246c7020c753601e3d0ac01b60b0f017bfb4c016cf94a013248aa01236b3600c78cfd008c5f53006aef2e005f36b5001af58f000c9b44
  | 6, 1 => 0x1045723c0fd49d440f86f3620f5852160f4ea3980f47b66e0f343e280ec214200eb96c840ea10fd80e8beb710e54c2180e2edeaf0e27797d0e117a380dfa09a40deb341f0de1bbc50db542800db34d9d0da32ce50d9ceb350d8f26300d7e18af0d20fe830d1acc090d09c9550cf9cfce0cf951720cf0b81f0cce80a90c9da0230c75a06b0c6d2d6c0c6912fe0c32e0890c1e936e0bf71cb30bcd14d70bccdd8b0bc24eb10bc02f070b8dbacc0b733dba0b4f70da0abbe2070ab1918c0aa6e0ba0a9830310a8775170a6586410a56f84f0a532bb40a4f764b0a44f7b50a3db4730a2717aa09daa94d09cf589909a87017099701520950fac8094b9d5709364db3
  | 6, 2 => 0x17da74f31791727b1779271717585d2917446988171a142716f6eabd16e82dd016d86fab16d6d09316a561681699280016904f3f1681d507164cb2a81642f6d316103bbd1603466915df752215de9b7215cc0a7a15929f491526d4621516332714d95959140b601d13e597c613d4b9421374ab171369a0f71348bb171344de6f132da4671326ecd9131893ac12d30b2a125a9d251250b807123f0b79123931b212271dc9121704a81204e72a11f8881811f76c7211f3b8e911c6165511c2ca8e11b9703611970f05118b35df1161e45f1144a19a1140ca2510fff17f10fabdeb10f67c0110de114410d56fd910a53065108d56fb10847a1610767a4c106f5d4d
  | 6, 3 => 0x20e7c29520e3185620e3093720d7b7f020a5607b2091a82e202b6100201efaa41fe5a0601fd230b01fcbe20a1f699ed71f5aed031f232a691f1bb63a1f0956b41eec24cd1ee91e721eb46e121eb2532d1e5f36201e1dc0ab1e1608841e08e4c21de8e6291de864821d94e4e61d73bbff1d733dc41d5cdbd71d587f4e1d538c261d44b58a1ce4e87a1ce15ce41cbe552a1c9c49da1c7ee9df1c47a89d1c0f641d1bf9c17f1bd25a861b84586a1b6e9d7c1b44953e1b1503341afb64101ae4d3311a8897791a68aebc1a432ddc1a077bf219bfa79f19a19cd3199a3e9d198b6f9519754848196a9ab818d1833918a5a251189296ae187e546518426c5d17df54a8
  | 6, 4 => 0x295675ce292d13082917ba87291156ee290715b928ebeb2e28c277d028af9de728a6cdd8282fbb4e2818c6c127d2485227cd269027ad6f24279723e6279429cc2791efa12788d4ea27712a12276bc3592760319a275207ed274cf7f227492769270a56a826ff6e5d26eb92f726dcc3602664fa922607929a25fe2e6a25bf79bc25aaacfd256e61e7255ee663255c6f8e255c355b250fadeb250a0da72504dc4124a4f105249b79c9248a74d72445ca24241d366323f0c48a23af042823a762a6236c592b235a2dbe2356c7972323dc05230e980d22ed29aa22d4d29022bbd83822aad837228932ab223cdded222b743321ff215f21e67e7321b3253721a7c32c
  | 6, 5 => 0x3206e4bc31f134d631e978d131ccb01f31c69fa531b2869231ad60fd30d535bf30d3708a309d0a63307e4587307cd31a304725f53030855a3007566a2fd7c9e22fd5cce62f4e5dbd2f423fad2f19cddd2ef458bf2ee4c7792ed593102ece18e22e9f17e82e68368c2e52968b2e5295f42e3266d12e04ac692dff9ddf2dcfcfe92db79ca42daef09c2d6c97d52d0454122cab49d82ca7cc942ca0b2e22c9ef41c2c7e638e2c6fe6122c1d0b3d2bedc5d12bd90b592bc272002b95dbd02b8d2dbe2b6a58a12b4aebd22b2cbe0a2afe2d3b2af018d62ab3a7852aa5d5152aa1479e2aa1318f2a93d3602a5cb8c42a081f1b29ea030729c67d14298c2afd2963792f
  | 6, 6 => 0x38bcf2ea38a4bd1a385f4f11383ef5c9383a77d1380d46183800e58537ec5b7937a7638c3794f5c9373794e736d19d7636877c8a3686cf113680ad99367e4ef7367e2f0636499911363f4a6c363e103d362447b53605cedd35f6102c35e9193f35d4876335d0dcc435c462da358348433574f5a6355955733543c16a352f74943529d0773504537134f6604934ed6245349dfaa83484ff08348314b53463882a341b41333417c3ef33b0f4e3337497d7336a48d5335dbd2c3359ead33347b365333c467d333661063333a868331050f9330bd1fa330b21583301f2df3284005e327ae4c0327a995032533af432530d6132523d8e324bab713225f99e3213d698
  | 6, 7 => 0x408e166f4085b63b406de3cf405ee0cb4044b4b0401e3db7400292d73fdd15683fbf8a8c3f9ddfc43f83c2aa3f5c52d43f2786f23f1c25c83f1b6c4a3f08c9923f010f6f3ebad7013eb5bbdb3eb0fa1d3ea87f1b3ea78a7f3ea34f7a3e9a4cb73e74c7453e67f8823e51326e3e3f8dae3e12c7723dcd63a63d9200893d6089e83d5ecdc73d2674473d01d3cb3ce6ebf93cdf91e53cd64ceb3cc308223cc096733caf2bfb3c7f1ab33c6a22e83c2882643c2404613c151c9b3c113b843b6b2d463b6062563b5c06d43af157ad3aead5a73ad916173a94d3043a7e649b3a55aaa63a47276639fb5db839e98aa9394fcac639385a32390ef05b38f94e0138c2cc77
  | 6, 8 => 0x480a8d3947e7a2b847c3ae2e47a969a647a701874784604f472f7da24726beb747245e674706540646f3b9c146bd539a469bffa3469286c64688cade468303c9464c141e461ce54a460cb9b245fc619445dc9cc345aef5db45a6371f45642ebe4562a81b45187c364507efa744e971ed44e2737744d0300744bc3b8744b5f23c44aedc3144ae42c5447a84db44644e4d4459c9ea4451e4b5444f4139441fbf624407b5d143c241b543bde4a643a5743a438513f6435428c142de601342d9c05342cfc3094296051a428432cf427ac3504260c5bb421efd3341e7a1b541d7788e41a88d3b418b0336417a81cf4173263f41387048411fe89240c948fd409f45b2
  | 6, 9 => 0x4f9c7f014f9acbfd4f9a737c4f8270bd4f7c8e574f5b86f14f3869254f33a5894f16f8e24ef480294ef442cc4ec9cc164e52cdad4e4f4fa34e3e364d4e334f7e4ddfd0754ddc90964dacf1f34da861dd4da15fee4d9924194d59eb7b4d461be34d0be7164cf21de54cdd7d694ca59c884c8cac174c3fd8204c2f60cd4c03c0374beca8dd4bdf236a4bdda1724bcf77c24bce48e34b6882954b51722d4b3239104af740144af536754accd0644a993d914a930f0f4a0b7e904a05fc754a0026a449f1bf6949eef86349e3e27349b288a04992eb7a497e06634972e728493bf4dc4931c4c848ea792a48e4b99d48abebed48a45b45488fdfed487e617148408b75
  | 6, 10 => 0x58c4611658878f925803963e57ec899257c70ba957b0af5257940670575ec5e457465c3b573c21e6572ae976570a6ad756cb7e4c56c687de568d2d9a5638febf56011f75560053ca55f2840455e3a3fc55c0393055a4e65e55a4e48255853e24557c9c0b556ce1b65511574954d5970054b2692054b154c5547bde7154703f9a546f0da5545fc3a0542a3bbc53d6a94a53a2bb5b534f1ac5533d865d531098e052d9cad4529e8228523a47535238886252378dbf521c25545214e84051f9fb6a51f92fcd51f2b93451b2443951a2f14a5179239050cbfb8d508cbf0e5076ed745073df6e50685e29506210e7502e593650257cdf4fd2f5234fad78d64faa861b
  | 6, 11 => 0x60e3bfd560de92b460ae963b607a660c606dc52260645bd160508a87602bb2d360043b0a5fc62c505fb4db715fafec8b5f9163d35f4cc50d5f3da1515f3c4d2a5ef0c1ed5eda9b055ecc03995eb029245ea509e95e71f8f65e6e179d5e0201c65e0050ce5dd275755da0877d5d92a20b5d78b3585d43ac935d19c5795cfeddbf5cf0d7205cb4d9595cb200885cb1fe155c8d843e5c7b9a615c5e1ef85c214c205c096dd15c0439a35b3dd7375b069b405a80903b5a7a6a0c5a6650985a52b9025a3b12535a3605d15a0e12e559f5249059efac0559df37c559dca8c759a7851a599660765986a995597a57ca5973c87a5956b6015947a0975911243358f46476
  | 6, 12 => 0x69a130666991e66169311f1d6929058e69115c1668e2174868c8310468b35b72687917c4683195c6680de50a680d09eb67fee24267f4e96a67d59b0167b8600567b82cc0679e260267499d376724d2cc66e4d5c766b36e7e667b89e26653a89c66427f57661467a165de5ea665bee1cf6593fb34657144ad6569d74465607bf7655cc542650a512a64dca8dc64b672b16493b3bf648d80af6461c1e563f8b1cb63f07e2a63eb977263c7301b63bbf81163ae613c63640712632c349262e9d4ee62811a7762783ea4625aa881623ef7ee620428b561f37b6561d3c4c6619b4dce61919f50617fab076171fae16157415d6120a4e461190f4560fe64b060eee341
  | 6, 13 => 0x73706ce473687264736314f37359bb707355148072f3ad0c72ae08b57283d8ef726e0668726b295d726a57de722bbca971e6fc1a71e420d671e07b35717c149f711e9ae9711aed517116f0de70c44dfb706a956b70378ef6700e3ae16fdfe76c6fd7e09e6fd703756fcee2026fae46c06f6d35146f42a16d6f0ecb886f0e1d5d6efc35346ee241d66e92794f6e820e8b6e6eac486e619e266e3cbd376e15d1006dee4efd6dd41dd46d9b8b716d99e3766d6491036ce8a1bf6cc557516cb209826bdd96406bd746ec6b3ae2d26ad707436ac983f36ab50f936a8266ca6a801e876a72f2d06a720c3d6a326d2b6a0153b269fbc9a369f41d8d69e4659d69dc6b14
  | 6, 14 => 0x7dce54647dade1407d8764d97d5f6e387d384bf87cf92a927ceaedb07cea82c67cd063437cb131b67caf1f007c2cfebf7c21bccd7c12f7dd7c11c9137c07dde27bb22ffc7b9971867b8a00b17b5b0bff7b5681dd7b40b9687a86d4e97a5bc2797a3d60c27a32125679f8db6e79e623e079d12a5879c3405279bfa37079a2b21d799b46fc7995af1c796c4bf67933afc279221f7d78b7469f78aca76e78956bf5788e9244786f2dc1785d8573783445567820fc0e77c003af779351697747d7f9772af96b76cd708f7637f2a276360b0a7582ad48757b91ee75511890754b75e275300ff775110510747a456a746e6feb745170c374297a2b742200dd7397e238
  | 6, 15 => 0x873ccfb1872513228724941886f1e07386d5ccc6868e1944866d1d3b86408286860c086c85b2a1f2859ab80e854e1d108512dbac850726908505e92a84d4b10484bd95088485fe988449b86c83ccbc2e83934f2b8388a5b58367dfe0834c2f4d833bb76a831e5a5a8305193682eca43382d5423a8284acc9826284d5823172d881fb3b2c81f6cc44817f4afb816e628981424bbc813734568120faa280fe47ff80ab324480a7c6db8089aeaf8087c5308073565a805bdbbd8054b8a7800ad70f7ffa985c7fda4eaa7fb241487f6c4ebc7f6497fa7ef3c48f7eed42a27ee8ab957ecc9a627e7ef1187e7c6a067e143a097e0fe5857df32d4b7def16457de69f85
  | 6, 16 => 0x8ee932258ed17bd68ec5a6ac8eacc70c8e9ae5ac8e8f081c8e54423e8e54373c8e1fb3d08d3ea8b88d0f57bc8ce1a1a98cac943f8c771deb8c624b988c5ef5728c3cb53e8bd505418bcfe0cf8bc028df8b7dcf798b79c7628b5c943c8b392fdd8b047cde8af32bff8af19cfc8aef2f8c8ad598d68ab797c68a8c3d068a76bb528a7619e08a5041d08a3672408a34f76c8a1c45d689feb87389fd17fc89dd8aa289ac682b89a16a33898984eb897c50e5897a909f897892908971a01e891e122788f5685a88e7484a88c9cac988c7f88188a1fead88931dff88824624886ab7fd882c14f7882b946787e66eab87e0a9a487cbd31887b9eaef879b0bd68755af51
  | 6, 17 => 0x97ca555d97c754f397c16bca97bbeef69758efb1971d712996b0156196875dae9669571796053d6d95e4238e95d9e99c95c5217f95c0b75895ab193295879566957b0e0f9562efe795521fb2951fa5b2951986309515851994b018d3949a2bab948d967c947f766c947b8c7a9438963f9436e1fb941c8b9a93febd2393b7685293b14d8f939623049394a0e8937af0cb9363b98e93448aa49309375f9308ca2792f6b09392e4c51792d53e0892a927389299cf789263235a92619012923c2777915f218091440b279143ebd4910c63ad90d6deec90a827d2909b15d0906e3c9190235712900724428fe1e68e8f8f45ea8f8bdc5a8f85af878f508dfb8f2eceb8
  | 6, 18 => 0xa0f24ba0a0e7ceffa0d5e674a0a46a6ba05ab45aa03bbf519fdbda769fd9ac6a9fa6aa7c9fa53e759f671a2d9f374c4e9efe38419ebc5f909eb3743c9ea165819e6a2a5c9e69a7589e5b2cb99e2a27cc9e1ecfad9de098dc9dc417da9d7534c89d70b2ea9d6407ef9d5f2b019d32451f9cdd57e49cbef3df9caac1ff9c87d2129c81bc349c5ceb779c1e5c589c1a15d69be37dac9bcdb1869ba8e5f99b9bfb7c9b9687a79b6d1b9b9b047db99aeae8269accdacf9abdcc269ab481ff9a2cf7559a2379f899d7772899c114d8999bc6f1998eff4f99494fbe99126e6298cf80bb98a2e19198789285986dda2b986a0d909859287298572fc698125c209806ef04
  | 6, 19 => 0xa8205880a7ed6f8ea7dc414da7cf13d7a7c27a8ba79123cfa76cccd2a734e817a71bde7fa71892b8a6ce5552a6ce3c37a683fe8fa67bea80a5ec9823a5dd8462a5c52577a5a05f52a5819662a558bf9da555d8dba529dbe8a524746ea51cc68ca4f15f3ca4edb26fa4e102aba4b2004da4a26d39a47d430ba4647bb4a460700ba44d4f3fa43c2b85a40f34aea3fa029ca3f7c96da3e92749a3cce2d2a3b9da0ba3b7a139a39fab44a34fd1cea347c8c1a336298da31fed0da3109ca7a2ff1743a2e1d9d6a2d109faa2a0372fa276c6ada26e6479a264f9e9a22daca5a2185d21a203d315a1f0748ea1ed84caa19ceeb0a188a8b3a1776605a1377be1a1020390
  | 6, 20 => 0xafdeb335afc9797eafc5c62fafbb5122aef9eb13aef9790faee54ddcaecde9b2ae4fac10ae4ae784ae3adea3ae274b63ae21582fae18a156ade53914ade1babfadb0c883ad8a8c20ad8897e9ad79fadfad351cd2acd3d68daccd603eacc93509acacb317ac81b064ac59af4cac52c511ac2b7f37ac146625ac08266babf2ec2cabe1d143abd4730faba27ad2ab5e546dab37602eaaa574f9aaa3bbc3aa7ed77daa6ee141aa4ba25eaa102e8aa9e23b94a9dbbaafa9d70228a9b30168a973ca70a9675b96a95fbc93a94d8750a94a4e01a92d66d3a92be80da8d3fa4ba8cda3b5a8a1e6fda88c3ee1a87d74f6a8779b7ca872081aa86bf134a828d354a827425c
  | 6, 21 => 0xb931d9c7b924dedbb8d1ed15b89ac65eb86e95d4b8646037b84da84ab8336b67b8259a75b813fc97b81072bfb8102ffcb808edceb7ed1e1cb7dd5ef0b792a617b78c5ce1b74d4ce2b73c469db727e017b6b90877b6a531b9b63379e2b5a702cab59b51c9b58cd71bb571e646b5455a49b52aef44b527f2a9b5267e52b5165039b4b878abb4874e45b470980bb40a363cb3f16d26b3ef3f6bb3d0ece6b3995386b3845d80b33476dbb33424e5b3218e6cb2f9edc5b2eaad10b2a75789b27b6074b27b203fb26e535bb26467e0b242d147b22204d5b214a811b1ebc14db154bdeeb124d160b11dcba2b113e40eb0ffd447b06e2521b03e1758b02fe3b1b0254521
  | 6, 22 => 0xc2acfe0dc2aa9590c29ead11c2947403c24ec899c231b1bac2096fc3c1ff82ffc193a6e9c1859d25c1749f08c1443016c0c50a43c0aa8ba0c0a67ae5c08491ccc0456a9ac0454128c036effbc017198cbff65c40bfd87c39bfd5de84bfb9dd08bfa10402bfa0416fbf7fced6bf666da2bef5053abed47392be992ecdbe868541be82db32be41e42cbe2315a5be138e96bdffc676bdd5c701bdbad0b6bdba32f7bd858378bd0e1b26bcf80b4bbcf14270bce43c08bcb5f9c4bcb5ee88bcb551a4bc9eef93bc5d60ffbc4c1ab8bc371945bbdf19c3bb251300bb094ae1bace1e71bac90f2dba61c343ba5aa46bba04a7adba02015cb9eb179ab99292ccb9468cb4
  | 6, 23 => 0xca759cdcca7492f5ca706426ca5f1347ca345165c9b3c946c9a87aeac984d2dbc9415cb2c91e7a09c8f8d95dc8d68dc9c8afb2fdc8a9ff79c8a94395c8897092c87cad4bc82e19a3c82b19c7c8167240c7b53883c7a53f05c79f0910c77eee0ac7755d16c752398dc743236cc72cbe6bc725d237c723a8a8c7084ebcc703f850c6fc41c3c6655b7ec664fc95c659ef12c5f2d28dc5efdecec5e77f1bc5e4488fc5d5c5dec5be554ac5b0d316c5981038c5554ed3c536e621c52ac811c527379cc493d4dbc44d7d6dc41dd406c3da8eebc3ca3d67c3a85e1ec38b7d1cc3882efbc3873d1dc37b9bd8c34137aac33637b6c3248b03c305a581c2fefaffc2e2eb44
  | 6, 24 => 0xd26297dbd261f54dd25b2154d21dec37d1cf0aa2d1bed637d1af4a74d1821633d172f2a4d13c4e56d12fc961d125c1b8d10c0f85d0d35e0bd09b14abd0682c76d0654d0ad05735c1d02b6f52d017637fd00c1f52cff0dcf8cf9efaf3cf55be21cf36ca6ecf25d8b5cf0bf9bbcec1f621cebb2c51cea4f84bcea00d7fce95cf48ce64b885cdd66c68cdbff9e9cdbbce3fcdb5173bcda34a77cd997d95cd57a29bcd347441cd2cb4f0cc6f5775cc6e58cbcc566f8acc3bd726cc2be02acc1b0ff5cbde42b4cbdd44b4cbb893b3cb9210bdcb6eb8f9cb4742dccb30c047cb2caacccb294a92cb17fcf8cafa4257caf1d239cad5eaa9cab22979caa40907ca98c28a
  | 6, 25 => 0xdb888fe5db7868cbdb6395afdb5c62ccdb5229bedb4cb722db4b1148db312576db07e89fdaf0780bda9e7aa0da82ca4eda720627da383ba1da32e422da239e6ad9de078ed9d04d05d9aaca19d9a66d0ad95330bcd8e6f50dd8be031fd8a9f0ebd836fecbd8078597d7e6c4fcd7d272a9d783815cd726cf3ed720f8acd72021d1d70d42d4d6e0cb60d6a6c1c9d687ce16d66e3e9fd60acd44d5cd3068d5acb028d581c8ddd5778d5bd56912bcd545b342d50f0c35d50c0e74d502b9f3d4bc72a5d491077fd4644f53d42f64bed3fbdd39d3f6d853d3f250b1d3be84d4d3b8a802d39bd785d38b0750d35e2767d35d9348d34bc7d9d2fccea6d29ec460d297b45f
  | 6, 26 => 0xe51df21ae51c8c33e4f03ba6e4dccb30e4ae2957e4921c69e489d058e487e0e2e45f32f6e3d71b0ce3a08676e37a3d99e3293d9ee31baf7ee2fe2a07e2fa6eade2f46f7ae2daf257e2d340e4e2864ee2e26630a5e23fc821e217e931e1f2c1a9e1dc7b7be1d241a2e1aac905e171ca70e151321ee11ac174e118cb30e0b558c8e0b036d4e0877e5be05cbecbe05b6d53e054a0c7e04f6a3edfe45ac9dfcf95f8dfcae54bdf9693f8df93098adf3a5626df247d40deff63e5de94fcc8de72c769de12dc87dddc223addd581badda556b6dcf2c892dcb9649cdc715342dc6b8c2ddc5c1c30dc4644dcdc28ccfedc25dba5dbf2177cdbf1c7cddba2d640db977e3f
  | 6, 27 => 0xed06c1c9eceaf435ecb48e0eecb1adebec9c2465ec80b1a0ec6ff30dec603301ec5aebc2ec3ad689ec1e20b2ebfc91f6ebeb02a1eb56e79feb556a1aeb1d8e30eaff5329eaded2e9ea99dd29ea6c3043ea6466d5ea63252aea58708dea56d83eea5557d8ea484c04ea450f7dea40328fea280252ea175907ea11722fe9e6c783e9977a78e961877fe9190b1ce90b3c2be8fdfbbce8cd0f8fe8ae5bf5e89668b4e88af6b4e823a88be7f03deae7a7c8f5e794ba9ce7772d12e75a3fc2e74fc394e74c990fe749c85ce712a963e7068b53e6cbf4a3e6b6a718e67c7d83e65dcb42e64a994be61ea7a8e5a013d1e5850765e56384dfe55d9213e55055a7e54c3317
  | 6, 28 => 0xf5091498f4f5b51af4ec81eaf4c8b6b9f4b1393ef4a8f049f4a3b4a2f48d917cf456a001f414de57f3f04738f3dfea68f3bdfe86f3aacde4f393c881f36858b3f3613bbcf344ff48f30184faf2febfe6f2e76623f2aa959bf29d61bdf29a88ecf28f4d92f26422c5f216ce32f209d484f1ecc207f1954d76f109580ff0f66ff4f0eb50b9f0bf9c45f0af3669f04ed8fcf0413717eff76118efe632d7efddacf4efd03236efca198eefb22faaefa8812cefa703a7ef9e43ccef7540d7ef378617ef294550ef088df5eef9ac97eeeae929eedcecdaeec882ffeeb193b9ee683d06ee5bee0fee4b1ab7edff8f3fedec1ea2ed8d1927ed7c8ed4ed63a6e9ed544620
  | 6, 29 => 0xff3db98aff1607f3ff038e36fee322fffed99bbbfe9be3d6fe96ee08fe60aed9fe4e5997fdfd04ecfdf66d6efdeec27afdaefc54fda2b7ccfda0e869fd513e2bfd49224afd287a64fd0d5b30fd0ce8b8fcb14714fc55d93efc539f13fc48bce7fc44cc24fc38ae14fc0ea764fbf027dffbd96539fb73d67ffb6e103bfaf4b4d5faba10cbfab503d2fab15c18fa78e1a2f9973a58f98c7c0af9393ff2f914bcf6f911c03bf8fcbbeef8d813bff8501357f82e089df805289ff7b9c4f9f7b871a3f73b0aabf6f91945f6e568f1f6a77d72f64ce435f64971fef606cc12f6045e65f5f38fd0f5e25995f5dedc51f5aeb4b4f5a4c7c8f59d63d5f524d58ef51ea476
  | 6, 30 => 0xffff6df9fff58caaffd50802ff8a934eff7b3cefff7a6ec5ff497bc8
  | 7, 0 => 0x6b474760670b57b066cb908064d3412063719b70636007b0631ce37062c153d0620bd3c060532f905ff9a5405eac08505de5f9d05dba0bf05d92bc005b8ad5a05b2eac505ab6a77059027480583d11105406a460533fba60529ce7f0524aa2c052307b405197825050cdc2204d7638104d064d104cdd4b004cd92c704acdd0d049fa28c047b87d1046f3483043d33b9042b32e204196d86040313b203f53a5403e8417903a7a7ad0351243e02f4f09f02d338cd02ba592d0249c9fd023fab9401e5125701e034aa01cc122e019b811a015f4010012d7bd2012ae19900bec912009978f5008ac9390084b00c0069d0220048bc1c00400e470024707000161144
  | 7, 1 => 0xd37803a0d215dfe0d1b61d20d1a20270d17b2ad0d16ec7b0d15cbd90cb35cdb0cb2e1170ca3f3010c7515ce0c6465da0c405c2c0c3025590c2d1daa0c2a1a3b0c1b94cd0c1469450c0fe2340bbc79f50bb355150b8dbacc0b56d81a0b54f62b0b1e92010ab0e2e70a87f8750a668a080a3a77c00a02080a09d0162a0993718c098a34cd097f4255097a53e009691cef095537f909533ef809426d5e09313f1d093090f108dacad908c04d1d0895d519088761bb0875ae100849753608359101082b9e3d082a1dbb081c4a8007e60fd707ce1bcb07c6446507a1618d076efd8f074a9e190749dc200702e30306ffc3e206e0c14b06d1977a06b6b95906b64ee7
  | 7, 2 => 0x1383ce7913602ce51357233a1344de6f1332ca01131968a6131952a212d4145e129b11251227f09d1204e72a11e861ff11c9fc59119a20571183b7ed1182c6e9117433031168de381158bc8d1132ab2e110084d010faeb3210f5763010f31c5810ef39b010c52f5410bb35d610ac4a0710ab151e109959ad107eac71107932a4103915951005cc740fe5a56b0fe3bfab0fb19ba80fa5885c0f62df150f5e8c8c0f47b66e0f33aab50f156b9a0f0cec6a0ef87a470eeac9300ee047db0ed4fd100ec214200e905b7d0e8ac5720e6c73120e66817f0e5d667f0e418ed50e2d6bf20e2aa9e30def61370dd6cf3b0dd10bb00dd0f89d0db9ad4e0daec8f30d7862cc
  | 7, 3 => 0x1a728d071a28899f19dee4d419ba77fe19988184198140021979c0cd196c97d41959aaec195878141954cdfe1929eff61927cfa0191d969219132ffb1907eea119051c8118ff269618e3923218b26e2218a1f77718a064fc18917f94185ae160182c9816181b6ec818055b8e17da74f317a447ba179f5fdc178afc10176407bb1747ce40173b2ce5170706f516ed244d16e3f63b16a0d74d165bdebe16541029164203861620269715ef008615c55c5415aa80d1159dc5ad15907a511586e4e015723108152b3c711524e2921515e261150a5ed514bee2c514ac3834149a4ea11491555914572b63144ddb3d13eb7d2513d4b94213ac2e7a139e8f96139c18fa
  | 7, 4 => 0x20dc7ec920d9601d20cb0c8a20b14afe2047652620319d791fde5fbe1fd910571fd8901f1f4574cb1f3a7b921f17b8671f0fd3db1f0de0541edc361d1ed2190f1ebc9cbe1e6e87f31e3d10741e282b9f1e1dc0ab1e0058df1df4cffb1df26fde1de93ccb1de8e6291dd645d51dbedfe91d8fd6fd1d815c911d7fe65b1d64beba1d3625b71d0c61251cf060ab1ced661d1c9476741c8242da1c7bfee11c6ef0421c47a89d1c37ab3d1c166f5f1c12e40c1c0dc0af1bf318101be8573c1bb5a1481bb028501ba123781b8f4bc21b5aa7ce1b50f3c41b2f1de41b23c71b1b13bb7c1af080381ae6d1ba1ae554351ac71a951aba23451a939d131a7cb64b1a76b50e
  | 7, 5 => 0x2726dd47270591c126e2372a26e154de26dbc0be26b4e9aa268adf4e262615ab2613f5a225fd7cc625ea529125ce8def25cb7c6e25c5d19325ab556525a95f12259da416256b3856256a2da72565128125613c15255eaa50253544ac252ce7802526457125044d2724efddb62485e17f247870ae246a0b8a23efb98523da46b823c9233623c4c63823aa133923450ca4233bab0922e9b86822d543ba22c0922a22afc1f522a39c5a228741b922804cc5227475ac2269a2fb222eb6b521ea349621d2836121cfe53d2195a69b21701c68216845b42153d05a213fe88e213b8299212acd6b211ae7c3210d10c320f9197320f3c54720e577d620e3556c20dc8f2f
  | 7, 6 => 0x2e90eb9c2e68368c2e65c3952e2cb24b2e1d68462e0d38922e0ca3eb2dcf806a2dc3a2552dbf2a542d7eac952d528c3d2d4ca52a2cd9d1a82cd48a3e2cbfb75d2ca651be2ca409f32c93efd32c79f1012c6bcc602c0efdf22bf2514b2be9b75c2b4a3e132b411ce62b32ee6b2b32a9b92b1ceac42b0c54332af61e482ad2a9b42ad101ba2aafe6892a7ffae22a7f6c962a71985b2a62b2842a5705532a4e745f2a20277c29e3585e29d53e9629c95011297cc0d42961a883292d13082920d6ee290c466228ebeb2e28e13c0c28e07b2128de513b28ca225b28a4ec5d289f0ccc289b6973284a95c827f773d827c003a927af0de9279dd7492791efa12773e486
  | 7, 7 => 0x3510827f350b331834eea3f034de448634aeaf2434ae4d7b34a0ce423497d1de345c489934481f543403b3df33f8b6f933e5c34033e033d933bf6f8233b0f4e3339b148f339a4d6d33945ad2338b1457334de1f8333fecef32dfc4cc32dfb21b32b9d01932b1144132ac52b43296e17b326b447732612e5c3240f915322dd4a832008a2931ecafb231e18fb631ca880231701ec5314b3006311cb02b31177c4e311656bb30e763cc30dd2abe30da716d30c4a26f30c2e3c530c16e8330b6d8d5309d0a63308cca8f3074800e306caa7b303adb3b302f8f99302c87ea3022a2f92fd90f922f775b232f6289282f1f05442f16dd022ed106232ea15e5e2e9f17e8
  | 7, 8 => 0x3cc6e37d3ca2ddd73c7bdb083c7923253c37b4823c33c6be3c2865463c2404613c1c51473c0869fc3bf742e43bed95723bc75aa43bc2caa43b5bc3b43b356e2e3b22fa393b0ed6ec3b0bddbf3ada7dae3acc03f53aa0418d3a810fb93a7c283e3a5f0a413a46f6ad3a39bf7f3a2919be3a0064ae39f7320a39e7f7b739df6066399d2fed399c2e4b394fcac639385a323935d5823912ba4038f9f1d038f9c94538f267cf38e99df938ab9cc13899b8e1386152623837a200380acf4537f131a537c82cde37c41bdf3765534836f1a5a336c90eb036a23f2936817d7636727dff362670f83622fc1e35e7bfcb35ddd689359ae37e3583222d358231293532e67c
  | 7, 9 => 0x43ebd26343e3fd0e43a5743a438447834340b35a42fc4e1d42f9159c42e4851042cfc30942cf888942b870d042af24ac42ad945642a5c7fd429fbbee429bb670427ec7eb426dd934424c735b423f8f0e423d3c4e423bfb504226eed8421efd334208476141f1da1e41e6977c41d7788e41c5f7d741814761417604ab4103ace240f552d240eb971d40e06b1a40d7019140d54bdf4082b19b403e76f4403aa2ec3fd81e2b3fbcee743faa646c3fa3bb1c3f96f1e83f7152583ee60e733ea34f7a3e9d0e5c3e8c6d673e7b80153e4480d63e435d163e2424c43e12c7723e066e433ddba7eb3dd895033dc651123dbf183e3d7b3eea3d3c97f43cfa499c3cf600ea
  | 7, 10 => 0x494735504935d6a04926b5104922e3404910e1cf4904ab3748f220d54887d50148699d504861424c485d290d483be767483280b84808953047ef23c547c0936847b40c5947aab26147a969a647a0981e47989971478d5981477c9f43474c113d473dc5d8473a6d924713b27746ccffb346ba482546a5aa93469975ce467e11b74646e00c46427c0b463f6b2246373f9e4623f11045e42abb45dd1c1545dc9cc345d1eda145cc381745b5059c459ded53458c1b08457ce10245750b4045662134455b3336451733524512459e45075e814504ccbc44d8eb5a44b0b53e44aa6f93447f138f4479af27445383ff444e1891443d7724443c3cc7441ced8e43ed6258
  | 7, 11 => 0x5013ea855011dd494fc4320d4fb6c13c4fb213c74fae4aff4f87c10a4f85907a4f7f31fe4f5a6fd74f2954cb4f1c75a54f0a1a614ef588884e99d6554e8e6f4a4e8393474e77288f4e162c9e4e10be834da171e74d96a5834d7c1ea04d7b070d4d69c4c14d4eb5524d24cf014d0de4ae4cc3be474cc021bd4cb7f0c94ca53e9f4c9ad3b34c980e0e4c9039a14c7f88724c74d9df4c2b61184c24813e4c23c8644bf1bf454bef9b8c4be975c64be15cf54bc432324bafb81c4b9e16244b551edf4af0969b4ad910d74ab453ea4a9fd4d04a993d914a690cf74a65093d4a547c6b4a4cbebc4a06e32449da573b49c649e849c53bd349b921ee499f41ff49486086
  | 7, 12 => 0x56f51c3656d76f9056d3c25556cabbf056ca673256713ef956590b95561db9de560989cd560053ca55f7ea8955eaa36555e0a8aa559b09525580b5de557334945542d75a5531653155285395550f9dbf550188d354fedf2f54f2807b54bb755d54b215105494c65c548cc5b55483747a547d82545454d190542a9fec542a3bbc5427e8245423306253c3388e539fb7ea5385f47e537ad372535d66b753564785534c3a7b531098e052fe543752f219fd52dfc423529e822852084b2c5200f47051d5009851ccfdab51c4dc1351bcb617519909d8518ce16f5164663951031a8650fc017750f4e59f50ebcac650e7afa050a37433506790ef505da39b503e3f22
  | 7, 13 => 0x5e1f89135dd275755dc250ec5d97f1e35d915def5d7eff865d73bb595d6c25365d6096ec5d50a0055d0b00ad5d08d8905cff8ca15cb715065c8704475c7c04cf5c6c90535c5656585c51d0695c4850ef5c02f2fd5be7e2d45bd1ec345b8a7ede5b791fcb5b6f09f15b45a6f85b31e90d5b141d745acd5e125aca5d735ab8a9c85ab2002b5a8e3dc25a80903b5a757c235a656b815a5f46385a55be6c5a046b2659f0f96259e37c0159ddc3c659a1e079599470e75982dca9595870de594b89205945debb59166efa58fd7ae258c7185158b4e6fe58acce975874c9ef583fdb4d5830b8815813abce5801ab4a57a6207b5794d92c578a7e97572807ea5710d068
  | 7, 14 => 0x6455bf08644d152064499c7663d803d463b72ebb639d7a8163965c286376351f6342e144633e4e9d632d205c632c3492632afeaa62ef45bf62ddcc1362d394a862bc2e5c626faee762626a1b6228a1236205d88361e2833e61db876d61c51f9f61bfce04617b5421617a36ee6178d6cc611c271760d3573560b6159e607e89b7606dc522606da59b606980db603482b56031e1ba602bde88602bb2d3601407686013f455600403e25ffb7b935fe1aeb85fe0e3785fb4db715faa2c4f5fa2262d5f83829a5f6459b65f6310e05f4ae1ab5f44c29b5f1e84675f1837695f00935f5ee45f185e88f3ec5e71f8f65e6d15f35e57bbb65e4ea1875e2e8c975e2ba52c
  | 7, 15 => 0x6acfe7bd6ac5e7666ac0491a6ab50f936ab2d89f6a5a76566a161b4269ed981e69d5be7169cae70769b46fdc69658b746952765469465d2d69368570691e016969183bbd68f8c50e68e8ce27689eda76687dd01668377a7468243cbe6821e50d681a14186814c4b167fcab5667ed7c8967e9fe8b67e20fe067d44f0c67b8600567adb0e3678d779c677c5e4667729a9d6769aa1e6767de4a673a6ded6724d2cc671a23aa66f87fdc66e08ffe66d451116684cbfb667cc29c667b89e2664bccff66292635661766a565f8eb4765df9c01658d8575655c4e5a6539ae46650c780064dd91a864a72b8164a6aa8e64943412648c929864770da4645d37e66456be91
  | 7, 16 => 0x71e21fda71c5b78b71c1545771ae2790717d774a7147cec7711aed51710533a270f7e40370f7a15070d14bca70cbec1270a9d22a70a8fe5670a27f4c7098f8c17086eda070827fab707a49df704640357044bd2770322b67702a355f6fef05cc6fd024f66fc2e2136fa9bfe86fa79ee46f88ac4c6f847fa16f2bb2e66f21cbf56f0092436efc35346ec298116ebac4046eb17b956e9fdaee6e7696f56e73d1506e6dbd796e6877376e66f0826da936f06da336b66d72199c6d22410c6cf613a06cb4bf456cb455396ca5bfe46c9bff746c873f416c76c0d66c66891b6c39278a6bfc89f36ba70ca76ba0ff156b9ca6a46b6a549e6b0d71dc6af2f3f26ad963c8
  | 7, 17 => 0x795be1d7795b686a7955f1c4793a935378ecff3a78c8bc0078ba6f2e788c2ff57881ab04787b3073784a37a4783679747806e96477ee511d77ee46d777e54d0f77dad20877cfa30e7791cd22776db15b773a9c7c7732d96e77300fd376efe9c576e6e41a76bea11b76a6eed27670899e76539f5e764d3db5763e9c90760b20f2760329bf76010ff075a2edc7758c4baf75885984754e913975300ff77519570074fb6bb774f44fdf74935c15747a456a74730a657440f11774197fa673e5a4f873cf745a73ba132f739d6ef273952bdb7394462073722950736673f273596b977348088d72dc9b3e727f3775724243a37216aeb771fa016271f898b371ebea7c
  | 7, 18 => 0x804f9fa38030d1097ff196777ff0659e7fefa5537fba2eff7f9ad7a77f6227847f491f307f29a5067f2619507f0e00867f01891c7efd09c87eed42a27ec9c7b37ebec0dc7eb814087e66fa527e5eb0787e2fc5837e2a12b67e1e14b17de5e2f37dc5ab7f7d6f894a7d6e9ad67d66c07c7d4a419d7d4548fb7d384bf87d30ca3e7cea82c67cdfd3a47cbd2ffa7c9f7e7c7c9a010b7c7fc2207c1ebfe47c12b2bf7bb3936c7ba061757b98d07a7b8e05407b8055d47b28e4477b11ecbf7b103aa87adacf8f7ac3e1087ab1e8637aa33c1d7a5ac6337a451b037a1b9e8f7a1a3cad7a1859007a0d16eb79c656d379c53e6079c469a479b72440797bbf37796c4bf6
  | 7, 19 => 0x86280b638626c9b88604fe9386036e8b85940efa8591099085721f6a856958398562cae2854695808533751e8521cc8f84fccbd184de923184d2c1758488c06e84775ed3846d0fdb84616069844f74c18432b504841371a884135e9584075be383f3378c83e19bc583c636ee83bf71ac83b377ea83b31a7d83a8b9b683a5f411838cae8a8387f4038379d2b583712288836543f08363c3f6833dca22833c7e948339f19c83079e2782f798d582d329ba82d256fe82c9e5be82b7dc98828b485b826c803382625c058232e664820e3f9181a9161581975c23816d22cc8167be34813535bb80f16ac480e36afa80d3e75480d321d680b1852280ab32448073565a
  | 7, 20 => 0x8d176fd08d0ebe468cbb13f68c8d2a158c7cbb378c50b03d8c4be2508c127d8a8bece6c98be51f988bc200e88bbc70aa8baa2aad8ba351498ba2ac5f8b90331e8b6a2f168b67488a8b55b5f88b51c3df8b34a47b8b277e8b8b0ab19f8b047cde8afca5e58af32bff8aee1d448ad3bb518ab7b71d8aadc17d8a7aa7d08a7a9db88a0a542789c7447a89bc3dae89ac682b89a6aaae897313d88951f32e89460f628928487389274b77889ee77a8820d24187f0511687f02f0b87e5a18a87e29fff87c0368487bae71d87b9eaef87b698fb87b15a368794a6e6875f9cae875e584e8746a1cb8733ce5786eeafff86bb989c869610ab865fd91e865a602686489b97
  | 7, 21 => 0x964ecda7964c72dd96305e10960e384b95ef59af95dd264195dce18f95cc8b0495c7433b95c0b758957a19a9954d6df6952e7bf094ea215094e8795694e2b7a694c22cfc94abd64a94a18e2394818a60947cc7b2946f5c0e9400e2b093e29c4493d1e256938b73e2934ff48a934c359893384e8a933732b1933339f892f6b09392ee2af992c5ad5392b684689296efa99263235a92536f219234e5099228b90e91fad950918b8cb49180cfe591373bd590eb9e8f909887c390720e7e8f7647628f533e868f4dc1508f2f8aec8f215ec08ee768878ed6728c8ed4acb68ead3fb68e8f081c8e6b60fe8e64b5868e6302838e3270a98dfa8a278d9ebf6c8d7869e6
  | 7, 22 => 0x9c55416c9c26f80f9c0945a09c029e899bedbb5d9bea9eb89be58aa59bda45ea9bd7494f9b9703f59b751e6d9b6f9ad19b6c59759b65def89b49461f9b2dce579b2c44b59b27740c9ac6fcda9abfebe59ab65d149aa4422b9a8d7d6a9a8d58029a8bf7aa9a78a26b9a67f3379a56f3b59a56ee569a4707359a43ff869a3d974f9a030f409a01f5ea99fe87bf99ed80b299c3667c9996391b9976ff8e996ad0ab9967e61e9913be8699126e62990ffb6b989cabfc984429e7980f33cf9804149497e6f80697cd224897b291b397b2375997680ef1974a5a399747c8749724c77e971d87a9971329b996ed6b4b96d72ef996d01321969c8921967c8c2e96793360
  | 7, 23 => 0xa267a41fa24f97f8a22534a8a219d787a206207aa1e53f60a1c22db6a18ed7a9a12496a4a0c255dfa0be116ea0ba2447a0a58af5a0a226f3a0996b4ba093d74aa06bbb55a03a73baa0230024a010042b9facc0799f9abfdf9f9a99c99f7bf9f09f67cab99f4b06189f2debc79f210c3d9f1dec7a9ed42a8b9ed37c699ed140a09ecf60d39eab00239ea6c2f29ea165819e58602e9e5702349e4ff7719e454e899e3bb3879e31fd9a9e1171fd9e04d2e49dbc6a389daa7bcd9da523329d89fca29d8462029d6407ef9d3f16bb9d1c0c8f9d17c8749d14bd429cf729b79cf064099cd5fbe69cb659e29cb34ea99ca607d99c8ac0209c869c639c6395789c5870b1
  | 7, 24 => 0xa7ed6f8ea7c8dcf2a7b877d8a76b4f4da75d1072a743d37ca7319a93a721479da71daad5a7070867a6d7c214a6ae84b7a697cd48a6762452a673d83ea672bf8ba61fe198a61af77ea605fb8aa600dd48a5fc6fe3a5eabc38a5da4240a5cc4276a5c52577a5bca11da5bb3035a5b545e4a59a240ca54714f0a53f8738a4f8a110a4e102aba4d35194a4b7b929a4b1ae6aa4aa9c84a4a82a3ca49090eca484b49da468f3e0a42ac53aa3f6d802a3f09cc3a3e70f89a3b4a789a3aa8a42a3a09916a39c9fa5a3952544a383d1a0a3731f65a37295e4a34fd1cea32d150fa307e057a2f0f10ca2df922ca2d4e431a2ad26aea2aa8ca7a28e7069a270082aa26ac316
  | 7, 25 => 0xaf8ad50eaf891676af552038af470c66af25680daf1c4458af0603d3aef63b94aee9412baedbeef0aeacd1bbaeaa630bae7a07f8ae45eeb5ae0d7dd5adee40ccadd35f78adcd7a96ada685f3ad5c62cbad5ab393ad466984ad433354ad351cd2ad1aed5fad09eef0ad0806d3acf52806acf4fbe3accfe86cacaf7e93ac9a31b2ac8550d0ac3c988dac2a5629ac203c81ac0951baac0235e2abea86aeab9fb80bab97cbb0ab80f068ab7b52adab4606c5aaf7e2b6aa82d705aa71fa80aa4ba25eaa25f412aa1506e5aa0b2f28a9faaec3a9925c3da8fecf04a8fc3611a8d0e661a8cd6de3a8ca7341a8ca0453a84a90f6a828d354a8255610a803cea5a7f04528
  | 7, 26 => 0xb662d8edb6498d71b63f02efb62d801ab60a28a2b5f29549b5d9cc9cb5d7adb6b5c5fa0bb58348adb57ac8adb57154edb56c967bb4ae3bd5b48e9bc2b47bed3ab46a988ab45f1edeb4532efeb4122ae2b40a363cb4081b57b3f37ff8b3ecd635b3e3cae7b3ddc184b3821a32b369e4f5b3686ebfb35f22cfb3562109b34d471eb345a3a5b3124904b2e61f3db2dbde09b2c9e06ab274a0a9b26acb3eb25ca6d4b254ea37b2069b61b1e016edb1cb83f5b1b80fbab1a60c98b177d426b14516fdb0ff93c3b0e9a2f8b0e0351cb0e031c3b094df54b08e6291b0772feeb05f3adcb05b9922b03a9b5baff0b358afe9653dafacb969afa392a4af9a15f8af957413
  | 7, 27 => 0xbc9d720ebc9d4c23bc7ca571bc6f13e9bc43f388bc29ef1dbbfe931dbbe0a778bbbe62dbbba3605bbb7be6e9bb6c4870bb61a7a0bb49c479bb245619bb05c3b9baecd58bbad8661abad3f0c3babaebcfba71a9f9ba6ddb7aba64e0c5ba321a16ba2fc850ba1aaad3ba084ee9b9ed29a1b9ea21f2b9dd9279b9c6ad7bb9c476c0b9a5abf7b9947db6b954389eb9238bb6b9114bf3b90d0024b8ad8c6db8a54226b89f0619b88ec8b7b82b0be4b827d0a8b808cd96b7f8ed28b7d2bcfab7d0812db7acd4f3b79ae05fb792a617b78d1a72b77e2effb758a4ccb73c469db737b8cab732dc51b71bc867b6e2d1dcb6c51793b6b24b4fb6af85aab6993f14b67d5165
  | 7, 28 => 0xc3248b03c320638dc319e2a8c2daf057c29fa425c25752e9c245b8f5c22b236ac1fd94bec1e1a154c1c5ae3cc1a1f633c1739970c16eae9ec1522c87c1488c66c1438dfbc11b76cfc10c93d2c10adb92c10593c9c0ddf788c0c437dac0c42ff9c0c020cbc09fd083c08bbe84c072b2eec0210169c019e591c017848cbfc6f6c6bfb9dd08bf654938bf653cc4bf52f044bf40bc35bf3fcb31bf33842fbf1361a9bf12365abec47efebeb94159beac3df8beab9042be82db32be302c54be274891be138e96bdfc9602bdf619ddbdb3ec25bdad5056bd858378bd63b217bd628ca4bd5c6ceabd56c4b9bd35f166bd012136bcfe4169bcf80b4bbcecec10bcb5f9c4
  | 7, 29 => 0xc932e57dc928a34fc91ee96ac8fd7c87c8f0dcb9c8e2cba9c8da031cc8b38556c8a3aa22c8a2587dc8897092c87f69dfc87d6749c8357a45c8144c74c8021adec7e9128dc7d9c888c7b34ce9c76c6475c75cace6c75c52b8c758fffbc73fbf3ec7049024c6d9a3e1c6af14d6c6a9f6e7c69e7be3c6901734c673f56fc66f5291c6303997c62abf24c62a8d91c62938b4c6248ef1c61b879dc5f87b2fc5f2d28dc5d82793c5c197f6c5973fecc57c39f0c55fe387c53eb494c53b428bc524134fc522215ec4f17c22c4d489a9c4bc0901c49c7c66c47ed87dc45ddb95c44c184fc406c3f6c405f0aac3f570d6c3ac2ab9c3a85e1ec368bb42c35ac9f5c34137aa
  | 7, 30 => 0xd02ede41d02c02fdd008a737cfc861c2cfb6afd6cf8f87a9cf73c5f6cf65523ecf5db29bcf516357cf38f447cef74cf6cee52cedcee27a34cea6993ece8e225cce6e4f46ce6b659dce6b0b63ce55ae77ce4058d3ce07748ecdfbffc3cdefb0f9cdd100f8cdc18071cdb5173bcdb04a42cd68728acd56adafcd4223a3cd19e6bdcd18a10acce560cacce0ba88ccbf29a0cc8ac78dcc6ea15ecc5e9a47cc5b0663cc4309eccc1d501fcbaf7426cb957383cb7d8f0bcb7c3922cb5b9707cb17fcf8cb13b8b1cb0c2dffcafc3a61cad9106dcabe2c2bcaa5b369ca7074eeca546425ca537f57ca04774ec9e8e892c9d44da5c99de77ec97ce336c96d8c19c93615f1
  | 7, 31 => 0xd75e8d0fd734ab98d6de9e40d6dddb36d6ca8d5ed6c8ee69d6aecd92d6951e9fd675b0bcd6586dbbd6363344d5fede1cd5e6dcbdd5b41e40d5a576d8d57fac65d57f7a4cd51552b6d4f26931d4f151f6d4d98ad4d4b21afed4aee5e5d4a6262ed471edf2d4468e80d40806fed3cbe778d3c51035d3b30147d3a2fce4d39eec29d39a4900d382d5dbd37d0310d379eceed35e178cd342f70ad3283c9ed31f0cebd2f50777d2b65212d2a6e32cd2a25092d28c47b6d26feb21d257e8b9d24558f5d1cce4d6d1c45b80d1b228ccd1acbdcdd1816841d16ca0bed1566dadd130e37ad11efea4d11b86e9d10ff778d0f8af51d0f46623d0a665b9d0649f16d036f19e
  | 7, 32 => 0xdd605563dd5f5873dd56d418dd27bf43dd22f5f6dcf61870dced4dafdcc9a515dcc898cddc8e32f7dc5c1c30dc22c7dddc0b8b92dc018a2adbff3966dbe13797dbdcd50adbd32fe2dba270bddba1d926db9bd890db94eee6db77fe59db73afb5db6fd9b3db3264eddb27b5cbdb0ee384daf7f30ddaf3b57ddae1e332dadaffafdad3c4a1da610e3bda383ba1da36c061da34e9b4da2fc246da2eb777da24c52bda03323cd9ff41f1d9fde2d5d9e8b399d95bb36bd93d3743d919a73ad8d386a4d8c66508d8c624d8d8bf10e2d8b32290d8a0dad5d884ba12d87feed3d85d2fefd825c4b2d823951fd8078597d7fb9027d7f9dca0d7f17e9ad7899138d7809995
  | 7, 33 => 0xe53126b1e504fe09e502a835e4f2e01de4a90531e4966ad9e493496fe46f7636e38f2d78e37f5dabe364a704e3609dbae341463fe32e2284e31baf7ee2f73a11e2e802f5e2d452cfe2cbffe1e2b50a36e2a3a791e27b5cc0e263acd8e24c29f7e23a123ee221226ae1e4d452e1d5d790e1b9431ae1acba96e190bd08e183e18ce1812942e148189fe1410c7ae12a643fe0addcd6e0a73a57e054a0c7e03bd2b0dffb111edfce5343df99d6a4df51b9fedf3d93ebdf1b03fddf138139df0fbfd0df0bc77bdeeb28eddea4a2f3de91cd35de8ede08de8a8201de644b05de5a11f7de3e5131de1706d8de14ee6addfa236fddebd2b7ddea6151dde5a817ddd181b1
  | 7, 34 => 0xed41e499ed36437bed2ee0bfed1c0faeed115675ecf958ccecf44026ecb2ef96ec9c2465ec99ef6dec83f7cfec6e369fec65f72cec41d777ec066234ebfcdc57ebdf6d91ebc3728bebaed3bfeb7e1f2aeb5bbcf8eb58a678eb556a1aeaf82623ea9e13d3ea989f84ea5edef2ea51b237ea0fa2cbe9d93ca4e9d791d3e9aa99bae9a37503e9799f20e978b141e96de7a6e93d90ece928e2c0e8f88385e8e13f4fe8cf8ba4e8ac0fafe8336057e82cf45de818f2fae7f44a52e78a0b7ae77177a8e75cc097e709cdffe7079fc2e6eed202e6e489dbe6b6f618e6837894e663063be62b425de626c786e61c5f1fe6061240e601c490e579c696e56e18dee542f83b
  | 7, 35 => 0xf3eb797df3b02e20f3a8a818f3733036f37209e4f3491f50f323257cf31c8412f2d81a6ff2afb1f4f29802e9f2810ca6f26422c5f25518b7f22de2fdf22bae07f21e0eb8f1fabb8ef1de31ecf1d06b38f1ce1097f1bbfcddf17526c4f16b38adf13dae53f136cbbdf1167821f100029ef0f73096f0e61da6f0d81ed1f0d4937ef0d31038f0b619e4f0ad8847f08b0e3ff0799319f05e0487f04df3e5f047ce9cf03f82ffefbc7647efa703a7ef95be8def57b8faef3e65bdef335fc1ef2196a9eeea3911eea09446ee9d6f62ee848777ee706ec4ee5ecfd8ee5c06f3ee587cc0ee2e8df6ee2ae944ee28865dee0296c1edecc577edd2fd96ed7b3b92ed53f630
  | 7, 36 => 0xfa0187f4f9e348d9f9dbef63f9c5a654f9b38880f9ac9fd4f9ab8732f98fd556f95b18eaf93a5051f934e92ff914bcf6f9008fb6f8ec2452f8a6c318f8988515f880c6d4f848f742f83c89b3f833943df82aba96f8295cd2f826113ff7c43d1bf794c018f782419cf7813a1af7717167f7712f20f73761ebf736251ef72f125df713a9b3f6f03851f6e37eaff6c7b055f6b5bc52f6a5295af6732f3bf644d949f635a2a4f62fcd0bf629f526f60f6f16f6045e65f57ec026f5667e49f561eef3f53d07daf5303f75f4f34cebf4eb32edf4d2a7daf4baad11f4b303e2f4b1393ef49a8ac5f4893941f4782ca3f4468a17f421cbc3f4211c37f41d4baef4081177
  | 7, 37 => 0xffff0634fffea3a6ffbea528ffac810effa45b0bff945926ff560e20ff4a5af6ff49e5b7ff46578cff3a2dc7ff0a3806fee14d72fedd3cb7fed61903feb905bffeb1e9e7fe9be3d6fe8b7e2afe813061fe69f639fe029c7cfdfd4d15fdb57673fdaefc54fdaa3f3cfd88ea39fd676c26fd669bcffd3ce5b2fd0c453afc7878f8fc3bbf7bfc045716fc010040fc00886dfbec75b6fbdefb6afbd96539fbbf59a1fba0aebcfb88fb78fb84f944fb618999fb563036fb42bf99fb26bad0fb10699bfacfb439fa751afcfa5d4e62fa4e962dfa359d84fa2bdd19fa28cdd3
  | 8, 0 => 0x1c8d2d2f1c4478291c1a73291c1160c61bebd8d51b7dd38d1ae554351a6beff41a28899f19c2d805196939d2196926bf18b98c20189246be180f157b17c2485d178028051773f9151723715416ed244d155b070714f312d414b7efae147be17a1439cce4141f8fdd140ddc3213b478a212b53745129b1125126ac74e11f546a611c9fc5911b6e00f1106cdc710dfc44d10af5719109989db106602d20f1c517e0ecd7e060e9187990de1f81f0dd0f89d0d7862cc0d4c5b2b0cf6d6570c5bdf350bedd9ed0ae213d90a9f6c030a5133e10a4a180909c8d28f0907828d07a389060769545206d33f740670b57b0544cdf603be3f6102c7e1c601dd076b00f26ece
  | 8, 1 => 0x3c8ae61d3c79d3023c5cd0913c2d8a3e3aefec363a9cdd1a3a36cad53a2919be3a1aa6c23a0064ae39a4d20d382614fb37a8b67b36fa74a835ef337535a8333934d1c21a34bd92e333c0c900335a9b0e3354954532b9d0193265f79931ab099631701ec5315f0dca3143838730c2219f30452eee3015b40f300c253e2f57be142ee5f83b2d2b64b72c9d909e2ad2a9b42a9cb8fe2a339e2929f7564d29e93d1729ac839628a5bcb427a4a9782781934226c74c06268e2ccc2595651924f1d90e24c639ab242a74e023d4986c22b3913a21f40ce0216845b42142aef320bd10b42085ba6f2029837b1f96edc61f601c511f28e87e1eb180c41d291e511d0c6125
  | 8, 2 => 0x5df820a75dd532095d3edab75bffbf115bf8a09c5b8a9b545b1760205a910ab55a4482815a0f56b15901f2e358bcfd2356713ef9555e780a54bb116253fc1e2653d943355325690852b2351452652dd551f33a3851a2f1b551646639509f8ca3509cfade50429db5502e2e444fc5f4ae4f85907a4f1c75a54ed13bb34d2e4be94d2885244cd3f7294cae6cf64c8d80f44c1adfbd4b43cfa04a258bc548be36e948a30f4847c0936846f3f1d646cd9c5045d1eda144aae862440fed9243cfd02243cb07284307780a41e4c453417604ab414c6349412582f0409e34a43fd89f2f3fd242ec3f643da43e51fe3b3d7b1e3a3d4337b83d084ce73ce83b323cc11777
  | 8, 3 => 0x7ae964887ac3e1087ac297f57a98c0657a5ac6337a076bf278e4f5a278ba6f2e779b444e770282c076b73a47764d3db575f2a4787596bf2d74e1c74f7414985b73be14ec73ba132f73a4843a7278be2072675a3b71e3fb2170227bd6700149d46f7a8d556ea16f056e04382c6d7b8cdc6d6ed5cb6cb455396c33a3606bf5ec266afb3f026ad542766a20792e699990036952e2d968f8c50e684ad96a67af13ba679b211f67360e8c6722ad00664b1a33664a2e4d64ede01564d6e24c64bb1a68644d15206438425e63e033f763e020e463d8096f63716914630363cc61e08fb7619f6a4560c081b760364b42602cf47e6013f4555fecffb25f938c875ed2ab60
  | 8, 4 => 0x9ae5ef729a8d182a9a7f96a998fd6fd798e639c898a6ec6897e4107297de4ccf97b3be83973ada8195cb9afe958aec4595546bd094ea21509437159c93a06ffc935864a69353153f92e1305c923c767590dec3a290c13cd390761323903af60b8fcae3268f95124e8f8b65ae8f0950aa8ed4acb68e3118c78dbf9f568d29a2818c5ba5cf8c27a7848c0b847c8ac1d328895dd9a188c8f860889ee77a87abe57287aae0e1877f470c8726336286ac8c4885b3ccb1859d96c6855c72848513d73f84fccbd184d2c17584135e9583f3378c83b31a7d824f20f68208b7c08128f3f381127705810644fc80b18522804dee4d801c3ae37f2d59fd7c3a52057b7c8fb0
  | 8, 5 => 0xbdf4d4f6bd880469bb32f41dbb214498bab4727abaa031c9ba322c81b9a45e1db96ac126b806c79fb7f96484b6c414e4b6498d71b5f481dbb51da5ecb49043bcb4659c05b3c7f7b0b19e29acb0b06ff8b084e60eb03b1c5fb01ce2bfaeaf7316ae9fb3e9ae08364cadf62d26ad7136f2abb1a6e8aa6baa8ba99d0106a906a98fa8fc3611a8aceb64a888922ba86f1acca77db8c7a6bea662a64e8b36a61c3eeda5ef21d7a57263d1a55b949ea558841ea54e664ba4aa9c84a3bd12ada38fee89a32c9765a2729855a27129fca1a94993a156df12a0c6aa12a08ce91fa039bc459f57d0349e86591b9deb9d439dc6e8679c0a3ca09bce994c9b0e75849b0132a1
  | 8, 6 => 0xdb3264eddb27b5cbdae1e332da5a94e6da067d68da025fd3d80e38fad7c3a15ed7a6873cd749a837d747a248d6494dafd6363344d5be2d13d43a869fd4034cd6d1c37e0ed15e3226d11892cecff609b7cf352890cef2f817cedaf033ceca0d03ce8e225cce63f497cdef810bcddc3d11cca5cfb7cb78c448cb41d630cad8ea57cad7f953ca5896e9ca446c1aca1e5d15c98e47ffc8fabac6c8bac5fac8a2587dc88323f1c8357a45c796c13fc66c1ee5c6579413c634e73dc5e292b9c5ca4838c58557c3c5825014c5164b1ec3254894c2d474bfc2157f87c1ad5ec7c18ac36bc11b76cfc02871dec026c9e4bf75efa6be769f18be620e8cbe2c3e52bdf9dc12
  | 8, 7 => 0xfab21684faa3a2ccfa359d84f98cef47f8ec2452f87f3071f8350b36f7a272fef75ba0adf63e7977f542c7dcf4da989ff42e45c1f3181916f2dc4118f1dccc71f029aa86eee28738eecba126eda087bded95a377ed6973f8ece124ddece046c1ec4ae460eb7d2b56eb5f51f7eb406b8feacf38b1ea7e1bbfea36d74ae9f6ba3be9ea8e86e8a202a5e7f44a52e7baf5ffe76e1fb8e6c3db03e68136c5e62388c3e5f93c5de5856fa9e5685c65e4ee680be44b50b2e27df1c3e27a972be2760958e2182b15e1f09bdde1edd638e0b0bd65e0aae709e042b81de00a1c14dfcb65f5df1c1212df1b03fddec06ac0deae0fc1ddb2f137dd44ebefdd09d483dcf66048
  | 8, 8 => 0xffb03e80ff0a3806fee14d72febb539efdf4a2a0fc4e4806fb6d2ecf
  | 9, 0 => 0xf92dd199f61649e1f582bca8ee12c54deab44034e5f2c308d43a869fc43bc065c02871debc1d1430ba47a138b749d50ab40748eeb03b1c5fa42346309437159c8ff96af68f8b65ae77cbd18269904ec95df820a73ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf167ebc1d0b486ca2
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeecccc00000000aaaaaaaaaaaaaaaaedededed00000000a5a5a5a5a5a5a5a5ffff0000ffff0000ff00ff00ff00ff00ecececec000000005a5a5a5a5a5a5a5a
  | 0, 1 => 0xa0a0a0a0a0a0a0a0ffcfcccc00000000ff0fff0fff0fff0fffffffff00000000033303330fff0fff0030003000f000f0ffff5555ffff5555f0f0f0f0f0f0f0f0
  | 0, 2 => 0xffff0000ffffc8c8c8c8c8c8c8c800f000f000f000f0ffffffff0f0f0f0ffcccfcccf000f0000f0f0f0f0f0f0f0ffafafafafafafafaf000f000f000f000
  | 0, 3 => 0xecec0000ecec000000ff00ff00ff00ff0000aaaa0000aaaaccccccccccccccccaaaa0000aaaa0000fafa0000fafa0000fcecfcec00000000a8a8a8a8a8a8a8a8
  | 0, 4 => 0xffffffffececcccc00000000fdccfdccf500f5005555555555555555ffffffff5555555588c888c888c888c8eeeeecec00000000ffcfffcfff0fff0f
  | 0, 5 => 0xaaaaa8a8aaaaa8a8eeeeccccaaaa0000ececececa0a0a0a0ffccddccff005500cccccccc00000000ffff1313ffff1313fafafafa00000000f0f00f0ff0f00f0f
  | 0, 6 => 0x3333333333333333ffccfcccff00f000ff00ff0fff00ff0fbbbb1313bbbb1313ededededededededfcecfcecfc00fc004848484848484848ff00f000ff00f000
  | 0, 7 => 0xf505f505f505f50500fa00fa00fa00fa5050fafa5050fafaff05ff05ff05ff050000ecec0000ececfeee0000faaa00004444ecec4444ececa888a888a000a000
  | 0, 8 => 0xffff000000f00000aafaaafa00000000fa00fa00fa00fa004c4c4c4c4c4c4c4c5f5f5f5f5f5f5f5fececececececececefefcccc00000000afaf0000afaf0000
  | 0, 9 => 0x33033300ff0fff0505050505050505feeefeeefaaafaaaaaaaa888aaaaa000afaf0505afaf0505ffff0505ffff0505aaaa5555aaaa5555ffffffff05050505
  | 0, 10 => 0xffff0303ffff030300ff00fa00ff00fafe00fe00fe00fe00ff005500ff0055005050505050505050ff00ffaaff00ffaaaaa8aaa8aaa8aaa8cdcdcdcdcdcdcdcd
  | 0, 11 => 0xfc00fc00fc00fc00aaaaaaaaafafafaff0f0f0f0f000f000ffff0000a0a00000ffffa8a8ffffa8a8eeeecccceeeecccccccccccccfcfcfcf0000fafa0000fafa
  | 0, 12 => 0xffff0055ffff00550a0a0a0a0a0a0a0aaaaaaaaaa0a0a0a0aaaaa0a0aaaaa0a0ffff5454ffff545454545454545454540000ffaa0000ffaafcfc0000fcfc0000
  | 0, 13 => 0xff00ff00fa00fa00f500f500f500f500ccccccccccfcccfc55555757555557571313131313131313ccccccccccccccffeeee0000eeee00005050555550505555
  | 0, 14 => 0xffffffff0f0f0000ffaaffaaffaaffaaaa0aaa0aaa0aaa0a0000ffff0000aaaaffff1111ffff11115050000050500000ffffffff00003333abababababababab
  | 0, 15 => 0xffffffff55550000ff00ff00f000f0005555ffff5555ffffffffffff5f5f5f5fafafafafafafafafaa88aa88aa88aa88ccccccccccccfffff0f05050f0f05050
  | 1, 0 => 0xcccccdcdcccccdcdffaa0000ffaa00001111ffff1111fffffffff0f0fffff0f0f0f00000f0f00000aaaaaaaaaaaaa0a000ff00ff00f000f05757575757575757
  | 1, 1 => 0xffffaaaaffffaaaa3332333233323332f0c0f0c0f0c0f0c0ffff0000f0f000005555555550505050fffff5f5fffff5f5eeeeeeeeeeeeeeeeaaaa8888aaaa8888
  | 1, 2 => 0xccccccccdcdcdcdcafafaaaaafafaaaa5555555555505550a8a80000a8a80000ccccc8c8ccccc8c8ffff5555ffff5050ccccccccdddddddd3232323232323232
  | 1, 3 => 0xffff0000ffff0055ffa0ffa0ffa0ffa0aaaaaaaaaa00aa00ffff0000fafa0000ff0fff0aff0fff0aff0aff0aff0aff0affff0000ffff0f0feeeeececaaaaa0a0
  | 1, 4 => 0xff00f000ff00f0ffffffff1111111100ff005500ff0055eeeeececeeeeececf000f0a0f000f0a0ffffffff000f000fffffececffffecec00000000fafafafa
  | 1, 5 => 0xe0e0e0e0e0e0e0e0555555555f5f5f5ffcecfcecfcecfcecffff0000aaaa0000fff0fff0fff0fff000000f0f00000f0ff0f0fafaf0f0fafa0000a0a00000a0a0
  | 1, 6 => 0x1111131311111313ffccffccffccffccffffffff00f000f0aaaa0000aaaa0a0affffff0fffffff0fff0f0000ff0f0000ffff5050ffff5050fcfcfcfcfcfcfcfc
  | 1, 7 => 0x5050ffff5050fffff5f5f5f5f5f5f5f5a0a00000a0a00000aaaafafaaaaafafafafaf0f0fafaf0f0ffff0000ffff5555ececccccececccccfcfc5454fcfc5454
  | 1, 8 => 0xaaaa0000afaf0000ff03ff03ff03ff035555557755555577aaaaaaaaaaa0aaa0eeeeccccececcccc0000eeee0000eeeeecec0000a0a00000ffff5555ffff5f5f
  | 1, 9 => 0xff0fff00ff0fff00ff00dd00ff00dd0000fc00fc00fc00fcff0fff0ff000f000fefe0000fefe0000ff00fc00ff00fc000000fcfc0000fcfc00f500f500f500f5
  | 1, 10 => 0xff00f500ff00f500ccccccccdfdfdfdfffffffff00000f0ffa0afa0afa0afa0aff00fa00ff00fa00abab0000abab0000ff005000ff005000ffff1010ffff1010
  | 1, 11 => 0xffff5555f0f05050ffffffff03030303aaa0aaa0aaa0aaa00f0f0f0f0f0f00005555555555005500ff00ff00ff0fff0faaaaaaa8aaaaaaa8ffecffecffecffec
  | 1, 12 => 0xf0a0f0a0f0a0f0a0ffffffff00a000a0fffffafa00000000ffffffff00005555fffafffa00000000ffff0005ffff0005ffaa0000ffa00000aaaa0000a0a00000
  | 1, 13 => 0xffffffff13131313c0c0c8c8c0c0c8c8ecececececcceccc0303030303030303ccccccccccffccff55555555555550500505ffff0505ffffffffffff0000aaaa
  | 1, 14 => 0xffffecec00000000ffffffff10101010aaaaaaaa0a0a0a0affaf0000ffaf0000ffee0000ffee000000000000fffafffaf0e0f0e0f0e0f0e0ffffffff00030003
  | 1, 15 => 0xffff0000f0f0e8e8e8e8e8e8e8e8ffff5757ffff5757ccc8ccc8ccc8ccc8fffa0000fffa0000aaaaaa88aaaaaa88ffff0000fff00000fcfca8a8fcfca8a8
  | 2, 0 => 0xcdcdcdcd050505050000aaaa0000a0a0ff0eff0eff0eff0eff0aff00ff0aff005555505055555050ffffa0a0ffffa0a0ffffffff00110011ffffffff00000303
  | 2, 1 => 0xf0f0a0a0f0f0a0a5544554455445544aabbaabbaabbaabbfdfd0000fdfd000000000000ececececffffffff00220022cfcfcfcfcfcfcfcfff00ff00ff00f000
  | 2, 2 => 0xffff0000ffff0a0affcfccccffcfccccfcecfcecf0a0f0a030303333303033330313031303130313f303f303f303f3030000afaf0000afafff00ff00f500f500
  | 2, 3 => 0xff00ff05ff00ff05aaabaaabaaabaaabcccccccc0c0c0000ffeeffeeffeeffeeffff0000ffaa0000fffafffafffafffafefefcfcfefefcfcffaaffaaff0aff0a
  | 2, 4 => 0xf0f0a0a0f0f0a0a0bbbb1111bbbb1111ffecffec00000000ffffaaaaf0f0a0a00000a8a80000a8a8ff02ff02ff02ff0200000000f0f0ffffffffffff00330033
  | 2, 5 => 0xfc0cfc0cfc0cfc0c0f0f0f0f0a0a0a0affff0f0fffff0f0f0f0f00000f0f000000ff00fc00ff00fc0000fffa0000fffa5555ffff5050f0f0f000faaaf000faaa
  | 2, 6 => 0xffafffafffafffafffff0000555500000055005500550055ff00ff03ff00ff03131313135f5f5f5ffafaf8f8fafaf8f8ff00ff00ff05ff05aafaaafaaafaaafa
  | 2, 7 => 0xfd00fd00fd00fd00fdfd5555fdfd55550f3f0f3f0f3f0f3fefef0000efef0000ffff0000ecec0000ffff00000f0f0000ffffccccffffcccc0000ffff0f0fffff
  | 2, 8 => 0x5555554455555544ffff5550ffff5550cfcfcccccfcfccccffff0000ffff5050ff0fff0fff0aff0a4444eeee4444eeeeffffffff0000a0a0ffffaaaaffffa0a0
  | 2, 9 => 0xffffffff0a0a0000ffffffff00300030ffff0003ffff000300a000a000a000a0ffff0101ffff0101ffff5555ffff5500ffff0000ffff05050000555500005555
  | 2, 10 => 0xfffc0000fffc0000ff00ff00ff00ff0faaaaaaaaaaaaaaa055555555555555ffcccdcccdcccdcccdfafa5050fafa5050ececececec00ec00ccccececccccecec
  | 2, 11 => 0x5550555055505550fafafafafaf0faf0aaaaaaaaaaafaaafccecccecccecccecffffffff00000033ffffffff50505050cccccccccceeccee0f0c0f0c0f0c0f0c
  | 2, 12 => 0xff01ff01ff01ff011111333311113333ffa80000ffa800000000ffff5555ffffaaaa0000aaa000000000ffff0000ffaaffff0050ffff00500303ffff0303ffff
  | 2, 13 => 0xaaaaababaaaaababffffffff0000f0f05554555455545554f0f0f0f050505050f000ff0ff000ff0fffffffff0a0a0a0affff5555aaaa000000fe00fe00fe00fe
  | 2, 14 => 0xfffffafafffffafaff00ffa0ff00ffa05555000055550000ffffff00ffffff00ff00ff00ff0055001313ffff1313ffff5f5f55555f5f55551111111111111111
  | 2, 15 => 0xffffffff010101015555555555550000cccccccccccccfcff000f000ff0fff0faaaaaaaaaaffaaff0000ffee0000ffeeaaaa0202aaaa0202fafafafafafaf0f0
  | 3, 0 => 0xcccccccccdcdcdcd0000ffff0000fafacececccccececccceeee4444eeee44445555ffff5f5fffff00ff00ff00fa00facfcf0000cfcf0000ffff0011ffff0011
  | 3, 1 => 0xfffffafaaaaaaabbaaaaaabbffff5555f5f55555ffffffff00002222ccccccccfefefefeffffffff00050005cccccccccccfcccffcec0000fcec0000
  | 3, 2 => 0x5454fcfc5454fcfcffff0000ffff5f5ff0a0f0a0f000f0000000f0f00000f0f0cccccccccccceeee0f0f0f0f0f000f00ffff0000f5f500000000ffff0000fff0
  | 3, 3 => 0xf0a0f0a0f0a0f0affffffff00000505ff0fff0cff0fff0cffffffffffff0000ccccccccccddccdd5555444455554444abab0303abab0303fffffcccfffff000
  | 3, 4 => 0xffffffff0055005500ff00ff00ff00f05757ffff5757ffffffffffff02020202ffff5544ffff5544ff00ff00ff0aff0affff0202ffff02025555ffff0000aaaa
  | 3, 5 => 0xf0f0c0c0f0f0c0ccccccccccececece55555555555f555faaaaaaaaaaaa00000000fefe0000fefe3333323233333232f0f0fafa000000005555555555555500
  | 3, 6 => 0xaaaa0000afaf0f0faaa80000aaa80000ffffffff00001111ffffffffff00ff000e0e0e0e0e0e0e0e5555545455555454ffff0000afaf00005555555555ff55ff
  | 3, 7 => 0xff05ff0fff05ff0fffec0000ffec0000ff00ff0aff00ff0af0f0f0f0a0a0a0a0ccccccccccccddddffeefcecffeefcecffffffff00003030ff00ff22ff00ff22
  | 3, 8 => 0xaaaaaaaaaaaaafafff0fff0fff0fff00aaaaaaaaaaaaaa00ffff0000ffff000f00330033003300335557555755575557ddddddddddddddddfaf8faf8faf8faf8
  | 3, 9 => 0xaaaa0000ffff55551f1f1f1f1f1f1f1fefefccccefefcccc55775577557755775555555555555f5fccccccccccccfcfccfcfcccc0f0f0000aaaaaaaaaaaaaaff
  | 3, 10 => 0x101010101010101fffffffff0f0f0f0ffffcfcfffffcfcfcccccccc040404040000ffff0000a0a0aaff0055aaff0055ff00ff00ff00ffaa0000fffc0000fffc
  | 3, 11 => 0xfefefefefefefefecccceeeecccceeeeffffffffaaaaaaaafffffff0fffffff0fffffffff0f00000ffffffffffaaffaaf0f0f0f0f5f5f5f5ffffffffaaaa0000
  | 3, 12 => 0xffffeeeeffffeeeeffffffffffffaaaafffffffffffff0f00000000000ff00fffffffffffafaf0f0ddddccccddddcccc0000303000003030f050f050f050f050
  | 3, 13 => 0xfffffcfcfffffcfcfffff0f0aaaaa0a0f0f0e0e0f0f0e0e0ffffaaa0ffffaaa0ffaaffaaf0a0f0a0ffffffffffffff000000333300003333fffcfffcfffcfffc
  | 3, 14 => 0xccccfcfcccccfcfcd0d0d0d0d0d0d0d0ffddffddffddffddfffff0a0fffff0a0ffffffffffff5555000000000000ffff000000000f0f0f0ffffffffffafafafa
  | 3, 15 => 0xfafaaaaafafaaaaaffffffffffffffaaaaaa0a0aaaaa0a0afffffffff0a0f0a0fffffffffff0fff000000000000000ffff55ff55ff55ff55000f000f000f000f
  | 4, 0 => 0xf0f0ffffff55ffffff55ffffffaaffffffaa0000000055555555ffffffffa0a0a0a0fff0fff0aaa0aaa0a0a0a0a0a000a000fcfcccccfcfccccc
  | 4, 1 => 0xf0f5f5f0f0f5f5f0000000005050505ffffffffff55ff55ffcfffcfffcfffcffffffffffffffff0afaf0f0fafaf0f0fffffffffafafafaf0000505000005050
  | 4, 2 => 0xfffffffffffafffaffaaffaaffa0ffa0ffa8ffa8ffa8ffa8dfdfdfdfdfdfdfdf8a8a8a8a8a8a8a8a55555f5f55555f5ff0f0f0f0f0f0a0a0ff11ff11ff11ff11
  | 4, 3 => 0xf000f0003000300030003ffffffffff0fff0ffff0ffa0fff0ffa0005f005f005f005fffffafafffffafafefefefefefefefeff0f0f0f0f0f00000
  | 4, 4 => 0xffccaa88ffccaa88cececececececece0000000000005555ffff0a0affff0a0affffffccffffffccf0f0c0c0f0f0c0c0fffff0f0fffff000fafafafafa00fa00
  | 4, 5 => 0xf1f1f1f1f1f1f1f10000003300000033f0f3f0f3f0f3f0f3ffffe0e0ffffe0e0ccfcccfcccfcccfcdcdcdcdcdcdcdcdcfffffefefffffefeffffddddffffdddd
  | 4, 6 => 0x5050505000005f5f00005f5faaafaaafaaafaaaffffff0f0ff00f000ffff5f5fffff5f5fffaaff88ffaaff88fca8fca8fca8fca80f5f0f5f0f5f0f5f
  | 4, 7 => 0xffff0033ffff00330050005000500050cccccfcfcccccfcfa080a080a080a080ffff000fffff000fffffffffffff0f0feeeee0e0eeeee0e00000222200002222
  | 4, 8 => 0xffe0ffe0ffe0ffe0ffffffa0ffffffa00000000000f000f0f0f0f0a0f0f0f0a0fdfdfdfdfdfdfdfd555f555f555f555ffffff0f0ffffa0a0fcfcececfcfcecec
  | 4, 9 => 0xccddccddccddccddffffffffffa0ffa00000000f0000000fccccddddccccddddffaaffa0ffaaffa0faeafaeafaeafaea00001111000011110000005500000055
  | 4, 10 => 0xfac8fac8fac8fac8ff50ff50ff50ff50ffffffffaaaaa0a0f5f5f0f0f5f5f0f0f0f0f0f0f0a0f0a0ff5fff5fff5fff5f0202020202020202f0f0f0f0f0f0f000
  | 4, 11 => 0xffffffffaaa0aaa0fff5fff5fff5fff5fffffffff0f0a0a00a0a00000a0a00001010101010101010ffffaa88ffffaa88fffffffffffffafaffaaffaaffaaff00
  | 4, 12 => 0xfffffffcfffffffcffffffffffffa0a00000000000000f0feee0eee0eee0eee0fffffffffafaaaaa05050f0f05050f0ffffff0c0fffff0c0f5f55555f5f55555
  | 4, 13 => 0xf0f5f0f5f0f5f0f5dddd0000dddd0000ff00ff55ff00ff55f5f50000f5f50000000000000a0a0a0af0f0f0f0f0fff0fffafafafafafaaaaa0022002200220022
  | 4, 14 => 0x550055fff0fff0ffa0ffa0eeeceeeceeeceeecfffffffff5f5f5f5ffffffffececececffaaf0a0ffaaf0a0fafaeaeafafaeaeaffccf0c0ffccf0c0
  | 4, 15 => 0xaaaaffffaaaaffffaa0000000a0a00000a0afff0aaa0fff0aaa0f0f0f5f5f0f0f5f5fffefffefffefffe0030003000300030fffffffafffffffa
  | 5, 0 => 0xaaaaafafaaaaafaf000003030000030300000505000005050005000500050005ffff00f0ffff00f0fff0fff0fff0ff00f0f0f0c0f0f0f0c0aaaaaaa0aaaaaaa0
  | 5, 1 => 0xaa00aa000000005f5f5f5ffefeeeeefefeeeeefff0ffc0fff0ffc0cccfcccfcccfcccfff00ff00ff55ff55ffffffeeffffffee000a000a000a000a
  | 5, 2 => 0xffffaaaaff00aa000f0f0f0f0fff0fff0f0f0f0f5f5f5f5ffafafafafaaafaaa0505555505055555ffff0000ffff00ff0011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0201404400c0200404400c02004004
  | 5, 0, 0 => 0x30030801301940c024130200650200107c06079403020010181550300304c060294020200103c1d5030020701b00140c04c1a02006500c020640806140200406048175030030580f05541400c1301812500c110400103d4030380d020065030030180b0294090080801c065
  | 5, 0, 1 => 0x20010181e05d42a0080800406500c290700f05540c04c0604817500c0d020010194080400107c065008280700609d40300808098245030030940801940c00c0d0580f5008080041b09142300c13020065030030081600140c00c0f08815500c080840607940c00c02070005
  | 5, 0, 2 => 0xc02020070bd40c00c32020065020100040605d40c00c0200031500c02064080914030082907000500c0d020070194030c0080040650080801c2f06d403008080042f503009008080b940c024020202d5030030b00809140302010084065030020a02b01940d020070181b5
  | 5, 0, 3 => 0x30350a01c01940c0081c00017500c020442603d40c008080d0065030030081601140c00c2c020065008110041b03d4020200107c245030030081c011403004060481e5030020701b01140c00c080900b5024020200103d40c00c020cc04500c0d0a41c03d40c04c0806c245
  | 5, 0, 4 => 0xc020440703d40202001090175030030f01603d402020010183b500c0e034060494030c0080840650303a04c0801940c0700f0541d503002020060e54020440706c0f5030130201b0e140c00c0200037500c100040604940c0200606c0b500c020202109140c00c36020245
  | 5, 0, 5 => 0xc020042404940d01c0606c12503003008420014030f0290700f5030130202405d4030340101812500841100060494020440107c0f5030030fc1c03d40c00c1603c3e50300304c1103d40c0341c03c1d500c020a41c01140c0081c03c3d5030030f01c01140c00828070245
  | 5, 0, 6 => 0x30020681c0014030a41c03c3e500c0201c2404940c00c02010375030030700007940c00c020ac00500c0d01c0604940c0241c03c155030031141c00140c00c0200044500c021040604940c0081c0101750500304c080194030081c0002750080706c2404940300811004435
  | 5, 0, 7 => 0x30020704b03d402020010181d5030030b40605540c12802070045030090341c03d4030082601812500c080042407940c00c100700050300304c240494020040606c125030080180b05d40c00808124375120030081c0114470202b01815500c1c1180f0554020440103c175
  | 5, 0, 8 => 0x300304c0813140c04c080181d500c020700409d40c00c060480b502402020070914080040606c1e5030130181b04940c00c0d0b4065030030084201140c1283c0700f500c020640604940c0081c12412500c010180f05540302010004245030090b00809140900808004245
  | 5, 0, 9 => 0x30090341c10d403044450040f50080107c0604940c00828018375020100040606d40c00c080184f500c020040f1394020201c12427500c0d0040603d40c02413020245030020681c01140c00c4d020385030030700407940c00c020ac04500c450200101940c00c45070045
  | 5, 0, 10 => 0xc00c25020245030030401c01140c008080b41d5030090b00801940300821018125008110680103d40900808004065030030d80604940300808004515030020202b12542300c1302024503003008500114030440103c1e5
  | 6, 0, 0 => 0x305b008080701b60300d0205a0181b603003070180481e60300202059018176030080401c018586030570201c0181e6030030081603c4e6024080401c090276030030201c018566030030c0060dc1260300315408070246030091500807053603052070060481d603002020420183b60300207c1c018126024020a408070246
  | 6, 0, 1 => 0x30030441007064603003044450580f6030020201c14c1d603003008081400660306300808070626030020201c0906160306017c1c018126030020201c1781b6030030345d070066030020201603c17603008040160181b60305c008110700f60300202042090176030520202b0181760300d0201c06c246120030081c090126
  | 6, 0, 2 => 0x3003008080706c6030030441603c1e60302a008080186b603003008081a8066030020205a1a4246030031480807024608c030082b018126030030342b090126030030081c1a01260306700808018376034080700605c276030030080807051600c29020100702460300d07006198176030080401c194176030030341c10c246
  | 6, 0, 3 => 0x1dc030082b01812603009020100ac246030031d81c1d4126030020201c09074603003008080906b603073020100700660300900808070726030020441a0700f61c4030201c0181e60300317c080707060301a0401c018126030031bc1c0181260306e0201c06c246030020201c18817603003008081b4066030030081c0104e6
  | 6, 0, 4 => 0x30020201c1901d6024020201c06c27600c02020010182460301001837048176120020201c0181760300d1801c018126030091501c0901260300900808058066068450201c0182761f003008080ac066030020707b1981760300d070060481d603003008081087a6030030087901812603003070060483e603009008780700f6
  | 6, 0, 5 => 0x680807006078276030110401c06c0f608c09008080ac246030860341c0181260300207006214126030020441a0580f603003034060dc66603002020280700660308400883070826030020205a0bc1b6030030201c018816030030201c2001e61fc03008080ac2460307e0201c06c246030020440f0dc1760300d0201c0187d6
  | 6, 0, 6 => 0x308f034080701b603003008080188e603003008082341860300303408168066030030341c03c6660300317c080702f60308c008080708b60308a008780700660304a0081c09012603084008780700660a4450201c0181b603003008892201260300806c240dc1e6030030080821c06600c020a4081080660300d0202b018176
  | 6, 0, 7 => 0x305b00808070946030030080824c64600c3c0201c0182760a4080700606c1e6050020202b0181b603003008080705e6030450201c0901760300303408070246030020707b0481d6030021801c09012603092008080708b6030030089101812600c08040420182760080801c0606c246030030080809090603002070240481d6
  | 6, 0, 8 => 0xc080040603c1e60301a114080ac06603099008081640661200300808018376030030080826006608c03020100ac246030030080825c06603003008960dc1260300300808070956030030087b0dc66600c08108010181e603003008111400f6030030201c22c1e6030860081c0901260308c0081c19412600c1c01812054276
  | 6, 0, 9 => 0x3009008110700f628803008080ac066030a10080807c066030090401c01812603003020100b4066008080700606ca0603060020100701860309f0080807006603003278080709d6050030ac060481e6030030080816824600c020a40807043603009008080ac1b60309c008080702460300326c1c0181260309a07006048176
  | 6, 0, 10 => 0x30032ac020b406600883070062a82760300218008224186030022a41c018a8603003020420601e6298020201c0181b623c030080800406603003020060dca762980202069070066030090201c018a560301a0202b0181e6030020204207c06603003070650481e600c02020a40840660300828c1c0181d6030031b808070246
  | 6, 0, 11 => 0x30b1008080700660300300808290246024080700607827603003008081682f6030030401c060126030030700610c156030030f0080ac066030570201007006603002100060dc126030022c0af018176030031f808070ae603003008ad020246030ac070060481e60305700808070186030090341c0901260300311408090376
  | 6, 0, 12 => 0x30570080822406603009150080700f614808070060742760000c00c0207000500c0202007018246030030341c1d40f6030022e00807006600c02044291080f60300300808018b76030032d8020202f603003268060dc1262d4030202b0181560300915008018376030020201c018b46030b32c808070066030030ac06048156
  | 6, 0, 13 => 0x304a008080700f603003008082902f60303c0680807006603002070062fc126030032f86e0705360300900808070bd603002020060dc1d6030020201c2f01d6030350201c0181b603003044100580f60305f0201c0601760304a00808018376030022ec1c1941b6030ba0201c0181e603003008b90181260300300889060126
  | 6, 0, 14 => 0x300300808070c56030090202b0181e6030030081c3101260300205806048176030030080830c656030020201c03c1d62987300808070066030020201c090c2600c020201c018a0603002068080903760341c0181b048276030760201c2741760300220c2b018aa6030020202d3040661c40302010070066030c000808070ae6
  | 6, 0, 15 => 0x3009008080708b6030093380807006603008070063341760085a0181b0482760300302010070806030020444207c0f603003330080700660300232c1c018126030033281c0181260300807006078c96030030201c018c86030020201c178c760300331808070246030030f01c03c4e60300331808070706030020709d06c126
  | 6, 1, 0 => 0x30b134408070066030030080824c0f6030030081c14c66600c08070060f827603003034420181260300204483070646030030c0080702f6030d0008080700660300333c060dc12600c020a41c03c4e6030670081c018126030080401b090376030030c0082900660081c06c24048276030520202b0181d6068080401c018276
  | 6, 1, 1 => 0xcd8008080040660300335c0807024600c110a4450700f6030030f0081400660300300808358066030030201601815635403008080ac0660300d0ac0606c126008290201c03c1760308f008080704960a4080401c0181b60300300808224806024540201c090276030033501c0181260300334c08058066030020201c1c0d26
  | 6, 1, 2 => 0x30030d4080700663780317c080700660300300808058dd6050030081c018dc60300300842090126030b60080806017608c030202b0181e6050030402b018126030020201c06cdb6030da0201c01817600c08040010180f603003008bb070656030021800807062600c08040420040660300300808070d9603003020100708b6
  | 6, 1, 3 => 0x30020ac1b09012600c0d070060482760301a020100ac066030e1008080706560300303408070966030090080809037600c020a4081400660300300811108436030030401c1941260300207065380126030020200606c6b600808070240742761204a0080807006600c110a41c03c1e6030030081603c126030df00808070066
  | 6, 1, 4 => 0x30030081c188126024020a40807006603003020790181e6030030201010818639003008080ac0660300304c0801824600c020441c03ca06030033600202018600cab008010180f6030030202b0183e6218020201c09027600ce300808070dd60301c06c240481e60301c0180f054176030e2008080700660081c0187d048276
  | 6, 1, 5 => 0x30020200606c9060300d0206907006603003034e7070066008110a41a0700f6024080401c01827623c020701b04827600c76008080040660300334c110700f6398030201c01815600c0216806048276030ac008110700f6070060481e05c27603003008a90700f6030ac0401c018126394030080807064603009150080ac246
  | 6, 1, 6 => 0x3008070240781d60000300808004245030020202b0901d60300300808070ea6030020441c03ce960300d0201c10006603003020892201e600c020441c10c27603002020420181760300d0201c0181b63a0020202b018176120030081c0181260308c0341c01812600c0202001018126030030441c03c15603003008110b4066
  | 6, 1, 7 => 0x300307006048a7603003008083b4066030030088d018ec603086008080ac2460080801c0606c1260300300824110126030030081c10c4e6030030180f0dc156030020ac061f4126030030342b0181260301a0201c0183e6030600201c0901e6030ba0201007006603003020910181e603003008083ac246030030341c018436
  | 6, 1, 8 => 0xc020201c018f26030020201c100246030031141c090126000020200706c24503003008b03c4066030020201c06cae6030030081110c4460308c0081c0901263c00300808070066030020201c1c01b63bc030080810806637803008080702460308c0201c1941e603002020ee0181d603003368081640663780300808070706
  | 6, 1, 9 => 0x3dc0300808108066030080401c018c96030030081c018046030020201c090586030020201c060c9603003008b023418603003044450704363d8030080807006603009020100ac0660308f0082b06c12603003008080186b600c020202b018f56030030f0be0700660302b01812078176030f40341c018126030f30081c018126
  | 6, 1, 10 => 0x30993680807006603003008113f00f6030022b4080181b603003008110ac436030fb0081c018126030030081c3e8126030f900808070656030450200606c376030031f808070826030022c0602bc0660308c1f81c018126030091501c0181260308f00c130200660300302006088156030023e0080701b60300326808070246
  | 6, 1, 11 => 0x40803008080040660300202089018c960304a0081c01812640403008080700664000300808070066030020201c0bc1b60300207006048ff600c300700604827608c09008080ac06603003008083f806603002020a40181b6030030441c10c1e60300d0681c018126030020201606c246030fd0080807006603002020a41a4066
  | 6, 1, 12 => 0x30030080841c066030020444203c1760307e0201c194176030020202e06c246030020681c090126030020201c1950660306017c08070186030b10080809037603003414080700660308400883090376030034101c018126030030080801890603002070060481d60300d01837048176030090080807103603003154110700f6
  | 6, 1, 13 => 0xc02020070181264280300808070066030030c008070826030030080842418600c110a4100700f600c760081902006603003008082bc88603003020890601e6030080702405417608c03020100ac0660302a00808070066030020441a070436030090080807053619c020201c018276030022f81c06c5360300342008070656
  | 6, 1, 14 => 0x30c60201c0181b6030020201c06d0e6030020201c4341b60300243008070246000030080801c24500c02020420190b60300300808070ae637803318080700660300300893018126030020445a06c0f603076218080709d60304502016018176030030080807070603003034080580660308c00808070c460300209037048176
  | 6, 1, 15 => 0x300805806078176030020201c250246030030081103c6b603003020101e40660300317c110700f603003440080702460300300811070006030600201c018cd60082907006048176030030341c0190f60300317c1c060126030030c02b0181260305717c08070066030100701b09012639403008080700f60300333c08070246
  | 6, 2, 0 => 0x30030080829006600c0d070061982760300d0700603c176030090080807064600c02044010180f60300300808058246030030080801913603003008ad0200660500300808070656030090341c018126008110700f05c276030031d81c27412600c02020420902760401c0181205c2760300344808070066030020201c091116
  | 6, 2, 1 => 0x30030081c1ed0f6030030081c03c006030034601c0181260311700808070066030020700f13817603003008113f80f6030034580d020066030030091502006603003020102248860201c06c2407827603003020240dc15603003008080702f603067008080ac066030030085009012603003008080587b60300300806450126
  | 6, 2, 2 => 0x30b60086002018600c290201c018156030030081103c906030030341c060126030090081c090126030600201007024603003468020580f603003008080b42460300302010244066030020201c018496030080401c0901d60308c008081640660300307006048cd600919020070181b600cd30a40807006600ce300808070246
  | 6, 2, 3 => 0x85a01c0606c12603003020590181e600c020709604827603003008be07053600c020707b1982760308c02010070656030111141c03c1761dc030091d01812603003114080580f6030021080606c126030020441c03c7d603003034110700f6030090081c1ec12603003470020201860311b0080807024603003008080b8246
  | 6, 2, 4 => 0x3057008080702460309c008110700f603003344080702460305700808070706030030340603c376030110700f078176030030201603c1e603003020420901e60300347c08070066030020442b03c1760300317c0807080603003008080711e600c020a41c03c126030100ac0604817600c020a408070dd6030c000808070066
  | 6, 2, 5 => 0x30030201c090a5600c080700629c276030fd00808070806030020201c1441760300348808070066030030080f0dc4e6030032d802060126030080ac1b0901e600c0207006049216030572d80202006648003008080702460300331808070066030020205001817603008070653801e6030030342b01866603003008111680f6
  | 6, 2, 6 => 0x120031140807006600d250080810806603124008080701b61dc030341c0181260081c100060482760300218008108066030020201c061236030030201c1881e600c450201c09027603002020420181d6030030f01c0180f63a0020202b0181d6030030c008058066030990201c0181e6030520201c0901760300304410070436
  | 6, 2, 7 => 0xc00c1302024512003008080ac06600c9a070060482760303520c1c018aa60308600808108066024540201c01827603002045270701b6030030082b258126030030082b1ec66600002020010181b50305f0201c09017603002068080580f60300304c08018126030031f8110700f6030030444503c376030020201c498066
  | 6, 2, 8 => 0x378020201c0181b60300302010224186030020201c0192a603003008082e4186030020201c019296030084a01c0181d6030030440f0dc1e60300304c08018386030031500809037600c024640801c0661c40300808070246120030201c0181e60308f00c020202d6030031bc0807065603002020eb0181b6030030707b1981e6
  | 6, 2, 9 => 0x3069070060481e60308c0201c0901e6030090080801837603002020b906094600c0216807018126030030202b018a760300317c081081860080807006074276030450700606c1260300300842018126030020201c2081b60300807006204176128020201c018276030020201c10c1d6030030201c0192b61dc030081c090126
  | 6, 2, 10 => 0x50030342b01812603009008080700f6030020201c178176030020441a03c3760300804016018176030030341c0192e60301c100060481e61200206808070066030030c0110700f60300d0201c090176030020ac400181260309a0201c0181b6030032d8020208060081a0201c09027603003114080ac2460312d008060dd2c6
  | 6, 2, 11 => 0x30033380807024603003009320700f6030f9008080702460304a11408070066120030081c03c4e6030034c408070066008290201c06c246030030341c194126030b10081c090126030030713003c156030034bc1c018126030032682b01812603009150080ac0660300232c0807018603003328080701860305731808070066
  | 6, 2, 12 => 0x304a0201c0181e6394030081c01812600d36008080ac24600c020200103c2460306e0201c0901760000c00c020700450300807006078ff60304a008080ac0660300900808108246030030201c275356030ac0080824406600ccf07006048276030034d008070066030030080801933600c0202042004246020100701b090276
  | 6, 2, 13 => 0x3003008061101260301a0201c0901e6030020207d090376030032c0af0181e600d3a0082b018126030030340809037600c020a4081080f603002068080ac246030031f8080708b603139008081a42460300207006049386030034dc08070756030020202b0181d6030ac0341c0181260301a11408070246050030082b090126
  | 6, 2, 14 => 0x30031f81c19412600c0d0a408070066030ac0081c090126030110401c03c17603003020100580f6030031141c0181260300302010108246030031140824c0661200300808140066030030080807082603009008080706260313b0080810806603003420080702460305f0201c018c9603003020101640660307e0201c090176
  | 6, 2, 15 => 0x300333c2b018126008081080606c2760300307024048156030030700603c3e60300326808070066030080402b06c24603003020930181e6030020201c01858603003008b00193d6030030f008070246024020201c090276030024f01c018126030020201f0186b60a4450201c018176030080401c194e060300809037078176
  | 6, 3, 0 => 0x50403008080700660300302010070626030032ac020580f603003114160181260314000808070e06030034fc080702460304a0081c03c4e60a40807006078176050020202b018176030031080603c15603099020100700660305c0081c018126030024f80807024603003008081645e6030031b80809037603003020e70709d6
  | 6, 3, 1 => 0x314600808070246030020202d0181b6030030401c1ec66623c03008080040f6008080700605ca0603003058060481e60300303408514066030020201601858608c020202b06c24600c020a4080707b603144008080700660300350c1c018126030020201c019426030080181b0dc15600c020a408070246030f40081c018126
  | 6, 3, 2 => 0x30540201c0901d600c1c0180f05427600003008110040f503009008080ac246030031341302006600d1a008290700f6030730080807006603149008080700660300220c1c090aa6030020201b0dd4860300300808071476030030441003c376030b10080801837603099008080705e603009114080702461200302010070066
  | 6, 3, 3 => 0x30101a41c0181260308c0201007024637857008080700660314b00808070066030b600808018c96030081080606c1e600cab0080800406603003008085142460314a0080807024600c29114080700f6030020201c090c960304a0080814006600c9e0080800406603003008b0234246298020201c018176030090201c0901e6
  | 6, 3, 4 => 0x30020201c019116030020200f0dc1d6030030c00809037603010070400181260300218008070516030020441c06c0f6030520201c0901d600c290201c03c1e6480020201c0181b6030030201c4c14c6030020201f0702460000c0080807049503002044690700f6030020701b06012603002068160181260308c36808070066
  | 6, 3, 5 => 0x3003020060dc15603003008af018ec60300300850018126030020441606c0f653803008080700660314d00808070066030350201c01817603003008081646560306017c080702460300d0701b0901260300334c0801837600c300a408070066030031501c090126030020441c03c5860300d1680606c126114080700606c276
  | 6, 3, 6 => 0x2c4020201c090276030090081c018126030021681b0901262100220c1c090276030025480807024603003008085440660300300808540066030020201c0601d60341c0181205c27600829068080700f6030030081c14412653c030081c0181260304a020100700660000c04c080181b5030080401c018ff6030030ac0603c156
  | 6, 3, 7 => 0x30030080807155603003008081e4246030030201c0903e60300300808071546030020201c06c8060300317c1c090126030030080854c066030022a41c03c17603099008080706560000c00c080180b5030860080807018603003114081080660301a02010070246030032c0102bc066030031bc080702460308c00808108066
  | 6, 3, 8 => 0x30030201c018a560a4080401c0181760300307006048816030020201c090856030030201024c06603002070063801260300d070061f4126030030d40801837603057008080700660305c0080810806603003020420181e603008040240dc17603003558080700660081c0901205c276030450202b0181b6030020a01c018aa6
  | 6, 3, 9 => 0x8080040606c0f60300300808564066030030341c09012600c020444203c276030b10201c0901e600808108010181b6030030081c10c0060308f0341c06c126030b1008080ac246030020201c06c8b6030030345a01812603084008830ac246030030341c0195860300207018250126031570081c0181260300d0ac06048176
  | 6, 3, 10 => 0x300315008018376030020ac24048176030030201c060cd60300300808108886030020706506c12656c030080807006600c080702405427603002020061ac17603003034420180f60300317c08224186050020ac0606c12656803008080ac246030020680810806639403114080700660300304016018126030020707d090126
  | 6, 3, 11 => 0x308c1f808070656030020204206c18603003008080715d603003008110b40f61dc030081c018126030034200807082600c02020260180f6030090201007024603002020060dc61600ce3008110700f6030030085a0901260301c090120781760300d0200606c376030030084203c4e6394030201c0181e6030030215c018156
  | 6, 3, 12 => 0x300202006240176030030081107004600c29020100700f60303c0201c0181b6030030348d0700660300207006049606030030080807080603003044451080f603003020061101e6030021081f018126030031480801837603008040420181b63bc03008080186b603009008080715f6030031b81c090126030030095e0700f6
  | 6, 3, 13 => 0x30020201c0183b6030030202b090156030020201c0196260306300808070246030020201c1941d6030030444203c1e6030020201c250806030031f81c0901260300d0201c018176030ac0201c0901e6031610080807006600c0204408004066030020201b09037600c0d0700603c2760301c0181b048156030020201c194ff6
  | 6, 3, 14 => 0x30020201c1c0176030030081c0100f600811020070181b603086008080706562840300808004066030030080810851600cab008290700f600c291141c01812603003090370481e600c0251406048276030020701b049486030b32c81c0181260300300808070006030b10081c018126030020201c31163600c020700f138276
  | 6, 3, 15 => 0xc540201c090276031650080807018603003008083f80f603002018370481d6030020201c090bf6030020441a1080f6000020200107c06503008070060541d603003368080705e6030020700604964600c29070060481e6030020201c2b817603003008082e424600c111141c03c276008290201c0185860300900808108066
  | 6, 4, 0 => 0x80801c0606c0f6030020181b5981260300202016090176030020700f0481d6030020201c3741d600c0207006048a06030022b40801817600c020205001827603045020060dc176030030c01c090126030031141c03c4e6030020201c019066030030342b0180f60300303408018376030022c08d0181b600c110700f078276
  | 6, 4, 1 => 0x300307006048c86030020201c0bc1760300232c08070246030030700f1381e60300334c0824c06603009008080704360300332808070246030090080814c3760300302010108066030030082b03c4e6030030201c01968603086008060dc12603002020a401817603003008be0715f60301a114080580660300359c08070066
  | 6, 4, 2 => 0x30031b808018376298030081c018126030080701b0601e60301a020160181e6030030216b07006603002020420609465a803008080ac0664b402070064b0276030030f008070066024020201c018276008290681c018126008081681b090276030033301c0181260300317c080706260300334c1c0181260316900808070246
  | 6, 4, 3 => 0x3003008080716f6030030f008058066030030442b03c1e603003150080ac2465b803008080ac066030ba00808070066030b102010070246030022f81c14c176030031140814006603003008080716d600c020216c0ac2460300207006048e96008110681c03c27603003044450ac0f60000c00c36020065030024f808070066
  | 6, 4, 4 => 0x301007024048176030c60201c018176394030201007006600c02044420040f6030022a41c03c1d60300911408070066031460080807006603003020500181e60300300808164246030030080807171600c020440801c066008110a41c06c0f6030020681c03c4e6030030080822170603003328080702f608c020202b0181b6
  | 6, 4, 5 => 0x30030341c25812603009008240dc126030030341c1ec666008080707d090276030031f80816406600c0d0201c090276030080700606c3e60300336808070656030090201c0181e6030090201c090156030030341c0906660312d0082b0192c60305f0700606c12603009008080ac06603011068450700f6030030d41c018126
  | 6, 4, 6 => 0x30035d80807006603003008be14c37603009008085d43765d0030080800406603003114080701860308c0201c018816030110681c03c1e6030095cc0807024600c02020070180f603003008065981260309900808070246030020204201972603003008fc018126030020441a0ac0f603003020100184460314a00808070066
  | 6, 4, 7 => 0x30020201c01979600c6e0201c090276030030f0110700f6030991f808070066030020201c0183d603003009780700f6030031541c01812600c020205a09027603003044101080f60201c0901e05c2760308400883108066030ac020100702460300206808140066030520201c0181d6031770081a0700f60307e0201c194e06
  | 6, 4, 8 => 0x30032c05f2bc0660300900808070886030020700604861603008070182501e60300d0704001812603002108060481760300d0700606c1260308c008080705e6030031501c018126030020201c0197a603003040240dc12612003008080702460300d1a41c018126008081081f01827603002020910181b6030030085003c4e6
  | 6, 4, 9 => 0x30020204203c1d62c4020201c018276030030201c090a765fc030080807006603009008080717e6030030201c1781e60300254808070066030021686901812603003008085f4066030031481c018126030030217c070066030020202b1f424600c290401c018126030020201c5ec1b603003034080ac2460201c0181b054276
  | 6, 4, 10 => 0x30032f81c090156030020700604874603003008061ac126030031d80807075600c020ac063d41260300207040090126030ac00808108066030080ac240781760300300808061706030020701b090126030f300808070246030080706506c1e6008080701b5202760300206808070186030021a41c09012600c110401c03c276
  | 6, 4, 11 => 0x301a0201005806603139009810181260300304c110200660307e0700606c126030081081f0181e6030fb008080702460308c1f808070246030032681c09012603003020420181560300d18008070066030030401c03c4e6030031b8080ac2460300d0201c0181d60318000808070066030020441c06c436030030201c0183e6
  | 6, 4, 12 => 0x300606c370481e60300202184070246008080700f0742760304a0080807024603003020160183e60300914808070246030020441f0700f6030020201c090ff600c300201c09027603002020eb018176030020201c195836030080ac0606c1560308603408070066030030201c0198260000202001018175030080401c06c186
  | 6, 4, 13 => 0x30020202b06d486378020201c018176030020201c1ec1d6030030080624012603003044100ac0f603002020891a4186030b1008080ac066030090080803c3760300218008070706030032bc1c018156030020201c0901d6030020201c1953860304a008080707b6030030098501812603003008080585360000c00828070065
  | 6, 4, 14 => 0xc080700605427603003020101400660300304c080180f60307e0201c018ff603003070061981560300917c0807024656803008080ac0660304507006048176030034141c01812603003008b02bc24603002070061f4126030020201c019866030020208906c186030020201c20817600cd30201c018276030b10201c0181e6
  | 6, 4, 15 => 0xc450201c018a06030030085a0181260309c0081c018126030030080862406603009008080701860300300909060126050030202b0181e603057008084240660300326c080700660309a0201c018176030022b588020066030090081c14c126030030080861c066030031140807065600c02020210186463940334c08070066
  | 6, 5, 0 => 0x30030080805864603086008ad020066030030081c2b812603002180080702f6030031b81c018126504020201c018176630030080807006603008018370781d60308f0081c100126030030080824c24603157008080705160300303416018126030020201c3101b600c020218b018a0603009020100700666280300808070066
  | 6, 5, 1 => 0x318d008080702460300334c080ac0660300903408070246030030441c03c3e6020100702405c276030030fc08070066030080700f0781d60a41a1140807006600c0807006078a060300300811070436030020202b03c1d603011068100700f6030031bc110700f6008290201c0901760300333c1c090126030030c0080ac246
  | 6, 5, 2 => 0x298030201c0181e6031910080807024603003008161ec12603003008a4018126030030202b018156030020201c0199060a41a0201c0181e60300300816090126030630080807006603003008ad01812600c020201c0198f6050030081c19412603003114060dc12600c350201c018276030020201c01923603003008080718e6
  | 6, 5, 3 => 0xc3c0a40807006603002020590181b60081a0201c018a06030020201c03c586030030201c090cd6030034580d0181260300900808168246030080401c060946030030081c0bc12603003020a3070066031570080807018603003268080183760300206808070656030030081105843603002020060dc586030030341c019926
  | 6, 5, 4 => 0xc540201c0182760300202089060946030080401c1941b6030090081c5d4126008081680706c246030030080864c0660300317c08108066030020201606c0f62100300808004066030020204206c246008080041f0180f603003020100705e60317700883070646030c618008070066008081080107c066030091b808070246
  | 6, 5, 5 => 0x310200811070bd6031960080807006603003021950700660300300808070c460300207006048c263bc030080807006603002068060dc1260080807006184276030030d4080ac066030091f808070246030022a41c019946008081080605c276030030c00824c066034080700606c276030080402b0901760300d0700606c666
  | 6, 5, 6 => 0x30020707b06c666030020202d018176008080701b09027603003034be0702460300202150018176030020201c01997608c020202b0901760300801837054176030020201c061606030080404207c06603009020240dc1e600c520201c01827603140008080701b6030020201c06c626030020204207c1860300336808070246
  | 6, 5, 7 => 0xc02020010184360300900808070656030840088307018603002020420187d6030020441b03c376030030340810806600c020216c0ac06600c02020061ac2760300207096100126030100181b0dc126030020201c664066120020201c0181b6030020707b1006660319800c13020066030030700f0901560306700808070066
  | 6, 5, 8 => 0x5003020100ac06603003034af070066030030080866c06603002070180481760308f008081081b60300810806078176030020202b0186160302a0080810806603009008080719a6030090c0080702460300d0202b0181b600c1c09012078276030032681c1ec66603003150080ac066030b1020100700660300335008070066
  | 6, 5, 9 => 0xc0d0201c018276030030201c194816030090201c018156030030341c01866603008040060dc1d603008070062941760081c0181207427600c020205a01c246030020201c194e0603003008112e40f6030020441c03c176030450201c06c2466713a0081c0181260300300808108246480020201c01817603003148080ac066
  | 6, 5, 10 => 0x300807006078746218020700604827603003020061ac1e60300d07024048176030031f808108066030095cc08070066030080401c03c1d6030990080807006600c080401c018a0603002020c3194e060309a0700606c1266780300808070066114080700605c27603009008060dc126030036741c018126030081a41c0901e6
  | 6, 5, 11 => 0x300300808070046031a1008080700660308f00c1c03c156030030201c0601560300935c080702460300232c110700f603003008081082f60a41a02010070066030020201c019a060000c04c08018175030030ac240481e6030030341c0199f6030020441603c176030090081c03c126024020201c14c2760300900808070dd6
  | 6, 5, 12 => 0x30022c0af0181b6394030080807024600c020a408070536030022c0692bc066031a3008080702461200300808070066030ab0081c03c1d60308c03408070066030031140801890600c290201c0183e6030030081c2581263780218008070066030030081c1ec66600c6e0201c01827603003688080700662980302010070066
  | 6, 5, 13 => 0xc020640839c06603060070060481e6030450202b01817600c022b40801827603003034080ac06603003008eb018126030020201c061a56690030080807006603003020062401e60301c018120781d6030034dc1c1d4126030020201c200176030020201c0913860000300801018125030020ac060481d603052020060dc176
  | 6, 5, 14 => 0x30030081c2081260311b008080709d60308c00808070ae603009008080ac536030860082b018126009a90201c0181d60300349c1c018156504020201c0181d6120030080805806600c02020a40182760300300808071a8669c03008080ac06603003034240dc126030030c0081080660300300808090446030030201c019a66
  | 6, 5, 15 => 0x30031b8080ac06600c020a408070646030030f01c0901260240207024048276030840088307065600c0807046018156030032f81c01815600c0d0a41c0181260305f0201c06c1860300300808019aa60000201c0606c1250309200808070246030f403408070066030090201c14c1e6030ba008082440660300311408070246
  | 6, 6, 0 => 0x8080040603c1760300d068080700660300300808071ad60300900808071ac60305c00808070246030020201c019ab6030760201c2741b60300206808018906030030201c2b81e6030032681c01812600808108010181761dc03008060dc1260300207006048586030020201c22c1760300902010090376030030201c1c01e6
  | 6, 6, 1 => 0x300d020060dc17600c020a41c090126031b10081c018126030f900808070c460304a00808070066030091480807006603002070650481760300315408070186030020201c06db060300300909019af6030020580606c12603003008086b80660300311408058246050020ac0604817600c022f81c14c276024020201c5d4276
  | 6, 6, 2 => 0x12003008110700f60300804042018176030030201c0bc1e600c02044080040f600c02020010186b60300202042060176030030341c019b3603003020a40181e600c100702404827600c020442907043603003035450181260300300808071b26394030c00807006603003020160901e6030080700606ccd600c020a41c1ec126
  | 6, 6, 3 => 0x3009070240481e6008290201c06c0f603002020160181d6030036e008070066030090082b090126030020201c019b760303c0201c0181760304a008080580660308400c13020066030020201c145b666d40300808070066030730081c0181266d00c00cad020066030020b80606c126030030341c03c2460300917c08070066
  | 6, 6, 4 => 0x30080701812503009008081080f6030032f81c14c1e60300206808058246030030201c19415603003008086ec066030090080806c376030080406907024603003008be0ac53603009008080ad7560301a114080183760300300945090126030036e802020066030020205a06c1866e403008080700660301c01812054176
  | 6, 6, 5 => 0x305f0201c0609460300903408070066030030402b09012603002070060491160300207006250126030036f01c0181560300807006078c260301a020060dc1e6030840d483070066030080401c01874603003020100186b65b8020202b018176030b60080806c18603002021500181d603003008080606b6030da0201c0181b6
  | 6, 6, 6 => 0x30022c08d01817603003460080700660700606c120782760300301837048156030036f4080700660303507006048176030030f0080183760300300808140246030fb008110700f6030030081601812608c0300808070db6030fd008080701860301c0181b03c1560312d0341c0192c600c02108060482760318d00808070066
  | 6, 6, 7 => 0x30020201c0607d60312d0081c0912c6030091b8080700660308f00c0d0700f60300303408070186030030082d018126030020441c03c1d6030021801c060126030030201001890603010070060481d600ce30081c018126024020201c03c2760304a008110700f6030030201c018cd608c030082b0901260300900808168066
  | 6, 6, 8 => 0x300807018078176030090201007053603086008110700f603003009c00700f6031bf0201c0181b603177009270701b60311b0081c018126030030082e01812603002020420181b6031be0080810806603008070062941d6031760201c01817603002180110700f603009008080707b60300202069108066030600401c018126
  | 6, 6, 9 => 0x3009020060dc1e6030030081124c0f603003035270700660300302010070ae60300336808070066030030201c090816030020201c380ae603003008087050e603003020100707060201c0181e074276030020201c3802460300220c060dcaa603003108060481e603009008080582460300300808168186030091f808070066
  | 6, 6, 10 => 0xc4507006048276030b6008080609460300300808061c36030090201c03c1e603003034be0700660308a00878070246030520700604817603009008080ac0f60308400878070246008110a41c03c176031570080807024608c020202b0181760300300808071c260302b0181b0481e6030020201c12c066480030081c018126
  | 6, 6, 11 => 0x509900808070066120030f00807006600c9a0201c0182760305f070060481760080807006160276030021800807080603009008be0705360300302010290066030020205a1941b6030030201005824603003008083f0dd603052020060dc1d603003008ad020186030030700603c1561dc03034080700660308400c36020066
  | 6, 6, 12 => 0x300300808071c86030031f8080705e600003020010181e5030080ac060781d60300d0181b0dc1260300300808071c76030037181c018126030030081c7141261c4030081c018126031c400808070066030090c0080700660000c00c13018125210030080808406603003020100702f6030520201c03c1d603008070060f8176
  | 6, 6, 13 => 0x30030081c200126030032f810070536030020444206c0f6030020201c09160603003008082242f6030090201c090a560307e0201c1941b6030020204207c246030036fc0807006603003009c901812603084034830700663a003008080ac066030090401c09012603003008be0707b60308c008080708261dc0300808070246
  | 6, 6, 14 => 0x30080401c018c260301a020100183760081a07006048276030080701b090156030031142b018126030450201c018586030030201c2081e60300304c080180b603002020910181760308c070060481e6030020701b1e8126030f3008080707a60300202042018946378030201c0181e6030030c0080701860300300808728066
  | 6, 6, 15 => 0x300300808071cb6030020201c1947d603003034080706560300807006078586030b100808070246030034bc080700660201c0181505c27603003268080ac06603003020060dc3e60240807024078276030020202b01858603045020160181b6030033180807018605003034080ac0660300d070060481760300206c240dc126
  | 6, 7, 0 => 0x304a0f008070066031a30080807006600c021080101812603002180081081860401c0181b04827603003035bc070066030030081c22c12600c022b419020066030022e008070246030080580606c1e6030020201c06dcc6030f90081c0181260300935c08070066008290700606c12600c29114080702460300915008090376
  | 6, 7, 1 => 0x3003008080584360308400883290066030090081c06c1260301a1141c0181260300d0700606c0f603003008081686560309c0080807065600c020040603c126030ac03408070066030020201c09164600c290201c0901e605003008080ac2460300207024048176030031d808071b060300807065078176008110701b03c276
  | 6, 7, 2 => 0x30034201c018126030080401c060176030730201c0181e6030020201b0916660307e0700604817600c020201c090a060301a070060481e6030020187d0dc126128020a40807006603003034060dc126030020701b03c4e6030020682b018126031390086901812603084008830702f603002020240dc1d6030020441c10c176
  | 6, 7, 3 => 0x829068080702460300828c1c018176030111141c06c0f6020100700607427603003008111080f6030090081c10c1260300334c08070246030030201c090c86030030404201812603092008080700660300300842060126030080ac060541760300273440018126030090202b0901e60308600808090376008290201c0181d6
  | 6, 7, 4 => 0x30110701b03c1e6030020201c090e960300202089060176030020442b06c0f6030100ac0606c126030520201c0186165a8030082b018126030030201c090156030b1008be07053603009020100183760308f0081b0dc126030030f01c01812603009338080702460240207006048276030060dc12078176030030081c018006
  | 6, 7, 5 => 0x3003008b0019ce6030020201c310176030030081c5c4126031760201c0181d60308400828070066030020201c06c516030ba0081c01812600c020a41c0181260300350c0807006600c0810806078276030022c06023406603002020500181b6030b134408070246030030081110c376030035cc0807024603009020100700f6
  | 6, 7, 6 => 0x30020201c019cf6030030202d0181e6030090082b018126030600201c0601e60305f0201c06c246030df00808070246030030d40807024639403008110700f60000302010004065030080402b0181d608c030202b0901e6148080700605c276030030341c0180f6030030c008070656030092ac020700f6030c000808070656
  | 6, 7, 7 => 0x30020201c019d36030020201c748066030030081103c446378030080807018603003009cd01812603003009450181260300300808091666030037440807006603003008083f0246030090081c03c5360300207006048c9600c0d07024048276030030081c03c4e6030020201c019d0603009070060481e60300300808108806
  | 6, 7, 8 => 0x1200300808750066030080700606c8160308c008110700f60300302010070826030020201c1254860308c0401c0181263780302010070066
  | 7, 0, 0 => 0xc00c100ac0604980c034080700606c127030080401c0182405dc0c02402020830702477580c008080702405dc0c0240204408070247030760080807006185c0c2d8020201c06c7a703003008080700675dc0c2c060020100700670000c00c111141c03d9d603003008080708b70300300808070063d5c0c23c030201c03c1e7030022c0600201c061c0c7540300808070067
  | 7, 0, 1 => 0x7580c1f8080700605dc2303009008080700677680c00c020201c275c0c00c0276408070067030022c06002089019dd8030020201c06c2470300900808018240ddc03008110a4080700f70000c00c020205001980c00c020701b0901277580c00c0207065049c0c00c9e008080ac0670000c00c110700f079800030031500807024603084008080181b0ddc0003003008110ac0f6
  | 7, 0, 2 => 0x31dc00c02020060ddc030081c0181205c277030032c01007006049ddb0300300808070247030030212707006079c03008080700619027703003008b007018049c000300300808070516030020205a0181b049dd60300342008070067030020201c0193505dc0c5d003008080ac24721002020830700609dc0c1d8020201c06c24703057008b00201c019c0c00c02021270ac067
  | 7, 0, 3 => 0x30030085d07006049c0003009008080700660000c008081681b09180c00c020202b0185376d00c00c9e0201c019ddd030020201c0187d7030020201c06c24049c0c008cb02089070067030b6008080702405dc0c00c11020100702477740c00c0d0201c019c0c00c022c0110700f70300900c540201c091c0c00cc60080807006703009008080700f091c0c00c0207006274127
  | 7, 0, 4 => 0x3003008087801c019c00030020441a0700f603139008080701b091c0c40802020830700670300277c081a41c019c0c0081c01812198177030030081c10c24049c0c008080ac0605c1d703002021de0700605dc0c00cbe0201c0181e703002020420181b03dc0c00c5f0201c018127030030201c01853079c76008080700605c2770000c4b402070064b180c00c022f8080ac067
  | 7, 0, 5 => 0x30030080807006785c00008080702405c2767740c23c020201c06dc0c00c020201c018a8700c020707b0181209dc2303003020100700677740c00c020205a019ddd0309c0080807006703003008b022406049c0c00c08040060903777740c0201c0181e05dc030081c018240482770300277c080700606dc02044080700606c2770000c00c5f0201c0918020201c0181205c277
  | 7, 0, 6 => 0x300300808018374d5c0c00c760340807006703003230020201c195c0c00808070066501d703003021c107024079c00030030201c0188167581400c020201c019c0c008080700606c4e703003008083ac06791c0c00c080401c03c24778c0c008080700606dc0c00c02021e207024703003008600201c091c0c210030c01c018127030b017c080700605dc0c00c020201c0901d7
  | 7, 0, 7 => 0x30030201c01864079c020201c0181b03c277030030082b0181205dc0c008080700605c587030020206907006091c0c79c020201c0181770000c00808070182519e6030030201007006703003008112f81c091c0c00c020202b01864703002020e70700605dc0c19c020201c019357030840080820c2b019c0c2ac02020060dc1777940c008080700605dc0c008082341c0181b7
  | 7, 0, 8 => 0xc00c0d0201c09180c008080707b0181b703003008b00201c201c0c0240302010070067030032ac020700f091c0c00c020208310806703076008080ac0605dc0c7a0021800807006703011114080700606dc0c00c0204408108067030762180207006049c0c008080700606de47030020201c0181b091c0c00c020201c018db7030020201c0187d049c0c00c0d0201c018127
  | 7, 0, 9 => 0x3008070060481e05dc0c00c020ac0609012703002044080ac0606dc0c00deb008080700677600c00c020201c091c0c008080ac060481770313900c0d0201c019dea03003008080702470000c00c020201c17980c00c080401c019e970000c00c080401601980c008080707b1000670000c008080707d09180c00c020201c090aa7030020201c0184305dc0c00c0201837048667
  | 7, 0, 10 => 0x3177008080700606dc0c00c0207006049947030030707b01812079dd60308c02010070067031ec00c020201c019c0c2840300808108067030030081c03c2414dc0c23c020201c06c1270000c008080ac2405d80c00c020ac7b018127030030080816806049c00030020201c1941b6030030081c03c12199c0c00c1c018240481e7030030080807006561c0c044080700606c1e7
  | 7, 0, 11 => 0x30030080839c060ddc0c00cab0080807051723c030081c0181209dc00030031b808070246030037a00207006049c0c00c02044080704376d00c0081c0181b049c0c00c0202089019e9703003008081080603dc0c00c02070065c01270000c00c020205a09180c00c02044af070067030030080807024049c0c00c02021ed0700676d00c1d8080700605dc000300807024078176
  | 7, 0, 12 => 0x308f00c080401c03dc0c00d1a00808070dd7030080700606c0f079c0c00c027041c018127030031f80807006049ddd030030c008070067030092ac020201c019c0c008b00201c090177030020202b0181b03dc0c00cb6008b0234067031ee00c020201c019c0c00c76008ad0200670000c008081081f01980c00c086f01c0181e7030030081107006199c0c23c0302010018377
  | 7, 0, 13 => 0x3003020060dc12079c0c024020201c0185377c00c00c020441c03dc0c00c020201c0184e70313900c020200670dc0c7bc020201c0181770000c0080606c37049800030031f8080702460312d00c0d07006049de303003008080700670300300808018430ddc0c5d009008080702470000c0201c0181b05580c2d8022c0080181777680c218020201c019ce500c0204408070067
  | 7, 0, 14 => 0x6d00c0080807006075df3030090080807024703003008b002042061dda030030081c018127000030a4450201c01980c008891a41c0181270000c00c0809037079800030020201c06d48603002464081680606dc0c00c0207006049f270000c00c110401c03d800030b10080807006603009008be0201c019c0c00c0d070060481570300336808070067c5c0c00c0d02109070067
  | 7, 0, 15 => 0x3003021270401c019c0c00c020201c1ec067030037d4020201c019c0c00c020201c018ae7031f400c020201c019dd6030031bc080700673a00c0080807006075c8400c020201c090277030022241c0181b049c0c00c300201c018aa7030f3008082241c019c0c00c020201c1c00670308f00cab0081c03dc0c00cab008080701870308c008110201c019c0c4e403008080702f7
  | 7, 1, 0 => 0x3003268020201c019c0c7bc0332808070067030030208907024079c0c23c03070060481e703002021f70700605dd9c030020700606c1270300300808070241c9c0c00d1a008083f0067000030a4080700607980005003008080ac0660000c0081c0181205d80c23c030082b018127030030080805806139c0c4b4030081c09012703003008087d81c019c0c008080702405d487
  | 7, 1, 1 => 0x30030080805806091c0c5dc030080807006703003468020700603dc0c00c020200603c44703003008060dc124b1c0c4080300808070247030032f8080401c019c4803003008080700670000c008080183707580c00c300201c018127030031d9f90201c019c0c00c080401c01853703009008087041c091c0c00c023e008070067030030081c0180f7e1c0c00c0202109070247
  | 7, 1, 2 => 0x300300808070060bdc0c00c450201c0180f70000c008080181b59980c00cab009270700670000c008080700f07580c2cc030081c0181270308400c080700629dddd030080401c0181770300300808070067e9c0000c020201c018a060306700c020201c019c0c230020201c0180f7030030444502016019c00030030c00807024600c020201c06c2409dd9c030030201c0901e7
  | 7, 1, 3 => 0x3003009df0441c03dc0c5dc03008080580677980c2b0020201c019c0c7e4020201c090177000020a41a0201c01980c00cab008be070067030030440805806079c0c00c081081c0181e77f00c00c020201c019c0c008082241c0181d7030840081c0181b049c0c008bb0200606c37700c020442907006049c0c21003044100700677ec0c230020201c019c000308600808018376
  | 7, 1, 4 => 0x312d008080700605dc0c218020208907006703003009ff0201c091c0c210030201c0901e7030020441a0201c019c0c170020201c0180f76d00c00c760201c275dfe0300300808070067000a600c020201c01999c030020201c0181d77580c00c0d07006049c0c00c020201c019fd7030090081c01824049c0c00c08041c107024703003008b0224af019c0c21003008080ac247
  | 7, 1, 5 => 0x30030080807065381c0c00c024640816806703003008110700f139c0c00e020080807006703003008110700f05dc0c008b00201c018c970500c00c0d07006049c0c00c022f81c0185370300900808070065d5c0c770030081c0181270317400c0202042019c0c00c020201c01a01703009008081e01c019c0c00c080401c0186477580c230020201c195c0c00c0280008070247
  | 7, 1, 6 => 0x3002021de07006075c0c0201007006048177030030080807006439c0c00c020201c43406703003470020201c091dd6030030081c090127030020441a02016019dd6030030201c1941e7030840080807006075e03030030080807024703003008080ac1b091c0c00c0202089704247030032f86e0201c091c0c00c08070063b01e703002044080183705dc8400c300201c018277
  | 7, 1, 7 => 0x500c00c0207024049c0c00cb00201c0601e7030034d8020201c091c0c00c0d0201c018667030ba0080807006811c00030080401c090176030030401c1ec06049c0c00c020441c03c24703002068080700603dc0c26403008080700670308600808070064d5c0c00cb60341c018127030030401c01824049c0c008110201c03c17703011020100700606ddb40300900808070247
  | 7, 1, 8 => 0x30030081c018124d5c0003009008080903760312d00c02020060ddc0c00c020201c01a07703003021bc0401c019c0c2c06017c08070067030b1008080700614ddd6030031f81c018127030020200603c3705dc0c81809008080700670308f00c0202016019c0c00df9008080903771d886008080700609dc0c00c020201c2200f70000c00c350201c01980c8140300808070247
  | 7, 1, 9 => 0xc760081c0181209dc0c00c022ec08018377030032ac020201c195c0c00c0d0201c019f8700c08070060901e09dc0c210030080824c067030080401c0181b03dc0c230020201c019f17030032d80207024049c0c00c02044081400670000c00c020200659980c5dc03008110700f703003008082bc1c091c0c00d3a0081c018127000030341c0181209d80c2ac0207006048177
  | 7, 1, 10 => 0x30030080807006821c0c0080807006060177030032ac026f01c019c0c00c08040060dc12703009008110201c019c0c00c020201c25812703003008080707b199c0c02402020890702470308400c300202b019c030080807006650277030030080807024199c0c00c022c00842406703003034b207006049c0c00cb0020890181e703139008082240605dc0c210030081c018127
  | 7, 1, 11 => 0x30020201c0181b2a9c000300d0201c0181b60500c008080700605dc0c00c021a41c01812703003230020201c091db408c0300808070247030ab0081c0181b03dc0c00cb017c1c0181270000c00c08040240dd99c0300900808070247000030081c0901209d80c21802020e7070067030030201c0181e7c5c0c024020208307006703003008110200f0ddddd03003070060481e7
  | 7, 1, 12 => 0xc00c0d0ac0604980c23c030401c01812703003008e707006049dd60300300808070c47030031d80807006791c0c00cab008060dc1277940c00c0207006049c0000c290201007006603003468020201c091c0c00c020201c2f4247030030081c10006049c0c1d886008080ac0670000c008080700618580c00c020201c091f87030840088307006191c000300202042018176
  | 7, 1, 13 => 0xc008081a41c09180c0080807040018127030030202b01824079c0c2100900808070247030020201c0181b049c0c00c02020830701870300900c540201c019c0c024020201c0180f7031e700c0207006049c0c23c03008110700f703003008110201c061e09030030081c01812708c0c008080701b091c00030031480807006603003020102241c091c0c008081a41c018127
  | 7, 1, 14 => 0x30034dc0d07006049c0c00c020201c018ff7030022c0600201c091c0c008080700670c177030038300d07006049e0b03003008080700670300303408070061d5c0c00c020700610c1270000c008080701b09180c00c020202b019947030020720a0181b049d9c03003020100702476d00c00c0202042019db40307621808070067030031d8020ac06049c0c2280900808070247
  | 7, 1, 15 => 0x30030440804016019c0c00c08040420700670000c00c020ac2404980c00d1c008b0020067030030340207024049c0c00cd8008080700670300303408070064b1c0c2d8022c0600200670312400c020201c019c0c00c0d2c01c018127030030201c01970079c0c1280300808070067030032680807006049c0c00c020201c0908b70000c00808070061d180003003008080186b6
  | 7, 2, 0 => 0x30032ac02020fc019dd6030030080816406703003008080700683dc0c00c087041c0181e7030030080807006839c0c21003020100702478340c00c020201c091c0c00c0206808070247030844b40207006049c0c4e403070060481e7030030081149c1c019c0c024020201c06c247031ef008600201c019db4030031d81c0181270000c00c1c0901207988f00c0807006078277
  | 7, 2, 1 => 0x30032d8022c006049c0c00c080401c018ec70000c00c020200624180003002070060481d60300300808070183b1c84008080700606c27703003008080903705dc0c00c022c0082bc0670300300808070244b1c0c00c020201c018827030030080822442019c0c00c022c01c090127030030f00807006139c00030080181b0dc1e603003840020201c019c0c00c02044be070067
  | 7, 2, 2 => 0x3002020060dc17651c0c00c020700684c12703003008080707a091c0c00c020201c01a127024020201c0182409dc0c7bc030081c0181276700c00c0202042019c0c020891a41c0181e77580c00c080401c195c0c00c02022110700670312d0081c0181b049c0c00c020201c018aa70000c00c0d0201c01980c00c0807006079f277580c0080807065381c00030021801c018126
  | 7, 2, 3 => 0x3003854020201c061c0c23c030202b0181e777003008080700609dc0c00c0202214070067030032c0080401c061c0c00c020700603c53703102008080700606dc0003009008080705367580c264020201c019c0c008bb0700606c127030030080824406811c0c034020201c01817700c020a40807006139c00030860081c01812603002021090700606dc0c020890700606c1e7
  | 7, 2, 4 => 0xc110a4450201c019c0c2100300808108067030020204207c0603dc0c00c020720a01812700c020a40807006091c0c00d09070060481e70000c00c020201c1c180c008080700619417703003858020201c195df0030031bc080700677740c46c020201c019c0c00ccf0201c018127030840081120c1c019c0c00c0202089018ec70300300808704065c1c0c2b002021bc070067
  | 7, 2, 5 => 0x30ab008080701b091c03044290201c0181e7030020441c0181205dc0c0080820c1c018647030030080805806049c0c210020202b0181b7030032c00804089019c0c008080700605cc9703003008b002089061de6030030080807024785c0c00c020201c019c0302010070060902770308f008080702405dc0c00c76008080580677980c23c020201c06dc000300300808070ae6
  | 7, 2, 6 => 0x300302010070067c5c0c00c028601c0181277740c00c020441c03dc0c00c02044080706570300300808070247a5c0c024020202b01824703084008830700603dc00030030080805824600ce31d8020201c019ddd030030401c0181275dc03008290201c019c0003003008ad0200660313900c020208d019c0003003114080183760300900c020201c091c0c5d00900808070067
  | 7, 2, 7 => 0x31dc00c020202b019c03008110201c018a070000c00c020201c0bd80c008080701b090537030032d802020067a5c0c00c0d008080183772ac020201c0181709dc0300808070064d42770000c00c02020a401980c02408070060901e7030030081c01888049c0c148080700605c1d7030030080820c1c195c0c00c02070060490f703003008081080606dc0c00c028641c018127
  | 7, 2, 8 => 0x30ac008110201c019c0c00c022a4080700670300232cb00201c019c0c470020201c0181b77580c0081c0181b049c0c00cca2c008070067030037e40207024049e03030020201c0181b703003114082241c019c0c009190201c0181b703003008116f01c019c0c47002020690700677cc0c024020201c019dd60308c00808070247030037a0020201c145c0c008be0201c06c247
  | 7, 2, 9 => 0x30030f0020201c019c020442906808070067030030080807006649c0c00c020201c01a1b73948400c020201c019c0c86803008080700670300334c110201c019c00030090081c0901260312d00c0207006049c0c008110700606c0f7030020201c01817521c030081c01812198277030020700603c1205dc0c4b4020201c018aa70317400c020201c061c0c0080807006374177
  | 7, 2, 10 => 0x30021681c0181b049e1d03003034080700670000c00c022f81c14d80c00c022ec1c0181270000c024020201c5d580c00e1c008080700677580c2307e0201c019c0c02402021c1070067030030440807006055dd6030030201c0901e703003020100ac06091c14030020700606c1275680c00c020201c091c0c23c030080809037703003008081080610dc0c00c020201c179f17
  | 7, 2, 11 => 0xc008080700630980c00c080401c0197070000c0081a020060dd80c008082bc1c0181b703003008080700687dc8f00c020a408070067030030080807006879c0c008080700605e04703002020692bc1c019c0c00c76008110700f7030030088301837049c0c00cab034080700670300204408070063a5dfb0300300808070657030030081101837049c0c4080300808070067
  | 7, 2, 12 => 0x7580c0080807006075c0c008080700606c6670000c00c100702404982300c020202b0182470000c00cc60201c01980c2ac020202b01817723c03020100700609dc0c00c020202b01935700c02020e70700609dc0c2b0020201c0180f7030037a0020201c061c0c2d8020700606c12703003008110700f049dd6030020201c018ff703003008110201c375c0c00c0288008070067
  | 7, 2, 13 => 0x30030080603c37049c0c00c028881c0181270322100c020201c019c0c00cb600808070fa70300300808018dd0ddd9c050030081c01812703002068082241c019c0c00c08041c107006703003008080702440dc0c7e4020201c018177030030201c0180f055c0c7a1570080807006703003278020201c091c0c4e403008110700f7030021800807006061c0c4e4030401c018127
  | 7, 2, 14 => 0x30034680239c1c019c0c008080700606df870322300c020201c3e9c030201c01812078277030030700604866079db4030030201c019357030030080849c1c091dd603086008080700670000c020100181b0dd80c00c9a0201c018667000020700606c1209d80c00c020ac06048667030030080801837521dea0300300808071c5700c020201c0184309dc0c23c02021270701b7
  | 7, 2, 15 => 0x30020201c018172a1c0c00c02464080700670300300808225c1019c0c00cbe1b808070067030b60080807006075c0c02010224690700670300300811020fc019c0c00c022f8080702470311a008080700606dc0000c08070240782760300302010070067c9c0c00c020201c0905377940c230020201c019c0c4e4030088901812703003008080700f521c0c5000300808070657
  | 7, 3, 0 => 0x308f00c080402b019c0c00c020201c01a2570322400c020201c019c0c00c02020e70ac067030030341c0181205dc00030020201c06017603003008110700603dc0c148020201c0181d77740c008080702405ddf0030020201c018177030030080801843111db40300900808070067030030081c01818049c0c020102241c0181b703003008b00201c189c0c008080702405c1d7
  | 7, 3, 1 => 0x3003008080ac0610dc0c034080700604817703228024020201c091c0c00e270080807006703003008088981c019c0c00c020201c195f1700c02070060492c09dc0c00c104241c018127030030085a07006049c000080807006074276030037e402020060ddc0c79c030201c0181e7030b100c020201c091c0003003008420181267940c00c0807006079c0c00c5504408070067
  | 7, 3, 2 => 0x30030341c1ec06049c0c00c02044160180f70000c0700606c1207980c2100202083070247030030222b07006055db403003020e7070067030032d802021c1091c0c00c080700610c1e703003008088a81c091c00030020ac0606c12603084008080183705dc0c00c0d070060901270310200c020441c03dc0c034020700606c1270322900c020201c019c000300900808018376
  | 7, 3, 3 => 0x322300c0207006049c0c5d003008080706570300300a2d0201c019c0c00c020201c019c570000c00c080ac2407980c00c020201c018667030030081c09012139c0304429020100700677740c2b00207006049c0003009008080700f60322c00c020201c019c0c00c0207024048177008bb0201c0181b09dc00218020201c018276030030202b01812079c0c00c020201c190247
  | 7, 3, 4 => 0x3002020420180f05dc0c5dc03008080706476700c024020201c019c0c00c020201c01a2e703002044080701b091c0c00c02070060492e7030020201c0901205dc0c008b00700606c1275a80c00c020201c019c0c0081c0181205d947030090201007006091c0c008110205a0181b77580c024020201c091c0c00c0207006049c3703009008082241c019c0c1d8020201c090177
  | 7, 3, 5 => 0x30020201c0181b1e9ddd030ba008080700670000c008080ac0607580c00cb00201c0901e7030032b0020201c091c0c4e4020201c09017703003008081e01c091c0c00c020201c018807030030080829006191c0c00c020216c0702470308f00c020201c14dc0c00c020201c0199f7030030081c1ec24049c0c00c5f044080700670300300808071ac03ddb408c0300808070067
  | 7, 3, 6 => 0x7580c00c080401c091c0c024b600808070247030020205a0181b03dc0c00c028c40807006708c0c008080700606dc0c00c02021bc0702470300300808070068c1c0c008080181b0903770300300a2f0201c019d6e03003008080700670000c00c02020eb01980c00c0d020060dc1270000c0201c0181e07580c00c020ac060492c70300277c080700605dc02044080700605c277
  | 7, 3, 7 => 0x30031d802020240ddc0003003008080708260000c230020700604980c0080807006138177000de00c020201c01980c00c02044081080f70300300808108061adc0c2280900808070067030020201c06c0f091c0c008bb0202b0181b70000c218020202b01980c210090080807006780c0c00c020441c03ddd603003368080700670317400c0201837049c0c7bc030201c0181e7
  | 7, 3, 8 => 0x30030080809037049c020201c0180f05c2777980c008080700606dc0c00c02044080189070308f00c0d07006049c0c00c020201c0188b72980300808070065c1dfb030030085d070067030034680202016019c037e4020201c0902770000c00c450700604980c008082341c01817703003008080180f1adc0000002020070181b50300317c080700603dc0c008b00201c0181d7
  | 7, 3, 9 => 0xc00c9a0201c01980c044450201c018177030030340820c1c019c0c23c03008080706470300204408070061f5c0c81803008080702470000c008080700616180c008080700605de47030020201c0182405dc0c009df32c0807006703003034110201c019c0c8cc0300808070067030030c00807006191c00024020201c0902764b403008080700609dc0c00e3200808070067
  | 7, 3, 10 => 0x30110201c0181e05dc0c00c020201c0187570323400c020201c019c0c008110202b018177030030081c01865049c03008290201c0181270300317c08070063b1c0003002020160181b68340c00c020201c019c03468e3008080700670308400c020201c061c03008bb0201c01827703009008080700606dc0c008080707b01817703086008b00201c019c031d8020a408070067
  | 7, 3, 11 => 0x308f00c020707b049c0c00c0204408070247030030221807006079dda030ac0080807006703177008080700605dc03008110201c03c2770308f00c0207024049c0c23c02044080701b700c080401c0181209dc0c00c02044081680670309c008110201c019c0000c020a408070246030034dc0207006049c00030020201c194176030038300207006049c0c00c1007006048667
  | 7, 3, 12 => 0xc008080b80606d800030020681c018126030037e4020202b091c0c00c020201c8d406703003008080701b061db403002070060481770000c2100220c060dd80c00c02044080707b7030020201c0180f1f5c0c00c0d0201c0180f7030030080801837139c0c00c08070062201e700003020100702409d80c00cb017c08070187030030080810806061dd60300300808108067
  | 7, 3, 13 => 0x312d00c0807006079c0c00c7e044080700670300304445020060ddc0c00c020441c03cbd7030030080851406049c0c0201c0180f0781777940c00c080401c019c0003009008080ac2460312d00c020202b019c032ac02070060482777580c0201c0181b079c0c008080ac0603c1770308400c0249c1c019c0c00c020201c03c4e70000c1cc020201c01980c23c020200606c377
  | 7, 3, 14 => 0x30032d80202042019c0c00c020201c03c24703003008bb0202b019c000300201837048176030032c05f02089019c0c2100220c89070067031e700c080401c019c0c23c020201c06c0f7030030081102016091c0c00c02020420702470300300808070066cdc00030080700605417603003008081680603dc0c00c020207b01837703003468020441c03dc00030090201c0901e6
  | 7, 3, 15 => 0x3009008b00201c091c0c5dc0300808018377031d500c0207006049c00030020441c06c0f603003020100ac06049c00030100700606c1267ec0c00c020201c091c0c00c080401c018437030032c00807006335c0c00c11020060dc1e7030030081c01812521c0c00c020700637412703003044450201c03dc0c00c08070060554c70300300808070068d9ddd030031bc08070067
  | 7, 4, 0 => 0x3003008088e41c019c0c02403008080700670300300808070243b1c0c5dc03008080700f7030030081c01812811c0000c02020420182760300300808070703b1c0c00c7e0201c0180f70000c00c080402b09180c00c020201c01a38703003044080700f079c0c00889070060481770309e008080700606dc0c00c02044080ac0f7030030081c018f5049c0c00c020201c01a377
  | 7, 4, 1 => 0x80700606c1e09d80003003020060dc156030020201c0181b14dc0c00c30044080700678e80c00c020201c019c0c00c0207006049af7030030200603c37079c0c00c088881c0181e703003008110681c03dc0c00cab0082b018127030020201c0181d2a1c0c00cb600808018ec7030032ac020700610dd9c030020700604817703002021270700606ddd6030020201c019387
  | 7, 4, 2 => 0xc008600201c06180c8ec0300808070067030030201c4c006055c00030080401c0181d6030032d8022c008061c0c00c020700610c5377580c00c450201c019c0c00df90081c01812703003008080709d091c03008080702405c2777740c00c0202091019c0c00cb0020100702470002300c020202b09180c4b4020201c0192c7030022f8080700606dc0c0081106808018377
  | 7, 4, 3 => 0x29803008082241c019c0c00c024c8080700670000c00c020202e01980c7bc0302010070067030840081c0181205dc0c7bc03008080701870000c024020700604984800c020201c0184e7030020441a0201c03dc0c4e403008084240670313900c0822406079c0c00c020205d0702477740c00c0d07006049dd6030031f8080706570000c00c020202d01980c00c020201c090627
  | 7, 4, 4 => 0x6700c00c0807006055c0c23c03008080700f70300300808070068f9c0c008087041c06c24703003008088f41c019de50308400883070067030030c0080700603dc0c00c020201c06094703003008b002089091c0c2100300808070657030030201c01818079c0c00d1c008080707a70300300808070068f1c0c00c082241c0181575680c00c020201c019c020201c01817650277
  | 7, 4, 5 => 0x324100c020201c019dd6050030081c0181270300300a400201c019c00030030081c0601260300300808070247c5c0c7bc03008082240670000c15c020201c01980c00808070061901b77740c00c0207024049df0030030081c0181270317400c0d0201c019c0003003020420181e6030030081c019ac049c14030030201c0181e70308400c300201c091c0c8fc0300808070067
  | 7, 4, 6 => 0x308400c0807006055dd6030020680807006703003008b002042019c00030520201c0181768740c00c020201c019c0c00c020202b09017703003008080700640dc0c00c020201c1941b7030097e4020201c091c0c00c760341c0181270300300a430201c091c00030080ac0606c1e6030030080807006909c0003003008110700f600c02044290700603dc004800300808070066
  | 7, 4, 7 => 0x30020202b01817651c0c9180300808070067030030340207006199c0c0081c1ec0606c1270300331808070063b1c0c00c7e0201c019f17030030080849c1c019c0c21003008060dc127030030080807006915c0c0081c0181b09012700003114080700609d9e5030030080807065703003008089101c019c0c044080401c01817703076218020201c091ddd030ac0201c0181e7
  | 7, 4, 8 => 0x300304c0801940c00c022f808070067030091500807006091c0c4e4034700202006703003008080700614dc0c008080700605cff7030b00201c0181b079c0003003008110580f603003008081081f019c0c4e4030341c018127030030201007006221c03034020201c0182770300277c600201c019c0c0081c1ec4001812703003022180401c019c00030030341c090126
  | 7, 4, 9 => 0xc024080401c09180c4b4030201007006703003154082241c019c0c00c020181b0dc127030080401c0180f05dc0c00e47008080700677cc0c00c020201c091dd6030080401c0181b70000c00c020201c7158001c40300808070066030032ac0202016019c0c008086f01c0181b7030030080807024651c0c00c02070060495870304a0080807006139c0c00c760081c090127
  | 7, 4, 10 => 0x313900c02020af019c030081107006048277030020201c01824075c0c4e4030081c09012700ce32ac020201c019c0c210030d408070067030b100c020201c019c0c7bc840088307006703076008080181b0ddc0c00c020201c01a48723c03008080702409dc0c00c0202089018887030037a0020201c091c0c00c021080603c1270007700c02070060499b4030020201c06c247
  | 7, 4, 11 => 0x30ab0081c0180f05dc0c00cb60080870406700d1a008290201c019c0c00c020222a07006700002068080700609d80003003114080ac0660000c008080701b1e980c4e4032d802018127030030080807006739c0c008080181b0dc12700c0220c1c0181209dc0c008600201c01824703228024020201c019c0c00c11020100183770000c00c020201c20180c00c0277c1c018127
  | 7, 4, 12 => 0x30030088d07006049c0c008082245a0181b70300300808070247c9c0c00c0d4241c018127030020208916869019c0c00c02070060484e703003008080717b019c0c00c020201c01a49703003034020202b019c0c218020201c0182470308c0080807006195c0c008080700605caa703003044080401c03dc0c00c020201c0186470000c034080700605d800030020201b090376
  | 7, 4, 13 => 0xc020201c0194809dc0c00e4b008080700670300300a4a0201c019c0c008082241c06c247030032c0450201c019c030081c0180f04827700c020201c018dd09dc0c23c020700606c12703002044081a41c019c23030020201c090177030030081139c1c019dd60300900808070067000020a4080700606d9da030030080807024703002020891a41c091c0c00c02020060dc1d7
  | 7, 4, 14 => 0x6d00c00c0d0201c019c0c00c111141c01812703003008080700f075c0000c0202042004066000080401c0181b09d80c00c0207006049e47030030081c01824049c0003003008080708b603002044080700606dc0c00c08070061941e7030b300c0d0201c019c0c00c9e008110700f703003008089301c019c0c008080700604817703003020100180f0ddc0c00c0888810070067
  | 7, 4, 15 => 0x3003008110ac06049c0c008110201c0185870000c024020201c06d80c4e4030201022406703003008081e01c019c00050030082b0181260308f00c0807024079c0c00c020201c01a4d703003008110700610dd9c030020201c06c24700003008080040603d80c00c020216c0700670000c008080702405d80c23c03008080ac247030030081c1ec06049c0c00cab008110700f7
  | 7, 5, 0 => 0x3002044080580606dc0c008081081c0181b70000c00c0d020060dd80c5dc030081c018127030030201007006061c0c024b6008080700670000c0081a0202b01980c00cab0080603c3770317700c0202093019dd6030020201c018e070000c00c020706504980c00c11070060481e703003008830ac06049c0c00c024241c090127030032680207006049c0c00cb600808070517
  | 7, 5, 1 => 0xc2b002070060498037e4020201c0182777ec0c008080700606dc000300302010108066030671d8020201c019c14030030201007006703084008080701b091c0003003008081081860308f0080807006075c03008110a408070247030020201c0181b03dc0c024020201c0901770000c008080187d0dd9d6030030201c01881703002020690700603dc0c00c02020060dcaa7
  | 7, 5, 2 => 0x320600c020201c019c0c00c1c0180f0481e7210020201c0181709dc0c00c02020890181870000c23c020201b0dd80c00e1600808070067030022c01a0201c019c00030030f00807006603003008080ac06521c00024020201c0182760300202089070061f5c0c00c020ac0603c12703003034082241c019c0c00c020202b018dd70305b00c020201c061c000300801837078176
  | 7, 5, 3 => 0x7740c2b0080401c019dd6030020201c1941b7031dc00c020201c091d9c03003034080700670312d0081c0181205de4e0300300808070067030020201c0181b3b1c0c008110681c0181270000c00c1c018120558de00c020201c018ec7030022a4080700605dc0c00c022c0080197077580c00c020201c179c0c00c02070067f41270000c020100ac0606d80c00c0807006079487
  | 7, 5, 4 => 0x30030080807006945c0c2c0080401c0181b70300900c02020240ddc0c00c020201c018c47030022c0080701b061c0c00c02022500700670308f00c0207006049c0c00c020224f0700670000c2e8020201c01980c408020201c0181770308f00c0202093019c0c00c080700607a0470308f008082241c06dc0c00c020208916806703002021090700605dc0c0208907006078177
  | 7, 5, 5 => 0x30022c0082240606dc0c210020202b0181777580c00c7e0201c091c0c28403008080700670000c024020202b0198020201c0181b090277030022c00822469019c0c00c020201c2f006700c0d0201c0181209dc0c00c0d070060486670000c00883070062a980c00df9008080ac06703003008080702457dc0c2100303408070067030020205d0700606dc0c00808070062741b7
  | 7, 5, 6 => 0x3003008b00201c145c0c00c0d0201c0181b77740c0081c0181b049df00300311408070067030030080894c1c019c0c00e520080807006769c0c00c020201c019dd603084008830700677c00c230020201c019c0c4b403008060dc1275d0030081c0181209dc00030020201c018c96030ab008080702405dc0c008bb0700606c0f70000c00c022c08d019800030090201c0181e6
  | 7, 5, 7 => 0x30030201c019ac079c030080807024048277030022f8080702405dc0c024022c00807006700ce3008110201c019c0c00c020702404866703003008b042406049c0c23c0900808070247030020201c0905305dc00030520201c0181d60310200c02020060ddc0c2280300808070247030020201c0181b7c5c0c210030080807024700c76008080702409dc0c00c0202042018177
  | 7, 5, 8 => 0x30032c05f0201c091c0c00c02020420182479540c00c020201c019c0c00c02950080702470000c00c080701807980c470020201c0181777580c0081c0181205dc0c00c025780807006700c02020420180f09dc0c210020201c01994780c0c008080700605dddd030030201c0901e77c00c00c0807006079c0c00c020707b04866703003009df2bc1c019c00030030c008018376
  | 7, 5, 9 => 0x300300808070061d1dd8030020700606c127030020208907006309c0c7bc0317c08070067030020202b0181b091c0c00e5600808070247030030c0082241c019c0c00c0d0202b0181270308400c02020a4019c0c00c080401c0186570000c0341c0181b0498140300207006048177030020201c01865381c0c00c0202069070247030020441c0180f05dc0c00c02020160180f7
  | 7, 5, 10 => 0x300202069070065c1c0000c02044290700f60002300c020202b01980c5d0030082b018127030760081c0181b049c0c23c030201007024703003009ff020060ddddd030020201c0181d7030030080839c1c091c0c00c0295c080700670308400c0801837079c0c0201c0181b0901e7031e723c020201c06dc0c00cab008080903777940c00c020201c091c0c21003008080702f7
  | 7, 5, 11 => 0xc0085a0181b0499f00300206808070067030b60081c0181205dc002100220c1c018276030030441007006049c0c024020201c019487030020201c0181b5c1c0c5000300808070067030030080807006189c0c00cda0080807006703003854020201c019c03008080700613827776c0c00c0207006049c0c008082bc1c01817703003008080b40603dc0c79c0300808070247
  | 7, 5, 12 => 0x7940c00c7e0201c019c00030020701b09012603003008be020240ddc0c00808070061981777740c218020201c019c8f008080700606c277030030080807043091c0c7a0020201c0181b70300300808090530ddc0c00c02044830700f7030022c00807018251c032ac020a40807006703003960020201c019c0c55c022c00807006703003009ff0201c03dc0c00c76008080ac247
  | 7, 5, 13 => 0x3003008bb0700603dc03008080707b0182770000c00c0202079019800030030201c0183e6030030081c25806049c0c00ddf11408070067030030201c09012079c03044450201c018277030030081c1ec06199c000300317c1c01812603003008ad020e7019c0c4e4020700606c12703003008080ac24049e5903003008080700677580c00c0807006055c0c00c0d070061d4127
  | 7, 5, 14 => 0x320500c02020060ddc0c4e4030201c0901e7030030086007006049c0c00c02044420700f70000c020100183705d80003009150080702466d00c00c760201c091c0c00c02070060481d700002070060481709d80c00c0d070060492c703003008080700696dc0c00c081080603c1e703003008110180f0ddc0c00df90201c01935703002021c10700606dc0c9680300808070067
  | 7, 5, 15 => 0x300900c020201c14dc000300300808224886030097e4020201c019d6e030020201c018177030020201c01812075c0c00c0290c080700670311a008080700605dd7700c020201c018277030031140807006139c0c00c080401c0194870313900c020201c3e9c0c00808070067e01770300377c0807006079c0c1d8020201c0181d7030030401c0180f049c030440807006078277
  | 7, 6, 0 => 0x30030081c090124b1c0c00c080401c01a0470305700808070063b1c0c00c08070061381e70000c2100220c2b019800030020201c0901d603003978020201c091d7739403008080700670308c0080807006091c0c00c020202b0184e79740c00c020201c019c0c008600201c01812703008040890700605dc0c23c03008081080677680c008080700606dc0c00c020700604a5c7
  | 7, 6, 1 => 0xc0081c0187d04980c00c0207006048aa7031ef00c020201c091de5030030c0080700670000c00c0d07006049a5f0300300808070067030860080807006049c0c23c020202b0181b70307300808070065c1c0c00c02020060dc6670000c008600201c09180c4e4020201c0181d7030022c00807006581c0c00cb6008b00202470000c00c020209101980c00c450201c018247
  | 7, 6, 2 => 0x30022ec080701b091c0c00c020202b1ec067030024241c0181b049c0c00c020201c03c6670300277c1a0201c019c020441a0201c0182770000c218020201c0918000308c00808070656000030201c0181509d9b403003008083ac067031ef00cb600808019c0c00c11114080ac0677600c00c0207006049dea030030081c01812700c080700603c1e09dc0c00c0298008070247
  | 7, 6, 3 => 0xc00c021680604980c00c02020060ddf870308f00c020201c10dc000301c018120781767cc0c00c020201c019c0c5dc03114080700677740c024020201c091c2300c020201c01a04703084008b020c1c019c23030030081c0901270000c0082b0181205d80c00c080707b0181e70300d0081c0181205dc0c9840300808070067030090080807024075c0c00c020201c018fa7
  | 7, 6, 4 => 0x3948f00c020201c019c0c008a90201c0181d7031ef00c020201c0bdc0c00c025141c0181270317700c0807006079c0c5dc03008080ac0670000c00c020702404980c00d1a00808018377008110a4080700606dc00030030201c1941e6030020680807006139c0c00c02020245d43770000c024080401c0198000308f0081c06c12603003044080ac06079c0c5d00300808058067
  | 7, 6, 5 => 0x3003008088601c091c00030031f81c018126030030080807006995c0c024030081c0901277740c00c080401c091df0030030201007006703003008089901c019c0c0441a114080700670312d00c0d0201c019c0c00c080401c019ac798c0c00c020201c019c0c0081a0201c01824703002044080702405dc0c008b007006048177030020201c0181b989c000300300811070436
  | 7, 6, 6 => 0x30032d80202006221c0c00808018240dc177030030340201837049c0c00c029a808070067030020441a0202b019c0c02476008080702470300300a690201c019c00030030202b0181560300300808070069a1c0c99c03008080700679980c00c020201c019c0c00c0d0201c018157030020201c0187a05dc0c00c020201c220247030030202b0180f079c000300302010070186
  | 7, 6, 7 => 0x30030080807006309c0c020100700606c247210030081c0181209dc0c00c0202050070067031ef00c300201c019dd6030020201c06c2477ec0c3e4020201c019c0300808108010180f7031770081a0201c019c0c00c020201c0917e70300300808070069adc0c024020201c0901270000c00c060dc12079823030020201c0181777580c008081680606dc0c0441a0201c0181e7
  | 7, 6, 8 => 0x30030f0110201c019c0c00c02070060499270317400c020441c03dc0c00cb00201c01815703139024020201c091c0c868030081c01812703003008be0201c14dd9c030030080807082703003009780201c019c0003003008082241860300317c0807006061c0c4b403008080702470311c3cc020201c019c0c008080700f0901770308400c08040060ddddd08c0300808070247
  | 7, 6, 9 => 0x300300a6c0201c091c0c00cd800808108067030032ac0d07006049c0c00c760205d070067030020201c0181b4d5c0c00c02020830903770310200c0207006049dd60307e0201c0181b78740c00c0d07006049c0c00c0204408090377030031d80807006275c0c008081681c06c24703003008bb0201c091de6030020201c018177030032241c01812079c0c00c02020500184e7
  | 7, 6, 10 => 0x308400c020201c209c00030020201c2741b603003020101080603dc0c00e6d008080700670000c00c020201c31180003002020160181767740c00c0202042019c0c00c02020420600f70300300808070066c1c0c2d8020201c06c247030030201007024049c00030030c01c01812600c020700606c1209dc0c024020201c018177030b300c020201c019d9c03003070060481e7
  | 7, 6, 11 => 0x7580c00c0d0201c019c0c024020201c0182477680c46c020201c019c00008081680606c276030030080807006989c020201c0181b04827703003008080707a03dc0c00ddf0201007006700c11020100700609dc0c0081c0181b0486670300300a6f0201c019c0c00c0277c080701870313900c080401c091c0c00c020226e0702471d8020201c0181b09dce80300300808070067
  | 7, 6, 12 => 0x30ac0080807006811c0c00c02020f10700670000c19c020201c01980c2c05f0201c0181b703003009ff07006049c0c21003070060481e7000020201c06c2409d80c00cab0081c09012703073008082241c019c0c00c0d0081c0180f70322800c020201c091c0c210030082b018127030030080803c240ddc0c00c02022220702477580c00808070061f5ddd030080700606c1e7
  | 7, 6, 13 => 0x7580c00c020205a019dd60309c0080807006700c020201c0181d09ddd6030080700607817700c020a4080700603dc0c4e403008082242470300300a710201c019c0c00c080401c0184e7030039c0020201c019c0c23c02020060dc1770500c00c0d0201c019c0c4708600808070067030032ac021080603dc0c00c9a070060486670300300a0007006049c0c00c020201c060177
  | 7, 6, 14 => 0x80c0c00c0207006049c0c00c020ac0606c127031e7008080700606dc0c00c020201c06024700c080401c0180f09dc0c02403008080183770308f008080700f05dc0c0080839c1c0181b703003008be07024049c0c79c0202069070067030031d80202042019c0c2ac020200606c3777940c008080700606ddd60308f008080701b7030030081c09053049de50300300808070827
  | 7, 6, 15 => 0xc0401c0181205d80c008080700606c4370500c00c020201c091c0c890030081c0181270300900c020201c03dc0c00c020201c0195f703076008080ac0606dc0c00c080401c1ec067030032d80202006061c0c00c552c008070067030039c8020201c019c0c00c02020420181270000c00c020205901980c00d1c0081c018127030032d80d0201c019dd60300300808070ae7
  | 7, 7, 0 => 0xc00c0d070061998000300302010070656030080700606c12079e7303003008081080670309e008080700605dc00030020201c194e0603003008081681c091c0c008080ac0606c1270320500c0207006049c0c4e4030080810806703003044080402b019c0c468fb008080700677c00c00c020201c195c00030020441c03c1760000c00c020201603d8000300300808108246
  | 7, 7, 1 => 0xc264020201c01980c00c022bc1c01812703002021270700605dc0c00c022f81c0184e76d00c1d8080700606dc00030080701b0901e6030020204207c1c019e7403003008080702477c00c00c026f01c019c0c5dc0302010070067000020201c0187d09d800030020202b06c24600c020201c018aa09dc0000c0d0201c0182760300300a2607006049c032ac020700603c277
  | 7, 7, 2 => 0x8070060781709d80c00c02070060486670322300c020201c091c0c23c0900808070067030020201c0185305dc0c00c02022750700676d00c00c020441c03dc0c00c020202b0181d70000c00c020201c18980c00c02021de0700670308a00c020201c019c0c00c0d2c8080700677740c2b0020201c091df0030ac00808070067030020201f0700603dddd0300311408070067
  | 7, 7, 3 => 0xc00c020707b19980c0441a02010070067030031bc110201c019d6a030030081c0181270311a218020201c019c0c008b00201c06c247030032ac020201c311c0c008080702405d9470008f008080701b09d80c00c080402b0180f700003008081680609d80c00c020201c091c370308f00c020200f0ddc0c008be0201c018177030039d8020201c019c0c008b00205a0181b7
  | 7, 7, 4 => 0x7580c00c300201c019c0c9e0030080807006703003958020201c019c0c00c9e008080183770300304408070060f9c0c00c020201c01a777031ef008080700606dc0c00c02070060499f70000c00c020440f0dd80c00c8c0081c0181270308400c0202016019c0003003040060dc1260004800c020201c01980c5dc0300927070067030b6008b00200606dc00030030081c258126
  | 7, 7, 5 => 0x8240c00c020201c019c1400c020201c019f176d00c00c020201c715c00030020202b0187d60310200c0202042019c0c00c020202b018aa702403008080702409dc0003003034080ac06603002021c10702405dc0c00d1a0081c018127030032ac020ac0603dc0c23c0300808070187030030081c018bd049c0c00c0204408070537030030081c09175049c0c00c020201c01a797
  | 7, 7, 6 => 0xc00869070060498000308c00808070246030b10080807006091ddd03002068080700670000c00c080700629d80c0080807006190177030840088307006091c0c00c450201c01812703003008112241c03dc0c00e7a00808070067030030201c0181e2a9c0c00c102241c0181270317400c02020240ddc0c230020201c018127030030080849c060ddc0c00c020201c018587
  | 7, 7, 7 => 0x3003008080706505dc0c00c029ec080700670000c0081c1000604997400c020a408070067030034dc0d0201c019c23030030201c0901e76700c00c020441c03dc00030080ac06078176030038300d0201c019c00030020700606c1260000c00c450201c09199c030030401c01812703003008be020060ddc0c00c020201c0184370300300808018530ddc0c008080720a0181b7
  | 7, 7, 8 => 0x30030348307006049c0c008080700f05c1d7031772100220c1c019c00030091500807006603002070060901205dc0c00c0d0441c018127030039f0020201c019d2d00c020700604827703003008be0201c03dc0c00c0d008080702470300300808424063b1c0c008b00201c0187d703003034b00201c019c0c008b01801c0181270000c23c020202b06d80c008080183705c1d7
  | 7, 7, 9 => 0x308f008b00201c06dc0c21003008110700f703003008b00205a019c0c1cc03008080700670308400c1007006049c0c00c020201c194ae7030b00201c0181e05dc0c00c020681c01812740803008080700609dc0c00c020201c1942477740c020100700606dc0c00c0204408070647030020707b0181205dc0c2112d008080700670000c00c020201c3e9800030032681c018126
  | 7, 7, 10 => 0x31f9008080701b091c0c00e5e008080700670300300808018640dddd6030080401c0181776700c00c020201c715c0c21002020830183770300900c0807024079c0c00c020201c01a7d703002021bc0700605dc0c00c020201c0919a70000c128020201c01980c00c022c0080707070300900c020202b091c00030020201c018ff6000030c0080700609d80c00c02070061d4127
  | 7, 7, 11 => 0xc0081a0201c09180003003008b02bc06603076008080183705dc0c00c02044420180f703003008110707b049c0c4b4020201c0181b76d00c008080702405dc0c00c0220c1c090127030031f80807006195c0c00c0d0700603c127030ac0080807006091c0c00c020441c090127030020680807006049c0c00c020183704817780c0c00c0202042019c00030020201c0181d6
  | 7, 7, 12 => 0x30030080609037049c0c4b4030082b018127030090080807006075c0c008110200606c3770313900c02020065c1c0c008080183704817700c027fc080700609dc8400c080700607827703003008b00200670dc0c00c080700609015700cab008080702409dc0c00c020441c06c0f7030030081c0187a049c0c9f8030080807006703003008080700684dc0c00c0298008070067
  | 7, 7, 13 => 0x3003008080720a019c0c008110201c06c0f70300300808070dd091c0c00c084241c0181e70317700cd30201c019c0c00c022c0080702f7030080401c0181b049c0c00c02020422bc0670308f008080701b521c0003002020240dc176030030081c018126cdc0c408020201c018bd7030030087b01837049ddd03009008080700670312d00c1c01812079c23030030081c018127
  | 7, 7, 14 => 0x308f0081c0181205dc00008290201c01817603003008110700f10dc000300333c1c0181260000c00c5f0201c061800030030c0080ac066030030080807006731c0c00c02021f70700670000c020100701b09180c408030201c0181e700c022f8080702409dc0c00c020201c0914870300300808070069fdc0c40803008080ac067030030081c03c24049c03008080702414c277
  | 7, 7, 15 => 0x300900c0207006049e0500c020201c0182770308f00c020201c195c0c2ac020700606c12703003008600201c061c00030031d8080709d61f00c00c020201c019c0c00ddf15408070067000080401c0181709d80c008080181b03c37703002044080700605dc77030030081c01812700c020441c0180f09dc0c008082241c0901777980c00c0207006049c0c00c0207006048dc7
  | 7, 8, 0 => 0x3003009ff0202b019c0c00c020700603c4e70300300808a041c019c0c4e402020890181b70308400c080ac06079c0c0247600808070067030032ac020202b091c0c00c302c008070067030030081c018127a5c7f03003008080702470000c00c020580604980c00c020201c0190f7031390080822469019c0c00c02022190700676700c008080702405dc0c00c020201c01a807
  | 7, 8, 1 => 0x7742300c020201c019c0c008080700606c1870000c00c080700633580c00cc62c0080700677580c00c020201c209c0c00e82008080700670312d0081c018124b1dd60308c0081c01812703002044080580605dc0c00c020201c10c66703002020420700605dc0c024020201c0181278e80c00c0207006049c2303009008080702470300300808108062f5c0c00808070bc018177
  | 7, 8, 2 => 0x308f00c0807006055c0c4e40900808070067030030201c09053079c0c4e4030090901812703003044450700603dc0c210020201c09017703003008be0202b091c0c15c03008080700670300232c110201c019c0003009008080702460312d00c020201c019c0c00c020202b09053703003008082e40603dc030080807006198277030020201c0180f05dc0ca0c030201c018157
  | 7, 8, 3 => 0x20205a01c0606da030305c0080807006703003008110ac0603dc0c00c026041c0181277580c00c1c01812079c0c00c760080807018703003008087801c091c0c2ac020201c0181d780c0c00c0807006079c0c23c03008060dc1270000c008081080606d814030020201c0181b7030032f80807024079c0c00c020707b0180f77ec0c008080700605dc0c00c080401c018aa7
  | 7, 8, 4 => 0x7c00c00c020201c091c1403003070060481e70320500c020202b019c0300808070067e0277030020201c018ec05dc0c00c020201c6b02470308f00c020700f049c0c00c020201c0601270308f00c020201c375c0c00ddf17c0807006708c0c00c080401c091c0000c020a4080700f67c00c270020201c019c0c00c110700603c1e70000c020100ac0605d80c00c540201c018247
  | 7, 8, 5 => 0x6701400c020201c019c0c008080700606dc3703003020af07006079c0c008b00201c060177030020201c018171d1c00030032d8020201860000c00cda0201c01980c00c020201c0185172880c00c020201c019dfb0300300808070c4700d1a008080700609ddd6030020201c1941770317400c0d07006049c0c00c02044080700f700c020201c0917509dc0c00c020201c0186b7
  | 7, 8, 6 => 0x3003008110201603dc0c00c3500808070067030030080807006a15c0c008081741c0181770308400c02020240ddc0c00c020201c090db703003008080ac06199df0030031f808070067030030340807024049c0c8a003008080700678740c00c0207006049c0c00c020201c01a847030020201c0189d05dc0c00c9e0081c018127030b0020100700605dc0c008081680606c247
  | 7, 8, 7 => 0x30022c0082240605dc0c00c020700614c12721003008290201c019dd6030022ec1c0181b77940c00d080201c019c020201c0182405c2770300300808070064f5c0303402070060482770317400c0207024049ddd0308400883070067030030092707006049c0c00c5f0201c018247030020441a0700603dc0c02403020100702470000c00c1c0180f05580c00c08070061981e7
  | 7, 8, 8 => 0x3003008081080f091c0c00d1a008080ac0677740c0080807006591c0c00c0d0201c0181777740c0081c0181205dc0c00c020201b09037703003008080ac245d5c8400c080401c018277030030080807287019c0c0081c0181205c1d7030030080807006a19c7700c020201c01812703003008080ac067e1cb5030030201c01815703003008be07006049c0000c1c01812078276
  | 7, 8, 9 => 0x12003008110201c019c0c4e4032d8020202470310200c080401c019c0c024ab0080807024700c02020830702409dc0c16c030080807006700003008081680701980c00c0277c0807024700c02044080702409dc0c00c0804109070067030030080807006a21c0c00808070060609470308400883070062a9c0003003008081080660312d00c1007006049c0c008080700605df17
  | 7, 8, 10 => 0x3003034020ac06049c0c00808070061941b7030030080807024139c0c0081c0181205caa7030030081c01864049c0c2c0600201c0181e70000c0341c0181205d80c2100220c1c01812703003008080709d03dc0c00c0d0201c1ec06703003008080705e019e740300300808070067030020201c0187d091c0c00c0d0201c01824703003009c107024049c0c034020201c0181b7
  | 7, 8, 11 => 0x7740c00c0807006055c0c00c022b40807006737803008b00201c019c0c00c020205a0182470308400c30020060ddc0c1d802070060481770311a0081a0201c019c00030030ac060481e60000c2c4020201c09180c0201c0182407817703003008082341c091c0c00c020201c1ec4e703009008be0201c091c000308400883070246030020202b0182405dc0c024020201c090537
  | 7, 8, 12 => 0x3003008080707b091c0c00df500808070247030020441c0181b049c0c00c1111408070247030b300c0d07006049c1400c020202b018127030031b80807006091c0c00c760080807065703003008082901c019c0c00c020201c091e47030020201c0197005dc0c00c020201c0192e7030037a0022341c019c0c21003020100ac06700c020201c03c2409dc0c23c020201c06c247
  | 7, 8, 13 => 0x30030440807024079cab008080700606c277030030080820c2b091dd603003008bb070067030030081c01975049c0c00cb0070060481e7030032b00207006049c0c4e4020700604817703003008110202b091c0c00c020201c1941270000c0081c0901205d80ca24030080807006723c020201c0181709dc0c00c02021f6070247031e8008080700605ddb4030030341c018127
  | 7, 8, 14 => 0x308f00c020204203de0303003020100700673540c00c020201c019c0c00c026f01c0181270317700c020201c091c0c00c020228b070067030fb008110201c019c0c00c7e0201c018247030032f8080401c091c0900c020201c01827703002021c10700605dc0c00e8a008080700670317723c020201c06dc0c1d88600808018377030031d9f90201c091c0c00c080401c090537
  | 7, 8, 15 => 0x300300a8d0201c019c0c1280204408070067030030200609037079db4030030081c090127030020201c0181b521c0c0081c0181b03c127030020201c0181b375c0c00c110401c0180f7030ac0080807006049dd603003008110700f70300300808164067c5c0c00c02800082240670000c00c0d018370499d6030030401c01812703003a30020201c019c0c008082241c018857
  | 7, 9, 0 => 0x30030080807006a39c0c0086004408070067030032ac022f81c091c0c00c020202b03c247030ba00c020201c019c0c00c08070060481577680c008080700605dc0003003008111080f60308f00c0d0201c019c0c008110201c0181d7030030080801837651c00030031f8080706560000c2b0020201c091823030030201c0181e70500c00c1007006049c0c00c76008060dc127
  | 7, 9, 1 => 0x3086008110201c019c0c264020201c019f1703003009c00201c019c0c23c020202b0181770000c00c020903704980c4e4030201c01815703003020102bc1c019c0c008080700606e047030020201c01817309c0c00cab00808108067030020441a0201c091c0c00c020201c01a8f70000c00c080702405580c00c080700f0901e7030032780202042019c0c00c0d2241c018127
  | 7, 9, 2 => 0x30034dc020201c019c0c009090700604817723c03008080700f09dc0c00e0c00808070067030030d408070062a9c0c00c080401c018667030ab008080ac0606dce403003008080700670000c00c450201601980c00c022f81c0905377980c00c0807006079c0c024020201c091757030032d8020441c03dd9c030030341c01812703009008081e01c091d2000cb600808070067
  | 7, 9, 3 => 0x30030201c0181e7a5c0003003020160181e603002180080700603dc0c00c020440824c067030030088907024049c0c7e4020201c0181b70308f00c020201c1edc0c00c020201c018c9748003008080700670dc0c024030201c0181e7030020201c0180f075c0000c020a41c018126030030080807006a41c0c23c03008080702470300900c020202b019c0c00c300201c018247
  | 7, 9, 4 => 0x3086008080700603dc0c00c76008083f00676700c00c0207024049c03278020201c018277030022c00807006251c0c00c020201c0608070308400c0d07006049ce8030020201c018177008110a4080700605dc0000c020441c03c276000030401c0181209d80ca4403008080700670300202083070062a9c0c00c020441c018127030030080807024439c0c00cab008af070067
  | 7, 9, 5 => 0x30030080807006a51c00030030081c03c4e67740c008081680606dc0c008600201c018ec75d003008080702409dc0c2c4020201c09053700c02021270700609dc0c81809008080702470300300a930201c019c0c5dc030c008070067030031480807006075c0c00c022c0082340677580c2300807006079c0c00c020201c01a927030032ac0207006199c00030030341c0180f6
  | 7, 9, 6 => 0x329600c020201c019c00030020201c06c18600c022f8080700609dc000300206808058066030030080807006521c0c00c020700603c12700c020201c0185309ddb4030020201c2741b77740c008080701b091df0030020201c0181b70000c00c025140604980c00c020201c01a9576d00c00c020201c311c0c23c03020060dc1e7030030081105806049c0c00c021081c018127
  | 7, 9, 7 => 0x20201c018170742777ec0c00c0207006049ddd030020201c0187470308f00c020202b03ddd6030f9008080700670308400c0207024049c0c00c0d0700606c127
  | 8, 0, 0 => 0x7580c00c02044080700680000003003008080701866d00c2100300808070068001dd0300300808070247001f003003008080700670000c00c020201c019ac77740c00c020201c0181287740c00c7600808070068030032ac022c0080700680000c210020201c0181770000003009008080700660000c00df9008080700670000c00cab008080ac0670019c030020201c0181770000c00c020201c01a0470000c008082241c018177
  | 8, 0, 1 => 0xc00c020201c0901277edd603003008080700680313900c76008080700680308400c0202089070068030032d802044080700687580c00c020201c0180f80000c00c7600808070247030031d8020201c0181280000c5d0030081c018127031dc21003008080700680000c21003008080183770000c008080700606c2470000c00c0d0201c0181270320523c0300808070068030032ac020201c018dd87580c00c0202083070068
  | 8, 0, 2 => 0x30840088307006608c0c00c020201c018248031e700c02020890700680000c00c020201c0184e7030032d8020201c0180f803003008082241c0181b80000c4e4032d802020067000030080820c1c0182770300300808224690700680000c00c0277c0807006700003008110201c0182770000c4e403008080702476700c21003008080700680000c00c02020420180f70313900c020201c0181280000c00c020200606c377
  | 8, 0, 3 => 0x300900c020201c0182480000003003008080706567940c21003008080700680000c00c110201c0181e70000c00c02020830ac0670000c00c02044080ac06700000030020700604817603003008084241c0181280000c00c020201c1ec0670000c00c11114080700670000c00c020201c019e470000c00c020201c01824700003008080700603c2770000c23c020201c0181b77959c03003008080700680000c00c020208d070067
  | 8, 0, 4 => 0x320500c76008080700680000c23c030080807006703003008b00201c0180f80300347076008080700680000003003008060dc1260000c008110680807006700000030030201c0181560000c00c080700603c1e77580c5d003008080700680000c00c020202b0180f703003008b00208307006800000030ac0080807006603003008b004408070068001b4030030081c0181277580c00c020201c019f180000c5dc0300808070067
  | 8, 0, 5 => 0xc00c020700606c127030034687600808070068001d6030020201c0181770000c210030081c01812703003008be0201c018248030030080807006090538001dd030020201c0181b7030030080807006048668030037a0b6008080700680017400c020201c018277030032ac020201c01824803003008b00201c018ec80019c030030081c018127031ef21003008080700687980c23c03008080700680000c00c022241c018127
  | 8, 0, 6 => 0xc00c020201c0181d700000008080700605c2760317400c022c0080700680000c4e4020201c0181b70308f00c020212707006800000030020201c06c2460308f00cab0080807006800000030020205a0181b60000c008080700606c1270000c2d8020201c0181770000c00c1102010070067001db03003008080700677c00c00c02044080700680000c5d003008080ac0670000c1d8020201c0181b7001d8030020201c0181b7
  | 8, 0, 7 => 0x7580c210030080807006803003008110201c01817800023030030080807024700000030020202b018176001d80300300808070067001ea030030080807006700000030020201c0187d60000c00c020201c018aa703003009df044080700680000003003034080700660000c00cab0081c0180f7030037a0022c0080700680300300808070060492c8799dd03003008080700680000c00c080401c0180f7030030080807006091758
  | 8, 0, 8 => 0x7740c00cab008080700680317700c0204408070068795d603003008080700680000c02403008080702470308400cb60080807006803003008080700603c1787580c00c020201c0181b80000c008b00201c018177030030080820c1c01824803003008110201c018248000000300300808070246000000308f008080701b60000003003008081680660000c00c020201c01812703003008110201c0184e8000000300807006078176
  | 8, 0, 9 => 0xc00c02800080700670000c00c027fc080700670000c210030201c0181e70000c00cab008080702470000c21003008080ac067030032ac020201c0181280308f00c020440807006800003008080700606c2770019c030030201c0181e70000c40803008080700670000c00c02021090700670000c00c082241c0181e70000c4b4030081c0181270008400c020201c01827703003008080700603c2480000003003020060dc1e6
  | 8, 0, 10 => 0x3003008b00201c0181b87740c00c02021bc0700680000c814030080807006700014030030081c01812700000030080401c0181767740c00cac008080700680000c00c020441c0180f70000c00d1c00808070067001d6030030081c0181270020303003008080700670000c00c020202b0181b70308400c022c0080700680000c00c022f8080702470000c00c020201c0905370308f00c020201c0180f80313900cab00808070068
  | 8, 0, 11 => 0x30020201c0181b60019c03003020100700670000003002020690700660000c00c08040890700677740c00c02020830700687740c00c02044080700680000c00d1a008080700670000c00c020201c09175703003008087041c0182480000c00c020201c019f870000003003020100183760000000c02070060482760000c00c020201c0186670000c00cb60081c0181270000c00c02020af0700670317400c020201c018248
  | 8, 0, 12 => 0xc00c02044080702470000c00c02020060dc1776d00c00c020201c019e486d00c00c020201c0182480000c00c022c01c018127030030080820c1c01812803003008110201c0181280000c2100302010070067030031d802044080700680000003003070060481e67740c00c020201c0180f800000030030082b0181260000c00808070060901770000c00c0d0081c018127031ef00c022c0080700680000c008b018008070067
  | 8, 0, 13 => 0x1e603003008080700670000c23c020201c01817703003008082241c0182480313900c020201c0180f803003468ab008080700680000c00c020201c03c247030032ac020201c019f8803003008080700603c12800023030030080807006703003008082241c0181780000c00c0202006090377030031d8020201c0180f80000c00c020201c0187a70313900c020440807006803003009df020890700680000c00c0202083070247
  | 8, 0, 14 => 0x7580c00c020201c0186580000c23c03008080700f7031772100300808070068001d6030030201c0181e70310200c020201c0180f80000c23c03008080183777740c5d003008080700680308400c020201c018248001d60308c008080700676d00c23c0300808070068030032d8020201c019c380000c00c020201c019e970322300cb6008080700680000c02403008080700670000c2ac020201c0181b76700c00c020201c018248
  | 8, 0, 15 => 0x80c0c00c020201c0180f80000c00c022f8080700670308423c03008080700680000000c08070060782760000c00c020201c018537769dd03003008080700680000c5d003008080702470000c00c02021270700670317400c020201c0181280000c00c9e008080700676700c23c03008080700680000003003008110700f600000030030401c01812603003008b00201c0181880308f00c020208907006803003008080700606c248
  | 8, 1, 0 => 0x30020201c0901760000c00c020707b0181270000c00c02070060901270000c008110201c0181b70000c00808070060481770000c1d8020201c01817700000030030202b0181e60000c00c0207006048177030034680204408070068031e723c03008080700680000c00c020201c0186470000c21002020830700677680c00c76008080700680000c00c02021c1070247001dd030020201c0181770000c008080700605c1d7
  | 8, 1, 1 => 0x30031d802020890700687740c21003008080700680000003003008080903760000c00c02020060dc1270000c00c7600808018377001b403003008080702470000c008080700606c0f7030030081106808070068001d603003020100700676d00c00c020201c0181280000c00c02021bc0700677c1d603003008080700680000c00cb00201c0181e70000c4e4020201c01817703003008080700603cbd87a9b40300300808070068
  | 8, 1, 2 => 0xc00c02044080580670000c00c02020420700677580c00c020201c0181780308400c76008080700680019c03003008080702470308400c020201c018aa8030031d8020201c0193587740c00c020201c0181b80000000c080401c0182766700c00c020201c0181280000c00c02044080700670000c00c02020890702470000c23c030081c0181276700c00c760080807006803003008082241c0181287a99c0300300808070068
  | 8, 1, 3 => 0xc00cb002010070067030032d8020201c0182480000c00c022c0080701870000c00c020201c06c247030032d8020208d070068001d603003008080706570000c00c020201c018ec7030031d802020e707006803003008080700606c1280000003003020100ac0667580c00c020201c018248030844e40300808070068001fb03003008080700670000c21003008080702470000c00c020201c0180f70308400c020201c018128
  | 8, 1, 4 => 0xc1d88600808070067030032ac020201c0180f80000c00c020202b01817703003278020201c0180f80300347002020890700680000c00c020201c019f177580c23c0300808070068001dd030030081c0181270000c210030c0080700670000c00c022c008224067000030080807006090277030032ac02044080700680000c00c020205d070067031e74e403008080700680000c00c020201c0189d700003008080700605c277
  | 8, 1, 5 => 0x30030081c0901260008f00c020201c0182770000c00de800808070067001b4030020201c0181b70000c00c020201c0197070000c00c020201c0199470000c00c760081c01812703003008b00201c0181780000c00c08070060901e70300300808224af0700680000c00c020202b018247031ef4e403008080700680308f00cb60080807006800000030030341c01812603003009df2c0080700687ec0c00cab00808070068
  | 8, 1, 6 => 0x3008110a4080700670308f00c022c0080700680000c00c024241c0181270000c23c030201c0181e70019c030020201c0181b700000030020201c0181760000c23c03008080ac0670000c008082241c0181b70312d00c020201c018128001da03003008080700670000c00808224690700670000c00c020201c019f2700000030020200606c3760000c00c02021c10700670000c4e4030081c01812703003008b00201c018248
  | 8, 1, 7 => 0x1d6030031f8080700677999c03003008080700680500c00c020201c0181280000c00c080401c018247001d60300300808070247030030080820c1c0180f803003008110201c0180f80308f00c020201c0194887580c00c020201c0181287580c00c76008080700680000c7700300808070067030037a0ab008080700680000c024020201c018247030030081102083070068030037e4020201c0182480000c210020201c0181b7
  | 8, 1, 8 => 0xc00cab00808018377001e5030030080807006703003008b0180080700680000c00cb017c080700670000000c020201c090276001dd030030201c0181e7032234e403008080700680000300808070060482770000c00c02070060486670000c2100300808070067000031d8020201c0182770000c00cb6008080702470000c2ac020201c0181770000c00c020201c019357030032d8020201c01812803003008081081c0180f8
  | 8, 1, 9 => 0x30030201c0901e66700c00cab008080700680000003003008080ac2460317400c02044080700680000c00c08070060481e70000c00c020202b01812703003034020201c01812800000030020700606c126030032ac02020890700680000c00c020201c0184370000c00c76008080ac0670000c79c0300808070067030030080807006090178031dc00cab008080700680000c23c03020100700670000c00c02020e7070067
  | 8, 1, 10 => 0x3003470b6008080700680000c008bb0201c0181b70000003086008080700660000c7bc03008080700670000003002180080700660000c00cb6008b00200670000c00c02070060492c70317400c020201c0180f800000030020201c0181d60308400cab008080700680000c00c022c0080702477740c00c020201c01a04803003008b00201c0181280000c4e4030201c0181e7030031d8022c008070068001b4030031d808070067
  | 8, 1, 11 => 0x3009008080702460000c4b403008080700670000c008080700603c177001d6030020201c0181b70000c00df9008080702476d00c00c02044080700680000c00c020201c0188870000c00c02022180700670317723c03008080700680308400c020201c018648001dd03003020100700677c1dd03003008080700680000c008110201c0181777580c00c8c0080807006800000030030081c0181260308f00c020201c018248
  | 8, 1, 12 => 0x6700c00c02044080700680000c00c020200603c3770000c00c0202222070067030030080820c890700680000c4e403020100700670300300811020890700680000003003020100702467edb403003008080700680000c2d8020201c0181b70000c00c02044080700f70000c00c080401c0181276d00c00c020201c0180f80000c00c02020830183770000c00c02044080183770000c008081681c0181b70000c00c022ec08070067
  | 8, 1, 13 => 0x30020202b0181b60000c00c020205a070067000000300300808108066000140300300808070067030032d8020201c0187a86700c00c020201c0180f86d00c00c020205d0700680308400c02044080700680000c00c020201c0181876d00c00c020201c0189d87740c00c020201c01824803003008082241c0180f80000c4e403008082240677740c00c020201c01817800000008080700606c2760000c00cab0081c018127
  | 8, 1, 14 => 0x7740c23c030080807006803003008080700606c0f80313900c020201c01824803003008080707b0181280000c008b00201c0181b70000c008080700605d9470300300808070060901280000c00c020201c019c370000c88c0300808070067030031d8020201c018248001dd030ac008080700670000c00c020201c0901770308400c020201c0180f800000030080700606c1e603003008110201c0181b8030030080807006048178
  | 8, 1, 15 => 0x1b4030020201c0181770000c00c0220c1c0181270000c00c020441c0181270313923c03008080700680000c23c0300808070247769b4030030080807006803003008082241c0197080308f00c020201c0181280000c00c020201c0186570308f00c76008080700680000c00c0d008080700670317400c02020890700687580c00cab00808070068000000308c0080807006603003008080700603c4380000c5d00300808018377
  | 8, 2, 0 => 0x30080401c0181b60000c00c020201c0194870000c00c020700603c1270000c00c020201c018dd70000003002020060dc176000032ac020201c018277000000300206808070066
  | 9, 0, 0 => 0x317400c020201c019c0c00c020201c0180f7030030080820c1c019c0c00c0204408070067030032ac020201c019c0003003008080700660000c008080700606d80c4e403008080700670000c00c020201c09180c00c020201c018127030031d8020201c019ddd03003008080700670308f00c020201c019c0c00c020201c01824703003008080700605dc000300302010070066
  | 9, 0, 1 => 0x3003008b00201c019c00030030201c0181e60000c00c020202b01980000c020201c018276030032d8020201c019dd603003008080700670000c00c020700604980c00c020201c0181b70308400c020201c019d9c030030080807006703003008082241c019c0003003008080183766d00c00c020201c019c00030020201c018176
  | 10, 0, 0 => 0x300300808070066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcdc6800010100ffe7bf887e5a0ffe7800010100f2e13f886e4af00003fff80000ff003f887c000ffe780001010f0d1ec07791b5
  | 0, 1 => 0xf2e13f886e4a0cdc6800010100ff06bf887c10fffffc0001010f0039407783eff0039407783eff00187fff81a5ff2f97fffefef
  | 0, 2 => 0xffffc0007fff0cdc6b2f15b9cf00f9407783effffffc00010100ffc6bf887c1000d0680001010fffffffffffff0f2003f886c00
  | 0, 3 => 0x3ff90000f00ffc07783ff0ffe780007e5a0cdc6b2f15b9c000003f880000f00003fff80000ffe7800010100ffe7bf887e5a
  | 0, 4 => 0x3fffefef0cdc6800010100ffc6bf887c10f0018407781a5fffffc07791b50cdc6b2f15b9c0ffe7800010100ffc6bf887c10
  | 0, 5 => 0xffe7bf887e5a0cdc6bf8810100ffe7bf887e5a0cdc6bf8810100cdc680001010f00187fff8021fffffc0001010f0d06bfff9010
  | 0, 6 => 0xf32394d0ea4630ffc6bf887c100ff06bf887c10f00187f8e80210ffe7bff97fde0ffe7bf887c1000d06807111940f2003f886c00
  | 0, 7 => 0xf2003f886c00f00ffc07783fffffffc077ffff0ff003f887c000ffe780007fde000003f8800000ffe780717fde0ffc6bf887c10
  | 0, 8 => 0xf000000778000fffffc00010100ff003f887c0000d0680711194f0d1ec07791b50ffe7bff97fde0cdc680001010000003f880000
  | 0, 9 => 0xf0039407783ef00000000000000ffe7bf887e5a0ffc6bf887c10000003f880000f00003fff8000000187f8801a5fffffc0001010
  | 0, 10 => 0xf00003fff8000f00ffc07783ff0ff003f887c00000003f880000f0018407781a50ffe7bf887e5a0ffe7bf887e5a0cdc6b2f15b9c
  | 0, 11 => 0xff003f887c000ffe7bf887e5aff2f97f886c00f00003f880000fffe7bffffe5a0cdc6bff95b9c0cdc6b2f15b9c0ffffc0007fff
  | 0, 12 => 0xf00187fff81a500d06800010100ffe7bf887e5a0f2e13f886e4af00187fff81a5f0018407781a50ffe780007e5af00003fff8000
  | 0, 13 => 0xff003f887c000f2003f886c000cdc6b2f7dbfff0018407781a5f0018400680210cdc6b2f15bff000003ff90000f0018407781a5
  | 0, 14 => 0xfffffc00010100ffe7bf887e5a0ff06bf887c100ffffc0007e5af00187fff8021f000000778000fffffc00034730ffe7bf887e5a
  | 0, 15 => 0xfffffc07790100ff003f887c00fffffc077fffffffffc07791b50ffe7bf887e5a0ffc6bf887e180cdc6b2f17ffff00187fff81a5
  | 1, 0 => 0xcdc6b2f15b9c000003f880000fffffc006ffffff2f97fffefeff00003fff80000ffe7bf887e5af00ffc07783fff0018407781a5
  | 1, 1 => 0xfffe7bffffe5af32394d0ea4630f2c03ff96f8cf00003fff8000f0018407781a5ff2f97fffefef0ffe7bff97fde0cdc6bf885a18
  | 1, 2 => 0xcdc6b2f7dbbd0ffe7bf887e5af0018407781a5000003f8800000cdc6b2f15b9cf00187fff81a50cdc6b2f7dbbdf32394d0ea463
  | 1, 3 => 0xf00003fff81a50ffe13f887e4a0ffe7bf887c10f00003fff80000ff06bf887c100ff06bf887c10f00003fff80000ffe7bf887e5a
  | 1, 4 => 0xf00f9407783effffffc0069031f0018407781a50ffe7bff97fde0f2e13f886e4afffffc0001010fffe7bfffffde000003fffefef
  | 1, 5 => 0xf2e13ff96fcef0018407781a50ffe7bff97fdef00003f880000ffff97fffffef00d0680001010fffffffffffff0f2e100006e4a
  | 1, 6 => 0xf0018400680210ffc6bff97f9cfffffc07793ff000003f880000fff06bffffc10000003f880000f00187fff81a5fffffffffffff
  | 1, 7 => 0xfffffc077ffffff2f97fffefef000003f8800000ffffff887fffff2f97fffefeff00003fff81a50cdc6bff95b9cf00187fff81a5
  | 1, 8 => 0x3f8800000ff003f887c00f0039407781e70ffe7bf887e5a0cdc6bff95b9c0ffe780007fde000003f880000f00187fff81a5
  | 1, 9 => 0xff003f887c000cd003f885800f00ffc07783ff0ff06bf887c10f00003fff80000ff003f887c000ffffc0007ffff00f9407783ef
  | 1, 10 => 0xf2003f886c000cdc6b2f7dbbdfffffc00010100ff06bf887c100ff003f887c00000003f880000000003f880000f00187fff8021
  | 1, 11 => 0xf00187fff81a5fffffc00010100ffe13f887e4a00d0680001010f0018400000000ff003f887c000ffe7bf887e5a0ffe7bff97fde
  | 1, 12 => 0xf2e13f886e4afffffc000125afffffc0001010fffffc00011b5fffffc0001010f00003fff8000000003f880000000003f880000
  | 1, 13 => 0xfffffc00690310cdc6b2f15b9c0ffe7bff97f9c00000000000000cdc6b2f7dbfff0018407781a50ffffc0007ffffffffc0007e5a
  | 1, 14 => 0xfffe780001010fffffc00690310ffe780001010000003f880000000003ff90000000003fffefef0f2e13ff96fcefffffc0001010
  | 1, 15 => 0xffffc0007fff0ffe7bff97fdef00187fff81a50cdc6b2f15b9cf00003fff80000ffc6bf887e18f00003fff8000fffe7bffffe5a
  | 2, 0 => 0xcdc6800010100ffe780007e5a0ff06bf887c100ff003f887c00f0018407781a5ff2e13fffee4afffffc0069031fffffc0001010
  | 2, 1 => 0xd06800010100000000710184fffffff8efe7bf00003fff8000000003ff96fcefffffc00010520cdc6b2f15b9c0ff003f887c00
  | 2, 2 => 0xf00003fff80000cdc6bff95b9c0ffe7bf887e5af32394d0ea463f0018400680210f2003f886c000ffe780007e5a0ff003f887c00
  | 2, 3 => 0xff003f887c000ffe7bf887e5a0cdc6800010100ffe7bff97fdef00003f880000ffffffffffffffffffffffffff0ffe7bf887c10
  | 2, 4 => 0xff2e13fffee4af00187f8e80210ffe780001010fffe7bffffe5a0ffe780007e5a0ff003f887c00000003fffefeffffffc0069073
  | 2, 5 => 0xff06bf887c1000d0680001010f0d06bfff90100000000000000f00ffc07783ff0ffffc0007ffffffffc077ffff0ffe7bf887e5a
  | 2, 6 => 0xffe7bf887e5af000000778000f0018407781a50ff003f887c00f0018407781a5fffffffffffff0ff003f887c00fffffffffffff
  | 2, 7 => 0xff003f887c00f00187fff81a5f0d3fc0069073000003ff90000f00003ff90000f000000000000fcdc6bfffdb9c0ffffc0007fff
  | 2, 8 => 0xf000000778184f00187fff81a50cdc6b2f15b9cf00003fff81a50ff06bf887c100ffe780717fdefffffc0007e5afffe7bffffe5a
  | 2, 9 => 0xfffffc0001010fffffc0069073f00003fff8000000e10000024af00003fff8000f00187fff8000f00003fff800000018400001a5
  | 2, 10 => 0xf00003fff80000ff003f887c000ffe7bf887e5af0018407783ef0cdc6b2f15b9cf00187fff81a50ffe7bf887c100ffe7b2f17fde
  | 2, 11 => 0xf0018407781a5fffffffffffff0ffe7bf887e5a0cde7b2f15bdefffffc0001073fffffc07791b50cdc6b2f15bde00d0680001010
  | 2, 12 => 0xff003f887c00f32394006a463000003f8800000ffffc077ffff000003f8800000ffffc0007e5af00187fff81a50ffffc0007fff
  | 2, 13 => 0xffe7bf887e5afffffc0007ffff0018407781a5ff2f9407781a50ff06bf887c10fffffc0001010f00187f880000f00ffc07783ff
  | 2, 14 => 0xfffffffffffff0ffe13f887e4af000000778000fff003ffffc000ff003f881000fffffc006fffff0018407781a5f001840068021
  | 2, 15 => 0xfffffc0001010f0018407780000cdc6b2f15b9c0f2003f886c000ffe7bfffffff0ffe780007fde000003f880000fffffffffffff
  | 3, 0 => 0xcdc6b2f15b9c0ffffc0007fff0cdc6b2f15b9c000003ff90184fffffc077fffff00ffc07783ff0000032f10000f00187fff8021
  | 3, 1 => 0x3fffefef0ffffff887e7bf00187fff81a5fffffc00034520cdc6bffffffffffffc00010100cdc6b2f15b9c000003ff90000
  | 3, 2 => 0xfffffc077fffff00003fff81a50f2e13f886c000f2f940006fef0cdc6b2f17fde00d0680001010f00003fff80000ffffc0007fff
  | 3, 3 => 0xd0680001010fffffc00010100ff06bf887c10fffffffff90100cdc6b2f7dbbdf000000778184000003f880000fffc6bffffc10
  | 3, 4 => 0xfffffc07791b5f00ffc07783fffffffc077fffffffffc0001010f00003fff81840ff003f887c00f00003fff8000fffffc0007e5a
  | 3, 5 => 0xd06800010100cdc6b2f15b9cf0018407781a50ffe7bf8810100ffffc0007ffff32394d0ea463fffffc0001010f001840778000
  | 3, 6 => 0x3f880000000003f880000fffffc0001031fffffff887c1000d0680001010f0018407781a5f00003f880000f0018407783ef
  | 3, 7 => 0xff06bf887c10000003ff900000ff06bf887c10ff2f97f886e4a0cdc6b2f15bbd0ffe7bff97fdefffffc00034730ff213f887c42
  | 3, 8 => 0xffe7bf887e5a0ff06bf887c100ffe7bf887c10f00003fff8000f003940068063f0018407781a5fcddef2f7dbbdfffffffffffff
  | 3, 9 => 0x3fff81a5f0d1ec00690310cdc6bff95b9cf0039407781e7f0018407781a50cdc6b2f17fff0cdc6800010100ffe7bf887fff
  | 3, 10 => 0xffffffffffffffcdc6bfffdb9c0cdc6800010100ffffc0007e5af00187fff81a50ff003f887e4a0ffffc0007fff
  | 3, 11 => 0xfffffffffffff0ffe7b2f17fdefffffff887e5affff97fffffeffffffffff9010fffffff887e5aff2f97fffefeffffffff881010
  | 3, 12 => 0xfffe7bfffffdeffffffffffe5afffffffffffff00000007783efffffffffffffffcdc6b2f7db9c0323940002463ff2187fffeda5
  | 3, 13 => 0xfffffffffffffff2f97f886e4aff2e13fffefcefffe13ffffe4a0ffe7bf887e5affffffffffc100323940002463fffffffffffff
  | 3, 14 => 0xfffff2f17ffffc0d872f7cbadfffdeffffffbdff2e13fffee4afffffffff91b50000000006fef0000000000000fffffffffffff
  | 3, 15 => 0xfffe7bffffe5affffffffffe5a00d06bf881010fffffff887e5afffffffffffff00000000003effff187ffffda50000680000010
  | 4, 0 => 0x6feffff187ffffda5fffe7bffffe5a00000007781a5fffffff887e5affff97f887e4a0f2e13f886c00fcdc6bfffdb9c
  | 4, 1 => 0xd1ec00011b50000000000000ffffffffffdb50ffc6bff97f9cfffffffffffff00d06bf881010fffffff887e5a00018400001a5
  | 4, 2 => 0xfffffffffffff0ffe7bf887e5a0ffe7bf887e5afcddef2f7dbbd0cdc6b2805a18f0d1ec07791b5ff2f97fffee4afff187f8efc21
  | 4, 3 => 0xfffffff887c10fffe13ffffe4af001ec07781b5fffe7bffffe5a0ffe7bff97fdeff2f97fff8000
  | 4, 4 => 0xffc6bff97e180cdc6b2f15b9c00000000001a5f0d06bfff9010fffc6bfffff9cfc0c03fffcb8cff2f97fffec00fffffff887c10
  | 4, 5 => 0xff2f97fffefef0003940000063ff2f97fffefefff2e13fffefcefcdfff2f7dbfffcddef2f7dbbdffffffffffffffcddeffffdbbd
  | 4, 6 => 0x7781a500d1ec00011b50ffe7bf887e5aff2f97f886c00f0d1effff91b50ffc6bf887e180ffe7bf887e5af0d1ec07791b5
  | 4, 7 => 0xf00397fff8063f0018407781a50cdc6b2f15b9c0f2c03f886e08f0006bfff8010fffffffff90100f2e13ff96fce0322100002442
  | 4, 8 => 0xffe13ff97fcefffe13ffffe4a00000007783efff2e13fffee4affffffffffffff001ec07781b5ff2f97fffee4afffe7bfffffde
  | 4, 9 => 0xfcddef2f7dbbdfffffff887e5a00006800000100cddef2f15bbd0ffe13f887e4a0ffe7bff97fde000184000002100018400001a5
  | 4, 10 => 0xffc6bff97f9cfff187ffffda5fffffff887e5aff2f97fffefefff2f97f886e4afff1efffffdb50000000000000ff2f97fffec00
  | 4, 11 => 0xfffffff887e5affff97fffffefffffffffffe5a0000000000000f001840068021fffc6bffffe18fffffffffffff0ffe7bf887c10
  | 4, 12 => 0xfffffffffffffffffffffffe5a00000000000000ffe13ff97fceffffffffffe5a00d0680001010ff2c03fffef8cf00187fff81a5
  | 4, 13 => 0xff2f97fffefeff000032f780000ff187f887da5f00003fff80000000000000000ff2f97fffefefffffffffffe5a0002100000042
  | 4, 14 => 0x7781a5ffff97f887e4a0ffe7bff97fdefffffffffffffffffffff97fde0f2e13f886e4afffe7bfffffde0f2c03ff96f8c
  | 4, 15 => 0x6e4afffe7bffffc1000d0680001010fffe13ffffe4aff2f97fffefefffffffffffffff003940068063fffffffffffff
  | 5, 0 => 0xffe7bf887e5a000000000000000000000000000000000000000f00f97fff83efffff97ffffc00ff2c03fffef8c0ffe13f887e4a
  | 5, 1 => 0x24a00000007781a5fffe7bfffffdefffc03fffff8c0cdc6b2f15b9c0ff003ffffda5fffe7bfffffde0000680000010
  | 5, 2 => 0xfffe7bf887c1000d06807793ff00d06807791b5fffffff887e5a00018400001a5f00003fff83eff001840068021
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6ecee284001002aba5ab9a1e5a7ecee684001003a4a2689b8245fa8a43fff82408ff103f247ca06ecee28400100c5b5d97647dba
  | 0, 1 => 0x2a0a0289a0240decce284001009ff17ff25fcbffffffe840010030321c39b9e5f20020009a0240ffcfe7fffe3e5ef0f83cfe63e0
  | 0, 2 => 0x575bc0007dbf4c8cc32f05b98600e800da0340fffffeb419d1fcfcde3c6461a010f07c3019c1fefbfdbffe7ffa8f0103c2460a0
  | 0, 3 => 0x6a8a43afb0240700efc0db835f0030180001c1a4ccce32f15b9c2a8a42b9a0240ea8a43ffe0240efcfe284001002a8a42a9a1a58
  | 0, 4 => 0x17bffeff6ecee28400100cfcde3c6461a0d545a5465e1a5ffffffc65e1a5488cc22d01b186ecee28400100dffdfff65fdbf
  | 0, 5 => 0x2a8a42b9a1a586ecee2bda03406ecee28da0340cfcde3f6461a04ccce20400100fbbb5ffffa663efbfda8400100ea7a3fcfe1e5f
  | 0, 6 => 0xb3331cd0ea463cfcde3f6461a08ff13ff247cbfbbbb5ef9ea6637ecee7afbdbddefcfe3e6479a04484c126059988f8103f2460a0
  | 0, 7 => 0x9f4127c25e0a5600ed80da035ac535994647dba9ff127f25fca50444a0000599cea8a43ffe02404444a1061599c0a88428000000
  | 0, 8 => 0xfa8a428da02406abeda84001008fb103f247ca044c4e1261599cd5f5fd765fdbf6ecee3afb5bdc7ecee284001003a8a42b9b8240
  | 0, 9 => 0x30321c09b9e5f1040240018005effffbffe7ffa2a8a42b9a02403aca66b9b8245faca67fff82452fcfe6b9a63e5fffffe8418105
  | 0, 10 => 0xfaba5ffff8643700ed80db835a8ff103f247ca08fc103f2460a0c5058146461a08ff11bf247cba2aba42b9a1e585ccce72f1db9d
  | 0, 11 => 0x8fc103e2478a02aba5ab9b9e5fef0f83c6461a0fa8a428da0240fa8a43fff9a586ecee3bfb5bdc4ccce33f1df9f0535980007dba
  | 0, 12 => 0xfa8ee7fff834500b0583001c1a2aba5a89a02402a8a42b9a0240ffcfe3fffe3e4c545a146561a40571180007cbaea8a43eff0240
  | 0, 13 => 0x8ff103f247ca08f4103c2460a04ccce32fb5bdcd575bd465e5a791311c504a4234ccce32f15b9f6a8a43bfb0240c545a546461a5
  | 0, 14 => 0xfffffeb418100affb5bfbe7efa0ab05ab001c1a0575bc0001d1afb8b47fffa261c000014640000fffffe84025233aba5eb9a9e5b
  | 0, 15 => 0xffffffc6581008ff103c2460a0d575bd465fdbffffffff65fdbf3afa7eb9b9e5f0ab842b901e184ccce32f17fbfef0f83cfe63e0
  | 1, 0 => 0x4ccce72f15b9daa8a43fbe02409575bc404fdbfff8fc3fffe3e0ea0a03cfe02402aba5ab9a0240700efc0da0340d575bd565e5a7
  | 1, 1 => 0xfaba5bfff9e5aa33318d0e2462cf0d83cf463a0fa8a43cfe0240d545a546461a0ffcfe7fffe3e56efefbbfb5fde2a8a42b9a1a58
  | 1, 2 => 0x4ccce36f57bbc3aba5ab9b9e5ad545a546461a02a8a42a9a02404c8cc32f15b98ffcfe7fffe3e04ccce36f5fbbda33318d0e2462
  | 1, 3 => 0xfa8a43fff8245affb03fbe7ee02aba5ab001c00fa8a43ffe02409ff15bf25fcba8ff15bf247cbafa8a43fff9e5f6ecee2bda0340
  | 1, 4 => 0x700ec00db8340fffffec44a121700ee40db83456ecee3bfb5bdc8f0103c2460a0fffffe841811ffecee3fffdbdc0000017be7efa
  | 1, 5 => 0x6e0e838fa43c0d545a5765fdbfefcfe3eff7bfcfa8a42bda0240efff83ffe7fe000703c0001c1fef3f9bcfe7ffa0000000000000
  | 1, 6 => 0x91311c404a423cffde3ff57fbcfffffe8da03402a8a42b9a1e5afffb7fffffeff9a8043f258000ff8fc3fffe3e0efcfe3eff7bfc
  | 1, 7 => 0xc575bd4647dbfff4fa7cffe3e52a0a0289a02402fbfdab9a7ffaef8fc3ffe63e0fa8a43fffe2e56ecee3afb5bdcefcfe3eff63e4
  | 1, 8 => 0x2a8a42b9b82409ff11ff24fca3d545bd465e1a72aba5ab9a1e406ecee3afb5bdc0474b80005d9e6a8a428da0240ffcfe7fffffff
  | 1, 9 => 0x9ff143f25fca08fc103f2478a0600ee00db035c9ff17fc2460a0ea8a43fff02408fc103f2478a00545a000079bc700ea40db8345
  | 1, 10 => 0x8fc103f2460a04ccce37f5ffbffffffe8401d1f8fb15bf247cba8fb103f247ca03a8a42b9a82408f8103f2460a0fb8b43fffa260
  | 1, 11 => 0xffcfe7cfe63e0fffffe94085032aba02b9a1e4010f07c3018000d545a546461a08ff103f25fcbf2aba42b9a1e58efffe3fff7ffc
  | 1, 12 => 0xaf0b03cbe62e0fffffe8da0340ffbfda8400100fffffe84061a5efffda8400100fa8a67fff8245aa8a43fbe02402a8a4289a0240
  | 1, 13 => 0xfffffed44a5234c0c830f05b986ecee3af15b9c10301c10084034ccce32fbdbdfd545a5465e1a01575bc001fdbffffffe8401d1a
  | 1, 14 => 0xfecee28400100fffffec4421202aba5ab001c1aba8a43fbf8240ea8a43fff02400000017be7efaef0f83cfe63e0fffffe8408103
  | 1, 15 => 0x575bc00061a06e8ec3afa5bd8fffffffffe7e74cccc32f05b98ea8a43ffe02402aba42b9a1e58fa8a43ffe0240ea8a43eff1a58
  | 2, 0 => 0x5ccce6041810500301800000008ff17bf257cbe8ff143f247ca0d50581465e1a0fa8a43fff8240fffffe8408101fffffe8400503
  | 2, 1 => 0x10b0583019c1ac545a146561a43aba5eb9a9e5bfa8a43eff82400000012bb5adcfffffe84a01425cfcff3f1df9f8ff103f2460a0
  | 2, 2 => 0xfa8a43fff9e5adecce3ff5db9cefcfe3cfe63e0a3331cc0e246310301c10084039f311fd24e4a300703c0001c1f8ff103c2460a0
  | 2, 3 => 0x8ff127f247ca53aba5eb9a9e5b4ccce22410100effffbfff7ffefa8a43ffe0240efffdbffe7ffaefcfe3fff7bfcaffb5bf247cba
  | 2, 4 => 0xea0a03cfe0240bb8b46f9ea261efffe28400100faba5bcfe024000000000018188ff11bf247ca20000014be7efffffffe84a8143
  | 2, 5 => 0x8fc163e2578bc10f07c3001c1afafa7ffff9e5f1080403018000700ee00db835c0575980007dbad575bd46461a08f311bc247cba
  | 2, 6 => 0xbffb7ffbffefffa8a43c6580005004a404181058ff11ff247ca391311d725fcbfef8fc3ffe7bf88ff103f25fca56abedabda1f5a
  | 2, 7 => 0x8fc103e2478a0ffcfe7effe3e530f27c30b9c5f7a8a43bfb8240fa8a43afb0240fa8a42b418000fecee3fffdbdc0575bc301fdbf
  | 2, 8 => 0xd545a1465e1a4ffcfc3fffe3e05ccce33f1db9cfa8a43fffe2e09ff17ff247cba4474b90615d9efffffe8400100faba5bfff8240
  | 2, 9 => 0xfffffeb400100fffffe84a0140fa8a5ffff8243200a0009a0240fa8a47fff8241ffcfe7fffe3e0fa8a43fff82450545a400061a5
  | 2, 10 => 0xea8a43fff02408ff103f247cbf2aba5ab9a1e40d545a5465e1bf5ccce72f1db9def8fc3ffe63e06ecee3a6059804ccce32f15b9c
  | 2, 11 => 0xc5458146461a0efbfdbffe7fe02aba5ab9b9e5f6ccee32fb5bdcfffffe8400103ffffffc6461a04ccce32fb5bde00f0603011c1c
  | 2, 12 => 0x9ff107f24fca191311c404a423aa8a43fbe02400575bd425fdbf2a8a42b9a02400575bc0007dbafa8ec3fff83401575bc100fdbf
  | 2, 13 => 0x2aba5eb9a1e5bfffffe84061a0c545a146561a4ef0f83c6461a08f713fc247cbffffffeb401d1affcfe6bda0340600ef80db035e
  | 2, 14 => 0xffbfdbffffffa8ff103f247ca0d000014658000fffb43ffffee08ff103f2460a09575bc504fdbfd5c5e5765e1a5910104404a021
  | 2, 15 => 0xfffffe8408101d545a546581004ccce32f15f9f8f0103f25fcbf2aba5ab9b9e5f0575b80007dbe2aba5ab9a0642efbfdbffe63e0
  | 3, 0 => 0x4ccce32f1db9d0575bc0007dba4ccce33f15b9c6ecee3bfb43c4d575bd765fdbf700efc0da035a5888433f18200fa8a47fff8241
  | 3, 1 => 0x17bffefa2aba5eb9a1e5bffcfe7cffe3e5fffffe84005024ccce37ff7ffefffffe84181054ccce32f1db9fea8a43eff0240
  | 3, 2 => 0xc545a146579bcfa8a43ffffeffaf0b03c2460a005058000061a04ccce32f15f9e10f07c3001c00fa8a43cff82400575bc0007da0
  | 3, 3 => 0xf0583001c1afffffe84001059ff163f25fcbcfffffffff83404ccce32f1db9dd444a1465c1843aba5eb9a8643ffcfe3fffe3e0
  | 3, 4 => 0xfffffe8418105700efc0db8340d575bd565fdbffffffe9400502ffcfe3fffe3e48ff103f247cbafaba5bfff8642d575bc0401d1a
  | 3, 5 => 0x10c060301981c4ccce33f15f9ed545a5465e1bf2aba5ab9a02400575b80007dbeb33318d0ea462ef3f9a8400100d545a5465e1a0
  | 3, 6 => 0x2a8a42b9b9e5f2a8a42b9a0240fffffe8402121fffffff647da000f0783011c1ed545a1465e1a4fa8a42bdb8240d545a54ffe3ff
  | 3, 7 => 0x9ff13ff25fcbfea8a43fff02408ff11bf247cbaef0f828da03404ccce32f17bbdefcfe3fff7bfcfffffe84021208ff11bf247ca2
  | 3, 8 => 0x2aba5ab9a1e5f9ff17ff25fca02aba5ab9a1e40fa8a43fff825f30021c00a8043d545bd465e1a7ddcde76f5fbbdefbfc3ffe7ff8
  | 3, 9 => 0x2a8a43fbfe2e591f17c705bc3f7ecee3bfbdbdcf547bd46fe1e7d545a5465fdbf4ccce32f17bbc5ccce234181002aba5ab9a1e5f
  | 3, 10 => 0x1000040008001ffffffcfe63e0fefefffffdfdf4ccce204101040575bc00001007a8ee6bdb83458ff103f247cba0575a00007dbc
  | 3, 11 => 0xeffffbfff7ffe4cfcfb2f15f9efffffebda1f5affffc3fffffe0ffffffcfe0340ffffffffe7ffaef0f83cffe3e5fffffebda0340
  | 3, 12 => 0xfefefbfffdfdefffffffff9f5afffffffffe3e000000009b825fffffffffe63e0dccce36f5db9c0101000002020cf0583c6461a0
  | 3, 13 => 0xffcfe3ffffbfcff8fc2bda0340ee0e83cfe43c0faba43fff9e40affb5bcbe62e0fffffffffffe001311c0002423efffe3fff7ffc
  | 3, 14 => 0x4dcde32f17bbccd0d834f463a0dffde7ff5ffbdff8b43fffe2e0fffffffffe3e50000000007cbf0000003019c1fffffffffe7ffa
  | 3, 15 => 0xeaba5bffe1e5affffffffffffa2aba5ab9a1e5affffffcfe63e0ffffffffe7fe0000000000001fdff5a7f65fda510007c001801f
  | 4, 0 => 0x60a0ffffe7fffffe5fffb5bffffefa000001425e0a5fffffe8da0340efff82bda1f402a0a028000000eecee3eff5bdc
  | 4, 1 => 0x15f5fc301fdbf0000000018005fffffff65fda5dffdffff5ffbffffffffffffe03afa7eb9b9e5ffffffebdb9f5f05058000061a0
  | 4, 2 => 0xffffffffe7ffaaffb5bfbe7ee0affb43fbe7ef8ddfdff7f5ffbf08b85a3901e1ad575bd465fdbfef0f83cfe03409ff107f24fca1
  | 4, 3 => 0x1801f10001c0008003fffffff65fdbfeffb03ffe7ee05004fc041811ffafa7ffff9e5f7efeffbfbdfdfef0f83cfe0340
  | 4, 4 => 0xcab843ff51e184cfcfb3f15f9e00000000060a5faba5bfff9e5affffe3ffffffcee0e83cfe43c0ff8fc3fffe3e0efbfdbf647da0
  | 4, 5 => 0xff0f87cfee3e100001c0000003ff0f9fcfee3e3fe8ec3fffc3c06ccee32fb5bdccdcde36f57bbcfffffbffffffeffcfe7ffffbfd
  | 4, 6 => 0x142460a00575bc0007dbf3aba7eb9b9e5fff8fc3f6461a0fffffffffffffaffb43fbe7ef8afcb43ebe7af850f4fc3419d1f
  | 4, 7 => 0xfa8a5ffff824340048004001004cfcff2f15f9f0a08028900200fa8a7ffff825ffffffffff9f5f6e8ec3bfb43c00030180000402
  | 4, 8 => 0xefff83ffe7fe0fffb43ffffee000000009a0240ef0b03cfe62e0ffcfe7efffbfdd545fd465e1bfff8fc3fff8340eecee3eff5bdc
  | 4, 9 => 0x5ccce72f1db9dffffffffe7fe000003c000001f4dcde72f17bbdaffb43fbe7ee0efbfdbffe7ffa01010400020210004a40000105
  | 4, 10 => 0xcfbdc3ff47fb8cff583f647da0fffffebda0340ff0f83cffe3e0ef0f83cfe63e0dff5fff65fdbf0030181000402ef0f83cfe63e0
  | 4, 11 => 0xfffffebda1f40ffffa7fffffe5ffffffcfe034000804030000008101004042020faba43fff9e58ffffffffffffaaffb5bfbe7ee0
  | 4, 12 => 0xffffe3ffffffcfffffffff83400000000001c1f6efe83bfa5fc0ffffffffe1f5a10703c0019c1fff8fc3fffe3e0ff4fa7cffe3e5
  | 4, 13 => 0xff0fa7cffe3e5d888436f582008ff5a7f247da5fa0a03cff82400000003001c1aef0f83cffe3ffefbfdbffe1f5a20021800a0042
  | 4, 14 => 0x18005efff83ffe7fe06efee3bfb5fdcffffffcffe3e5ffffffafb5bdcaf8b43fbe62e0eebedbffe5fdacf8dc3ff563a0
  | 4, 15 => 0x1c1afaba5bfff9e400030180001c1aeaba03ffe1e40ef4fa7cfe63e5effffbfff7ffe20020000a0040ffffdbffffffa
  | 5, 0 => 0x2afa7eb9a1e5f00301c000040300402400000051000240018005fa8ec3fff8340efff83ffe7fe0ef0f83cfe63e02aba42b9a1e40
  | 5, 1 => 0x9a025a000001725fcbfeefefbfff5fdeefff83ffe7fe05cccff2f1db9f8ff103f25fca5fffffbffffffe000058000001a
  | 5, 2 => 0xfaba5bf641c0010f07c39b9e5f10f07d725fcbfefbfdbffe7ffa1545a4001e1a5fa8a43fff825f1000040008001
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 663 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 663 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 663 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 663 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 253
  | 6 => 3153
  | 7 => 4804
  | 8 => 899
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd22e7bb38907c996704a13db
  | 5, 0 => 0x450f46da44b7351c42bccfa9428940f14045431f3ea87f1b3e694bcd3dec846d3cf59fa73cbb3b063c852e893a5224d43944f96538b3ac55388ecdc537efab4f374778f1373f8b2f36a7be5934b9bf4f33e4ab79331050f9328ec03932570b092f85125b2f4e5dbd2ebb55ed2e777dbc2daccb432b332a5728caa8cb284c7d5727bee24b266511c62484254622bd888e21c5412a21add99d1fd1180a1e0a1c621de94daf1c9af9091b3bd515183c6ec9166638df15cd4bd71288d73d1102cae710e4c21c10e27707105c7bd30f4efb270e7f9e790c7a662d0bb9718b0b3894b90a0a9b4409e759d1087c878707470ad606d0fa3806bed1e100e1c54c00b3b857
  | 5, 1 => 0x88646e7386cdc7f1866d1d3b865b7f7385534cb1833333a88279edb8824812f0822e759980ca1d76805715427e8ed9d77adacf8f79daeca476f61e4f7699e29776492558745bedf47450e53a71f0c040715f2a9670862e966fe9a2246d76a2f26af93ce86ac248546ab0f7366a077de969e6cfa968e0873b68b8b71868a9349768676b496810478f67499d376688ab31667b3da461834d22611702975f6e8c4a5f2a1a325e4ea1875cc0664b5a8cae4b597668b55901cd995749452a565f881e564de0c55644910f557ed47552f6b40f4ef480294edea8d54ec59f004e3b3a394dded5f14d5fc0564bb86a8f4b814b9b4a8c563e4a0179ef46d30034460813a9
  | 5, 2 => 0xca530376c9cd33ddc96b5081c8f8d95dc8a2855dc83f936dc6d3366ac6ca8e31c5d5ea56c56b8f30c536e621c31d97d2c217fc66c214f250c2079c47c0318812c027018bbfef2646bf964c11be3505bbbddc0458bd8fe158b675a29cb5cb43aeb42eea65b3f2a4c6b3d2aeadb31dd199b16d15eaafb98c3daf298c56aeab6322ae040452adeb7511ad71d90aab82db32a8a9a582a890dc7da7694bd0a69ca625a537838ba2f47c62a284f8b6a1b28895a1377be19fb505e69f8b7dac9d9691349bc51b639a1bf48d98d1e19196378d7694b6083893c0fc9891b457a9911eafa6902f80258ecb61ca8ca89ed78c7893fe8c0fb1cf8bdcb8c68a9f5f5489c742fb
  | 5, 3 => 0xfffa7267ffa06697fe454c8efe122b5bfdc5d6eafd9dabf7fc44cc24fbc3afaffb1cc49efa210620f9f6df4bf9eaab03f967bb3cf824c14cf6ed9fe1f6c01673f6874ecaf5c9a3edf41e4200f3c517f1f395ebedf0464539ef8936e7ef0e064eed5bde0dec698e51e88613dee7a96909e718af75e712a963e6c34241e670b09de4147898e36272bce1c3afebe0609cf4de92ca96de736590de685cd6de539c0fdd868a45dce25b0cdcd64d48db76a232d6435d74d5eb3198d5762f60d4c86ed2d491077fd41ef585d30d192ed2d02eb4d24a8c59d1eed44ed02b0604cfb92518ce94b8d0ce1fd684cd281393cc9046bdcb2e7a33
  | 6, 0 => 0x466430f045409c8043ca583043543f6042e41d0041d4e2b041a831e04170bfe03df1df803d201c103d0493d03cbda9603bc0ed103a9a886038485270378ba67036fb926036a837a03604083032c55170313e88903093f3002f5b12502eecedf02d338cd02ba592d02b1948102911c0a028a5d3302697279024aaccf0248016402412e6a023fab9402330c520218a51f01fd8ed101e5125701d122d001c3bc7d01c0354901883ec2017eb98e015cdcff015c0f5601319e5f012e7a7201227dd600ec726f00de84da00cefd4300c078b000bf18a70084b00c0079fb6e006f9cb6006e230e0068a47a00425c0f003743a8003609f0002ccf6d0006bf6000036223
  | 6, 1 => 0x9fa4f0909ec054009cc29a309be471009b1b61e09ad1b8409a47eee0996e77409806107097f4255096699ee090fc5e1090f918408eed87808d7f62e08d5a8560891d62a0889d26708816f3c08707bd2086919d608398e84081eafc007f5c40707e1440e07a6014b0792cf54078a44df077b1b9f07729535076d84b0073aaeb3072b87450704dcc006f1cc1f06f1a04d06cc847a06b7100a06b6b95906b4f2c0067123780670b57b06707a65066cb90806664757061e509a0610723005fcea2e05fc3a9f05d9babf05d0877405adc5de0562f20a0562d04b05367c9604f5ccde04f3bf1b04eae2d104e6bdd804ddf16c04da201404d61aa304abb25f047b02f8
  | 6, 2 => 0xe9fc0db0e98a86d0e969e9a0e8ccaab0e79a70c0e4057e60e24e5ca0e2146200e077a7c0decba120dd5e0f00dd17dbe0dc885e60dc001ce0db59adb0d891f440d7c24a20d7363490d61dec90d5b019e0d5a6b340d15cbd90cfda9bb0cdfcb070cd40eeb0cca1c8f0cbf84090cb363a80ca964e00c921fc10c8860980c84a0910c72c79a0c4be6790c4514960c3c61730c2623aa0c20d2bf0c0bba520c00f4630be213320bceef890bb7f2590bb61c430b9452300b8e50c90b8d45860b7d77290b78f2cf0b7126830b51386f0b486ca20b3f09b90b368f5c0b35739c0ae2bcb20ae213d90adfb0810ad4da5a0ad15a180a9470930a895c6e0a533d690a33c965
  | 6, 3 => 0x14305e64142a7c0613ff4b3a13f9f83d13f8a57413f2ead713ecf13913ea5f4013c8854913b89a371383bb1113797230134452dd1344276f1339bfdf1327e2a613117ea013066f9b12e11dde12b7be2112ad981712a86824129ed2e5128e1422128af9ab126c23b31263f20b12570003123ece331238dcc3122141ae121569601206649d11e92e6f11de72021182c6e9116a4664110d263310fb6b4710f254c310ef39b010bbc7a410b9261510ac4a07102522e310241e6c100483140ffbe5d00ff9c9c20fec37ea0fe19b780fc2b6760fb71aff0fb606520f9a1f1c0f8ec4c40f6a17a90f156b9a0efd143c0ef87a470ecd31130eccb7400ec4c4dd0eaf12d1
  | 6, 4 => 0x183e507f183ccb2618291d7018055b8e17f24f6d17ee612f17e3b74217ceac1c17c61b3817c33ecb17ba9f9317b5b07c17aeb04417974bbe1790729317802805177ccf90177c24c61774b1c9173fcca617365f7316e599de16baab0616b0d7b016ab8c8d165bdebe1658ec56164e746c163922ab16211341160be53615fcc20615f4499915f13b6815e6266715e0b7d915b3fca615b2028b15ac651c15aa80d115a298ce15a12e6915934ec9157d3028156f69b2156dad4d1569a54f15630d9015550070154549a6153d1f10153bab1015341b65151e4b42151b48d314f13ae114dc3a3b1490f1a4147c8a6214764c2e146dd6781461d1371449d70e14498cb9
  | 6, 5 => 0x1e3d468b1e3d10741e1583461e156f2b1e06cafd1dfd78451df47c031dcf366f1db68e881d815c911d76a0241d6bb1451d4bb1b41d4a39ee1d423dc31d2b956b1d2197c21cf2f9b11cd640311cbb39bc1cb0ccd01cafa5921c6ef66f1c660f9a1c6528f71c4478291c3f04a91bf6e3401bea85751be35a7d1bcba5351b9c5e751b9c1f8c1b8cb9b11b7b08ad1b68ad511b5ce8941b4d26fd1b2f0cef1b1033f01b0bdd801b086a1c1afba9e41aef12c01ae6d1ba1ae554351ae042511addbb141aace10f1a97ec0a1a8175fb1a755d051a25e1dc19f0853419e0fc1619b9c86819853d64193396201916829d19151d4818e35781189b0450185ae1601853f3cd
  | 6, 6 => 0x22ea163d22de797c22ced8f722cb4d0d22bb420522b940ae22b4741e2294f14b229311152282f52a227c8dde2267d0ef226708b822607b99225ab5d022583f37224529f2223769d322244fa921f6b8d121f40ce021bf6b8121b5e52121a84b1b218c77bb216cccd7216579f921574c5a2152f5802142aef32137771720ed7a8a20c2b35620b2c56d20a75a51206daf69206cba952054bf80204765262022a1392014f6ab2014b8842014b521201177211fe561881fe205301fde28751fb935101fb469791fa3997b1f601c511f3ea3771f3ac0ff1f29129f1ef721761ef069d11eec1c211ee09f6b1edbcd221ebd7f301e8df7c81e801e2c1e630a181e5d01b7
  | 6, 7 => 0x28a847bc289b25d1288b475f288899a12884ead128794e86283ca4132837f896282d00c6280302af27f50c6827f1c1e227e8e49627dbdffa27c93ce327bd1c6c274e1fd02745314b2719e1eb26edde9b26ed46ef26d40d1c26d20e7c26b4e9aa26a6961026974f9b268be3f126853a2e266b3d2326256c40260bdf76260468cb26040d3a25a139d1259f093525999f73255e7424255976b32555f472254f6332252ab5a324fc96af24e50272249c3a6a249bdb13248274aa2435e1a1242f36fd2414641e2402d8e52401ce5123fc7f8523f246c523bb004e2399ec3e2374b284236d9ba7235a7cd0235368e1232d1b4923293976231edcd32315db4222f81587
  | 6, 8 => 0x2f16dd022efbabc92e82f8dd2e82445f2e70b9d82e6423da2e4966a72e3cc1062e346ced2e2d1f6d2e10aad22e0e27082dfd47482df8a9bb2de0d1bd2d7eac952d5799a32d4ce9c52d42f9ae2d07191c2cf026d02cecc2542c9b2d8d2c770fda2c7694a22c6ef2492c54b9482c50ffed2c38422d2beccdc72bb3a9b02bb374cb2bb242222ba9dc9c2ba766932b86667e2b5c24492b5a38982b4fd7bb2b3d971f2b2125c52b074ca92afc5e8a2ab3b9702aa188d72a7230182a6414de2a6115a22a4eb8fa2a4dd72d2a246b7929df53ce29d149bf29c9f84529ba25f829a86eef29a07175296fd97b296b422f290e566528faa80a28f3295b28db3c8428ae58f3
  | 6, 9 => 0x33efa1f133d88edc33bf6f82339958133394d5d8338f24783387c5c4336981e93338edbe32fd840f32fc7e7c32eb00db32d72e8932b9d01932b1e5453297afd93279594632603d58325beb013253ba8332432d4e3242f31f3221e5543202b6b532016be532008a2931cbe82831c5695e31c2f66d31beb05531b7935631ab09963176bc313166fdc3311ca83631181690311068d031088d6930f1c3a630e3981a30cf2bd030c2e3c530bf0f113086c3dc30835c2a3062a61e304c501e302988833022a2f9301c41fa2ff890fc2ff09e262fef28b22fe945e12fdf03d02fd2dc832fbc4a302fa4939d2fa3511b2f8f828e2f58d3ac2f4cb9152f4a7af72f1a249c
  | 6, 10 => 0x39a098a93965b8dd3914317e390f400338f16ce038e19562388cacc0388c9f91388a91db382f066c382e8b053827a0bb38086d1d37f221cf37e89d6237c9320e37b0a89237aa784437a7751d379ebe63379a7acf375dd5b43754c4bc37465a0a3728db9236e5ddeb36da6ddc36c282c936a6dd223690f0ac3646fa25363d9729363807c636369b913632bfca36174357360c7d6135f54af735f4bf6735e6054f35e2b9c535c6228235bdacab35bb7dc435a7f2f335823129357497e8354eff1c3503a5e834eea3f034eb57d134ccf22434c46dae34bd92e334bd11df34bce12034ab5128348da058347e791334736aa6344e166f340b27be3407f3a333fd04f0
  | 6, 11 => 0x3f2774f63f25fd303f176c783f0c7da23e832efd3e7fe5593e6d06fb3e51fe3b3e2fddfb3e254c1c3e0d5f453e03c9cd3df7af273df477883dda6a7d3dbabc623d8a85d33d873ab23d7b1e3a3d6e69073d5984713d45543c3d4337b83d3209773d2b01b03d277efd3d2128443d1661193cf8f4c33cf74d003ce2c1c13cd8ec353cc117773cb78f853ca91edc3c6e390d3c5a5e5c3c394efb3c2d8a3e3c29442b3c12f9aa3c02712e3b96b5fe3b8640143b70bc2a3b42d3a23b40bbba3b3d39543aba15463aac87bc3aaaf6cd3aa6f48a3a9af2043a8d4bb53a7cc81f3a728eb63a53037b3a3e0e763a36cad53a2a2cb73a1725333a0064ae39df606639cbb2cd
  | 6, 12 => 0x43cfd02243b316ba439ca8dc4396469b43883c364382a306432fedd2432eb47c42b3a3fe42b37b3242ad9c65427f886c427f0c86426ebeb54267d0634227812d420d2b24420ae95f4207f9fc4200105841fabde641db5204419260b7417ae7e7416f629441680a43414e6d8741481d32414271cf413efd374126cadd411eae8041023b9040ff086f40f26d1a40e519f640d6f28840c4a39b40927dcc40903154408f48fd408e470a4068871d406493374059996140518cbd40410a5a4029d8554027ee41401fce32400297c43ffca41b3fec57713fe5dc313fe41e243fd93b873fc1588e3fac35253fa021c53f9460bd3f76efb83f494a103f3d9bc83f313b65
  | 6, 13 => 0x492f27b14926b51048facd0148f63de748e46cb248bfad1f489ba4aa48893a7a48758c604845aa8e48354be1482ea13d4809514a4802432547f0c1ec47d9102947b065f8479899714792601947741cc44736b044471fd75b4711a02a46da053546ce433746b0c40f469baf4e469920844666ae12463f6c2945fd0a6d45f004a845b770e445ac23c84584b1bc456488d045646ee345640c09455f5faf4546b16c4542974f4530f0f1452ab3bd451a7cea44fde6ff44d58c3444c0b13944b14d464490e0b444907b3c447e59e444712a8644690c9c443e78e9443c538c443a52a844363b4d442eb0b3441b71d3441932574418a12f441460eb4407ad6e43e15ace
  | 6, 14 => 0x4ddac3214db990384d968fc54d88d0384d35fbda4d2f73754d24cf014d036bf84cec83cc4ce91c1a4cdb938c4cd2c47d4cce1ae64cc6026d4cc3dd6b4cc370e84cb28eaa4ca52dd44c96493c4c9646ce4c959ce84c6b89114c64bcdc4c5c3f0c4c4a84764c4635e04c3c0e534c3b2f7d4c2aabee4c0c40cc4bfb79cd4bf9a27b4bc12d774bb20b334bac4ae74b70540d4b5052af4b47045c4b42168b4b3f3c714b225d2b4afed89d4af845434aed48db4ab453ea4aae0b854aabaf384a9812e84a8661294a7549114a6d59854a484ad24a35c8a94a23a40849fa38ba49ef03e149e704fb49dd73e949a58d674984b28f4977f157496526c3494d6eaf49473550
  | 6, 15 => 0x54464f31540d544c53e62af653db806c53d9765f53cc36675391b86c538acde5537eb148534dc096532cafce532180925317ee9052f8e23252ee994b52de306d52c8c7e152af33cc5282631d527c935652571758523d8097523a04325207ee2352035be551f33a3851d9243351ccf5be51b439c4519642d4518ce16f51733a11514451ea51425dc850e4481950e013e250acb27550998afb5046d1445040535a4ffc86634ff7b9d84fec38074fde0d8b4fc732c24fb7725c4f88616e4f85d0be4f85263c4f73fe6f4f24e9fd4f2090054f1835854eade3db4e9257c44e838fd64e66e07c4e4ba9544e3cf9254e226b744e1594024e156f194df0029d4ddec60e
  | 6, 16 => 0x590310285901f2e358eb1bd158e5397b58e3a50958c594b358bcfd2358afb4c058a9430f58a3698a5896ffd45861fc1b584d05f35823d83758020ff857fceafe57f5fde157e59df357e1921f57d6ab1057a5cc035791d09d5779784e576c7dbe574e04e657409d3b5738c896572ce0a75728973656e3265956ddf22b56853fed56809048565b5541564852af56459d3756286e6c561e8f4b561a377f56173cb7561503e65614cd1a5604df5d5602fb7755f3873155c4d39e55c2541555b18236558bb072556b24e95547af4a55285395552208ee550b5e4854e6a31254ce961054c5217854ae798154a5057f5494c65c548e238c548da887545997b754581ff1
  | 6, 17 => 0x5df820a75de249535dc250ec5da569285d9ef9a05d955b975d7279405d6f03015d4107435d3edab75d2ab0f35d17d6125d0338e85d013caf5cd7707d5cccf97a5ccc58265cab12795c89fc1b5c88e42d5c86ba0f5c655c985c2df5455bf4fbf45bf18c0f5bef0f945bedae3b5bd981d55ba9e2845ba4763e5b9d936d5b62a2885b5005255b4e44675b4b64ed5b43f8ba5b31d4305b208f905b18a40e5b141d745acf521a5ab38f585ab12b455aa641d45aa40cbf5a8cae4b5a6370cb5a5cd0885a07aef559f429a759eb066759c60ea159b7e782599658e7596c9ae7595c0158594f85d9594ac3f059491b8e5947410d5946bb15593fd2b8593e7dbb59349182
  | 6, 18 => 0x62c3f42d62bb5c4862ba083162a76b72627ddbbd627848426274ae0c62681e9b625554916243a8c162405679623d605b621d6e0f620c3fce61f4e40961e60ee761d2dd3a61cf413a61c51f9f61bcf56661b8b57261890225614acdef611e80c9610bd9af6108626f6107c09560f85f0360e9bc8d60cbf8b360c081b760956ca7608c3e2f608131c360715f32605d4f9a604ea758603c7e00602fb5ca602cf47e6025a9f4600ab5a35f7b84e45f66f0715f3284f45f1c9e2a5f19c6fe5f16df6a5f11012c5ef65f605ec6a52c5ebab2255e836d345e74b1945e7128b05e691f625e65d0485e60f6035e4ea1875e3235305e2f1b065e2a011d5e177c725e168f73
  | 6, 19 => 0x67e1568d67bb5db4678bee40677ea6c867734ea967404c12673a1c6c6701574566f9338a66bf861a66ad06a5669c747b668cd2c6666d7807666c970e665b7db8664eb402662aa980662926356628f7e56624a083661766a565ff227e65fca6cb65f67f8265f535ca65e5451865dc3a2a65b128df65a76f75655d4c1c6555a33e6541dc0f6529b0db6512789d64fc20fe64f9558364d7174b64b67aa5648bfbc0647c764d645d27ba645c14a8645396326440749a642c2a27640d966a63e61da163bb1afa63b96b5b63b5b29763adcfda639a3e1a637dcc15636a52736365f1496350b78e6341b5bf6339970b633442d0632b41c66315c2136307a40662ef45bf
  | 6, 20 => 0x6ddec0f46dd9e4066dbb91856d5d4dc16d2d356f6d257b046d20b6cc6d13b4e06cf061446ce125a96cdd44286cda46d86cc90c1d6ca3e0b16c8a24406c76c0d66c470ea66c2e4b726c20a5576be0ff396bd6c7856bd59fbd6bd26d996bc406c96bafd0386ba26c6a6b7905a66b5c8e456b25a9f26b19de816adb1aee6ac248546ab6a0986a936b476a5a76566a471a206a3ed6696a3c6bda6a315ce76a110f2369ef4aab69ec914e69e6cfa969e6507b69ca635269bfcb48699c414a69904ec96960a01c694fe006692a120468edf76a68cda02c68aa067968a0ef6d689eda7668714766686fcfa0686f9e9f68374551682d5b3f6817ae0e67ef60d467ed7c89
  | 6, 21 => 0x73b9c95a73a6097a7397d8a37309a59872ef6dca72d0b0a772b0ab2172a49c01729ac213726174b2723ff342722e3f2271b8dcd071a01dd6717dc80d717dbcb771619400715d209f7135661a712eddb5711796af70e03de070dafdcc70d0977770c0867170b2846f70b02e3b70a27f4c7095b10e7089f17370800c2c707f3526704640357041ed25703777bb701e9a3d701d6163701b654a70123227700833536ff0f0146fdbd14e6fd531076fcecbca6fca799d6f95537a6f88ac4c6f8052796f64937a6f5142a96f45fdfc6f18f09d6efe35746ef1c6096ee55f7c6ee453ac6ed282d56ea6c4f46e8fcc266e3e271b6e3532e96e17d1956e00eb676dfd5d4c
  | 6, 22 => 0x7893eb9a78937ade788d12c7786c39b478371883782f5f22782415f1781a9be3781300bb780c6b7477efbb2077ea519077e9c1e877e0a29f77c1069477a7ff5977a34f4077a096e077837e867772793a776db15b77539cb6775298117720ead276f3344476e6994976c915ce76c0602576b2f317769fd83476734910765d2d8e765a3a997654fb45764d3db575f2a47875e88fc2758cf488758c4baf757e7e9d757cb4ec756af60a7566191c7561d88b75547405754c8622753ea8697522330174f8ce3e74d7ed0374c7b75774b1b01a74a48b2374a37751749b4faf7484140c745e265f7457a44a74391d8f73fef70173f7241873d4b76f73ca8ad373c141c2
  | 6, 23 => 0x7e65bf5d7e1ba9fe7e0587877de1305b7ddc293a7dcd4f517d8dfd717d85a5c67d5bca797d4f8b6d7d49b17b7d451c0c7d3f5a427d34a39b7d2377b77d20331e7d1ed5c47d165b897cf4a08a7ca8ad4f7ca423e57c726ed37c68c5997c49ea547c38b94a7c17369c7c0546a77be6a5ae7be36d2d7bdad6027bd83eff7bce973c7bb3936c7ba536437b84753d7b7ec6907b7e3bda7b6329227b56bfe97b3832d67b371d057b31fcdf7b24c64b7b12e2e37ae5d14d7ae3893f7ad09db17a98c0657a7af44e7a45fd4f7a2c0c1d7a1a3cad7a02f2f479f1ee4479dfaa6379b23732799a4c1378f34f3e78eb4ea278cf778e78cf1da078c9009b78c7d28f78a44247
  | 6, 24 => 0x8333049f8332e5ce832dfa398324343f82f5c9a082f3bceb82efd65982e39b8d82dc8ab482d62f5382d256fe82a1f43a828eb7d582899990826889a282642736825f5830825e84be8240950c8219110e821086648208b7c082079cb081fb2ede81ba68ab818d76af817ff1528178f5c38168ae01815cdfd98145593d8117405280f9925780f5ca7880d6d68b80cbc266809e816f80972c9d807fbcbe8038f7f6801439a27fefd26c7fefa5537fba106a7f997f927f8615f27f85c0f17f6c39c97f6993eb7f5fb27b7f5ca7787f4331e47f39b5777f313e707f18733c7ef032df7ede61ed7ebfe96a7eb988177ea430137e93fba57e8202c77e7b3de57e68e674
  | 6, 25 => 0x8927abbd8923a68888fcfe5588c5b79a88bfa70188b861408888c9e7888464638825b57d881dc300881ae44f8814efe1881207cd87fb027a87f0511687e468bc879d31878798e6a78763295087618020875f9cae8736f24c871d9f518707696686eeafff86edb7cd86e788ba86c22218869f55f68693b6c1868a4b4e8667ca5d866788db86567c45864aef5b8643348c8610ae938604fe9385cf1a5185a4a12685910990858efd6085885d5e854c63738542b6be8533751e852dfc9385072ad584fccbd184d4a97584c7763b8496b63b8464003e844f74c18443baf4842f7ca084075be38402b1a483ee054e83cc5c3b83bca44b838ccdae835364888349f456
  | 6, 26 => 0x8d59a8068d5638b28d5005f68d31cbf38d181f748d12c5608d11408e8d06f1338ceac1a68cdd875f8cd2b9a18cce877f8ccbebba8c9621f18c95ff338c810a2e8c6f2e898c5cd5bb8c5ca18e8c5455898c3920048c36af918c315f5a8c2a58838c28e0db8c1a99ab8c1191678c0c482a8c0b847c8beecb148bece6c98bd6e31d8bcc4db38bc7f3168bbabf1f8b7e11088b7c734b8b7bf62b8b766b3b8b4eeeb38b3c53968b21deee8b008f088afcc5098af066f98aefa9758ae1053e8abef05a8ab0a15e8aa38bcc8a19a66b8a0bb2918a0a542789f5a01189ee677489ea70d589d6ade489d54c6a89a720b08990c85b89904920898a21e18971fa6389460f62
  | 6, 27 => 0x92ff721292fd9fb492fc990692f9ae4292f67d4e92f2b42092d5827f92c42ceb92b7f21192b7c88792a9604392a4939c92a2befb92786cfa92717450926c2a4891f3579691aed0a991aab75291aaa5449198425d919631ea91869da19180cfe59165976c915efa7b915a68309120210c9117180b9114ee2a91071c9d90efa89690d5002190d0b676909dc90c9070b4e6903ce3dc901031508fcae3268fbac6db8fba84368f7f64618f7d3f358f66dace8f39f69d8f346e288f013e468ecb61ca8ecb003b8eac06278e7837368e6a85208e33b0768e30c7278e2253208e19cec58e13f7218dfc55588df9f5508dbf35888d8b937a8d856d128d7584e38d693b44
  | 6, 28 => 0x9852c3d297ca9a6f97a78488978028ab976f113f97680ef1975755309746b94c973ada81972a7c9e9720cc78971a6bab97151813970456809700bb9196ee9a3796c0ca0096b769d6968d735c9669206d965d1dac9656ab72963af796961fcc0c95fe23e695b8d3ea95b07dad95929fde957d26f7957846259571b03495615a349538bd51952ec08b950b4d7894e3193a94bce7df948e32039480ae8c9474301b945026dc944b700294425858943be315941e23eb940a026493f1ac0093ca2cf293af7d9e93a1ff029397e21e93974d589391693f93874b00936920fd9363fdba934c3598933dfb0f933cb471933a6284932e8ddf931af494930e94d0930aa0f7
  | 6, 29 => 0x9e7a5e8e9e5e91929e3c3eec9e28f95e9e0ed0e79e04df469dd912a19dbaeca89dab64c99da7f9489da7bbe59d80f9859d7ba7379d754a169d5e41999d54a5d09d13f6189d01ece59ceeb3589ced2af59cdeb41d9cc95ce19c9eb7e69c7505459c6d2e439c55416c9c4fc2129c0cd8349be969499bdedbb69bdbf1b59b7e755f9b6f79459b4c94059b4b58af9b3a244d9b3464769b27740c9b1009c99ade55429ad686ad9ac6fcda9ab9054f9aa873b29a8ad20e9a84bb4e9a76c01d9a75c6029a632e5d9a57412b9a12af3a99ffbf5f99f0f4e0996cd428994de312994b3a72992c16af990839b89904299798d8bccc989a8c02989494db9885995798652760
  | 6, 30 => 0xa45089aba4336107a4216faaa409ce84a3f6d802a3d21575a3c19300a3650c91a3548f93a31bb4eaa2f30394a2e8117fa2d5032fa2bf86f8a2bdb63ba2a785a8a29bec0ca29365e5a27aa825a2695ffaa24f97f8a24b44b3a2467e08a1e6b778a1d325b8a1c821f4a1b79a5ca1a1514aa1745b98a1698f59a14cbc6ca143ebbca13ec482a137228ea11bc242a10d01b2a0f3d190a0ebcabba0dfdc29a0ca1f21a0a99746a0905eada08782e0a058fce7a05401afa00e13e8a00cc2939ff8ca349ff633e59ff073449f9abfdf9f8ffee79f811bd79f7d33079f67cab99f4bc92c9f4667b09f3f73b09f2f7f849f2c17d29f21f1cd9ef473049ed944f49e8ae242
  | 6, 31 => 0xa9523908a93c2525a91aa4bca9196e18a9032beca8fc3611a8f0b9b8a8ca7341a8c38c00a8bcff48a896207ba887b5eba87024eaa86ed732a86b6a24a861c845a85d3337a83cc3b8a835cc5ca8255610a824d6e1a8248a9da7fe6a96a7d1b6d3a7cdf342a7bb124da7b55ee0a7a39711a7a1fd6fa7828b06a77709d8a770fc0da76b4f4da7094bbca707d3f6a6e4c227a6e2ee17a6dcc805a6d7c214a6c15be9a6b9e057a693da39a690344aa616ffcda60eee3fa6000287a5e75ea4a5c1ad00a5ac3647a58ce0efa5857a0aa5363430a530a537a503a870a4eca6f7a4e7718ea4e0dc78a4d18ce2a4b8fe18a4aa9c84a4a6ab5ba4946556a47f26fea4558612
  | 6, 32 => 0xae0f20a9ae018e1cade9db15addb651fadca8e56adbd80b2adba198dada75d31ad7ee59aad6e61b2ad59d44aad1d3b4aad1973b2ace2b911ace13bd3acb762faac9ab39cac9a31b2ac986876ac970008ac8977f1ac78dc0dac6edc2aac652265ac4cc4adac4c8e6cac39d305ac2e37d5ac251fbdac1e2b92ac02c3faabf01458abd57d2babbf961dabb1a6e8abad1df2abaa8977ab94ed80ab8bfbb6ab89b6cdab894d78ab7f81dfab7bd72dab581427ab4ae430ab4400baab1f5bdcab12265dab06d3a6aaf5111faaca7940aac7e744aac4c29faac30b8caaaccf9aaa9eb152aa968f47aa804d5eaa6b9064aa6479c0a9a33a68a9978ea8a98398f3a96132e7
  | 6, 33 => 0xb3c41c7cb3c18191b3bd0503b3bb7c2db39d4d71b369e4f5b353406fb3503a89b3395308b31f8ef9b2fbe44eb2d0d078b2c42d7bb2b31c46b2b0c363b2af95f1b2a3c220b2a00218b28b7570b286c891b263022eb24db15bb24618d9b237de9fb219bac1b2141d54b1bee536b194ccd3b18b9460b180b75fb151ff50b11efbc6b0e5bad3b0c64378b0b62913b0b09820b0a8cc00b085b193b0819fd5b06fd9bab06ee081b0512c3ab04c36d4b03b1c5fb03a9b5baff80abaafb47eb2af4f6175af1575a4af05f3f6aeedd7e2aee38c26aed828d5aecbdfe5aea85850ae787120ae6d39e9ae6486e6ae57b51aae4cae06ae4c6ec9ae30a9f3ae2bd887ae29d7b2
  | 6, 34 => 0xb8ab0c19b88f8bffb86c21edb8582f78b841e606b8252655b821e9fab816119fb7fc6b79b7d9a869b7d4727fb7d107d4b7a90988b7a047d4b788427ab768a911b758ea39b724eecbb71b0954b71a1d14b71533abb7102ebfb6f8fb28b6c5d4eeb6c29501b6b20d57b69f1060b68300adb65b39aeb65385efb6538381b63f2473b63d47e4b63d29eab62d801ab625f451b6187b80b5f0cb92b5ed3c51b5cb4dddb5c811e9b5bc6624b5b50be0b574c2ceb5743a2ab55d00aab559d270b5493530b5437567b53fea7ab5381fe7b52cb802b52bf87cb52017fab51f80e7b4a47090b483280bb461f716b461afb7b4458a1bb4351023b433f8c4b4081b57b3de26c4
  | 6, 35 => 0xbe24f9f0bdfc9602bdf2f808bde2bd91bdd2414abdcff8b3bdadc90bbda6594fbd8fd1fcbd66edaebd31a824bd271bf1bcf51f36bcecec10bce03f7dbcd666ffbcd131e9bcbc907cbcba1884bcb729e8bc9d720ebc772d94bc1cc162bc1510d8bbfa68c4bbe27bedbbc47ec4bb9cd81abb698a2bbb49228ebb446de1bb43c2d1bae3eb25baaca10bba9fd998ba9e2218ba9d4a84ba910749ba1f8d4cba12ff39ba05680bba03afa3b9f439cab9cee9f8b99fd90ab99eff91b99d485ab9968a82b98347cab9713acfb9711a74b9653685b941c1c6b93c7dc9b93bf145b93807a1b931e345b921473bb8e829abb8d08cf3b8cca34ab8c66859b8b8baf5b8b29ae0
  | 6, 36 => 0xc333c1bdc32ee9c4c32b8212c325c5fec31a87c4c2fcb117c2e99638c2de3ccbc2d8af34c2d474bfc2ad61cdc2953df6c2945891c28bf70bc28a2bb3c280e2e6c25e6102c2531413c24bb30ac24b2f0bc20301f4c1fa7d18c1f9021ac1ccd65dc1b8e219c1a9f581c19b6e3ac1882a01c139d54dc0e4e6eec0de5449c0c8c721c0c020cbc0b8461cc08a36e8c07e302bc072ccddc060a091c05fca4bc040844ec021bcacc01c56f9c0102f5bbffe8d3dbffa53ecbff52e4dbfcc8291bfc368e5bfb1dd61bf746d33bf5e68cabf53aa4fbf3fcb31bf39808abefce039bee60dacbebd2cbbbeb94159beac3df8be6cde6dbe61d6eabe594522be5099bcbe4073e1
  | 6, 37 => 0xc7697bcec768a431c75cace6c7573f68c6d0b0cdc6cc845bc6cb0205c6bcc5edc6a173b7c6a05bc9c67f176ac670c152c66735e2c64853fac6456ce1c637a140c62938b4c629356bc60a7666c60903abc603bde5c5fd5e6bc5d1ce45c5c15a20c5bbeddac5993c20c581dd72c564a5cac55dc72ec5545006c538072cc536acf6c533ce90c52120bcc510d5eac4bf3c09c4bbb931c4acc54ec48f1b34c477af4ec46f2927c46e3d2cc46a673dc46890d5c45ac750c448c592c4229849c406c3f6c3e3198ec3d8fb55c3c68202c3c4a733c3bb6038c3b3b1e9c3b38464c3ac2ab9c39fd673c388da78c3769d6cc35e32b1c35cb975c3564fe8c34ccad8c345d1f0
  | 6, 38 => 0xcc3d2274cc22a61bcc10aa7ecc0061bfcbdd47cbcbba2968cb9cc24fcb928fa4cb8d5c6fcb7135cdcb5b9707cb23a944cb1fda0bcadb2d6dcad9106dcad7f953cab7d73dcab57a88caa8a3facaa4c746ca9ffcf9ca95bd59ca62abceca446c1aca3cd449ca222d3fca053551c9f25c41c9d24619c9c932d0c9b8048fc993ab93c977acdcc96d19adc9683370c95b213fc959e7b6c95923d4c951183ac9329a1fc91ee96ac919ecdcc8e9b557c8c17b7bc8a2587dc895b14fc8786d9fc8781b9bc848c5bcc83b95c5c832614dc82e070fc827eabec7e9128dc7e2e624c7d9c888c7bd9831c7b355d3c7b29091c7adf1c2c7a2a670c7a18d9ec790d436c77aaa0f
  | 6, 39 => 0xd16ec878d168c1d4d1628c01d15fdc57d1583958d1424602d131b6ccd11892ced102e522d0cefadbd0ced859d08bdd3fd07870dcd02ede41d02c02fdd0158692d000bef7cf97e219cf8817c4cf78950dcf72fbeacf61d17ccf5953abcf470ed7cf352890cf32882fcf289d6ccf2017becf1c2127cf1bb415cf171212cf16e621cf14f124cf13e6fbcec7ee0cceb56a8bcea35d1fce8e225cce872b8dce5d73a6ce57ec36ce1f80d2ce162f01ce0f5a88ce0b4c80ce03c138cdde7aa6cdd1faf3cdd1de6ccdc9abd4cdc154afcda92b94cd830333cd6d55c6cd6794f6cd56adafcd545de8cd4dd7decce296e8cccc8bb8cca6c8e3cc8b0cfacc7c7375cc45eeac
  | 6, 40 => 0xd68b370fd686af28d67ca56fd6381cf3d60f57f3d5f9a85bd5bd946ad5905f6ad58a8a63d586412bd566c25ed55324bed540626bd53baae0d539a32fd51552b6d4f151f6d4e591c6d4d1b38dd4aae2e3d4a83640d471edf2d440a11bd43a869fd41e9489d4080751d3dc439fd3ce3538d3cc069cd3ca8f6fd39be293d3982f40d374f35ed36f40bdd348aed1d3315ec6d316ce88d3022788d2e17d27d2b91f71d2b65212d2af4c9bd2a7c290d2a4e1f8d2a224bdd2a206bad29c81c1d2593eb2d2555ac5d24da9f0d247776cd2301433d20440a7d2033f2bd1f5b3f5d1f2e5e9d1ec3b45d1de03e0d1daf6b3d1c0e224d1bfdd2dd1b4b306d19c6ca2d18e0737
  | 6, 41 => 0xdbebac1bdbcd1d99dbb09fb6db9fb214db52d297db4cddb6db3264eddb0dd160daf27568dab115c6daad28aada9c8d25da86b91bda7903a0da4ef925da3a39f0da2b545eda14db38da14d953d9fb7a7fd9f035d2d9a9d20fd9a47bd8d9a14be8d983a3c5d97cbaabd9780b9ad96b2b6ad9436ac6d922355fd919b5add9173ce0d8e9d8fad8e85ef1d8e251aed8de2a0dd8ce7b18d8c8dcaed8acb240d8972f38d88beba2d88a24d6d8886d67d864b9dad84caa85d81e1f84d815e478d8121609d7fccfadd7cdaa5ed7c3da68d79ebb6bd77c86cfd7772a40d74e1887d7127c7bd709b0d6d6f59bdfd6ef228ad6e0908ed6d43ee4d6ba5623d6a3a6bad68bab70
  | 6, 42 => 0xe0b33483e0a73a57e06ee98de06a490ae050658ae018ef49e00c5763e00a1c14dfda47cddfc81d7cdfbecc0bdfb2cfa9df9219c5df8547c3df826da6df73334cdf6c3104df612a4adf562005df3ccd25df3410b5df33af5fdf0a3929df0306bfdefb5591deea2750deddbc76dec927b6deb912a5deb22a41de8c3018de844307de73a723de6f1be6de648a05de568b86de4103b4de34afe3de0f2106de0e9bb4de015d65ddfa236fdde79403ddd4f4a7ddce5438ddba6133dd92fd00dd82b20add7f4f4edd7ae87ddd605563dd56ea80dd3e145edd2400f6dcf7b9f8dcf50e73dca70f73dc9ac6f2dc488e5ddc45b6bedc3ffd25dc27dd9fdbf17778dbeee8ae
  | 6, 43 => 0xe64943e8e6479623e633e38be62ff6d8e5eb8f4de5d34e12e5af2617e5905a2ae580f6c7e5677c8ce5519088e5219532e50aad06e5074554e4ddec5de4b47276e4a51eabe49c56c0e43269b4e3fdf77de3f39fd9e3f0eb6ee3d70c28e3c99959e3bca898e3b1c3afe3976312e3968006e394fdcfe39119cae38f9667e365a37be35c5211e317fbd9e2ff9073e2f72818e2d36c06e2c0aa30e2baff88e2ab6336e2a48a63e27a972be27043d3e254ebf9e244c770e221046ae214b9a9e20e08e5e20c7c3be2091489e1fd7feee1c72267e1bcffc2e1a0f5b8e19d6c1ae1951086e18d7731e1779f00e16d2f0be16a0fade13ec09de12b8cdfe105bbd9e0f600fb
  | 6, 44 => 0xeab5f90beab0bfe9eaab9cb9eaa71707eaa2674bea8142f2ea7e1bbfea671f73ea57d7edea5457abea43bbc7ea2a311bea292837ea1c8760ea176e26ea0bd545ea074a08e9f70f13e9ea8e86e9d2dd78e9c69088e9c4e354e9bc24cae9b4becbe990fbc5e98eea4ae989b504e9879af8e986d3dae983cbcee9755697e9634a7ee95d69c0e952a116e950b74ae92f85eae9153832e90e4941e8fa658ee8e523dee8e0fa4de8d62dd2e8ce228ae83f9fbce82f92fee7f44a52e7f3e951e7e8f3aee7d4297be7cba210e7a6d6ebe791f3eee7764d0ee771bc43e7630efde72dd325e6ff6862e6f28cebe6de1e5ae6c9023be6c024ebe6ae7128e65ab36ce6527f1c
  | 6, 45 => 0xef9917deef8bcdfbef8239f3ef5d771fef44e89def2c32a8ef2613cfef1ea271eeff7617eef48033eee1b39eeed9b476ee983d24ee94a076ee920effee894bbfee839dc7ee7311d0ee4697a6ee463027ee3f3b12ee3860b9ee21d76eedfe0ea2edfc1596edec2457eddb106dedb8fb97ed8e5467ed552de4ed44c8b2ed23651bed2150faed055d2decfc0107ecf3b37fecba3d91ecb9bbd5ecb0bcf9eca53c4fec891888ec80013eec4582deec41d777ec0dca4fec0a4f91ebeb83dbebd6e60febb11d6beba74950eb9cda82eb98be23eb5178f1eb2ebe6beb2eb7eeeb1d75e5eb01a236eafe0066eafd6f8deafaacaceaee4e27eaeab32ceae33a02ead49c9f
  | 6, 46 => 0xf4dee7c4f4d66493f4bea8a3f4998b8ef4873121f429b330f421cbc3f41abd94f40f5ee7f3fc7071f3ebaf25f3e44d02f3ccd4a1f3c7c120f3b301cff3afbd40f3878204f385c8b7f37eabb8f358ccf3f3181916f314027af3130540f303b5b4f2fef5fdf2d78132f2cf24c4f2cdb882f2b4d4cbf2af214df2a12b09f2a008caf2764c7cf26df7c1f24de4fcf2469f4af2170e62f2034966f1fcc0aff1fb7d31f1e92afff1e34c68f1e12a22f1d6369ff1bfa95ef1b05e43f18ed166f179bb94f1368da0f10c6efdf0ffaaaef0939f61f07f0077f07657baf0721f1ef06aa0adf0658e33f0544636f04558eceffcf153efeaf500efe31034efcc474eefb15abd
  | 6, 47 => 0xfa14b28bfa0ec233f9fe0e05f9f61ecef9e69537f9c5bd3df9b2867bf9a3a35ef9845279f97a08f4f94c4774f94acfaef8ee09e8f8d6d5f1f8a4c5c6f89f5afdf86e0c57f8697f60f84a01e1f84840fbf8483ec3f83f9d18f839aedbf82fa4e8f828deddf80ff9b6f7f2ccf1f7e06256f7d6ad24f7c2007ef753272bf73d43cef72fa2aff7222b0bf71aa750f6f879f6f6e5180ef6db9730f6b5bc52f69881caf683f982f64e272df643cadbf6405877f60fd2ddf5f2c925f5ec7cddf5e4b49df5bd6a64f5a12a32f5964c50f59588a4f593eae7f5884aacf582bca8f57b24d7f57474dff56d6a40f52d7e64f524f5d0f5167eacf5096424f505b4b5f4e021c3
  | 6, 48 => 0xfeb343ecfeaeddbdfeae66dcfea10340fe9cb331fe8f7aa7fe8ba7b7fe474f6ffe45bfb2fe3ca734fe15e3a3fe0e7f42fe044325fdf4a2a0fdf26e5ffdd7e938fdc0e7dcfdbc999afdb4be20fdb0644dfd9b7788fd93ab53fd7b7556fd7476a4fd380cd7fcfdc4d1fce1bbeefccdb276fcc4b221fcc34916fca49d1ffc813e75fc7ca27dfc795b7ffc59087ffc02cecffc027c63fbfa16cdfbeab2c1fbe6b0a9fbe63620fbde735bfbbd462efbada986fba28091fb8aa475fb6d2ecffb45d480fb3c4282fb301086faf30022faec77bdfacfb439fac729cafa9897d4fa7bbaa2fa751afcfa5536affa53b7f3fa534b16fa3ccfc7fa396815fa385952fa2bb521
  | 6, 49 => 0xfffd1545fffccc8bffb2ebb6ffb03e80ffaa177affa41300ff63888bff5d4613ff4e5314ff49e5b7ff3a2dc7ff294c8eff0d80a2ff0a572afefa5eb2fec31e86febbd7c5
  | 7, 0 => 0x368ec66036514f1035cf3930359d3360342ee7a0337d67b03354fe40335143e0334891e0331cac6030aa70303096f4602fbbdeb02f6c71502ee42f802e42d5302db817802d3625402c4fbd302ac3a910298e12a0295af85028e4848028ca67a027b432e0265ec6202463e4702427e040229321f0223236102210919021f2246021e8041020eb918020343d901dfe0b301c3b20001c289d901b60d1501a51d8b019f51af01997a05018f91e4018d11ba0183aeef01766d81016d7b820166af5f015c994401539bcf01508410012a516e01271ba701189fc6010598620104396600f26ece00e52d7e00d64fc300bcc88900252651001c45a1001528ba0010041b
  | 7, 1 => 0x73325e0072330e4071d09e3070d83fd070b6e2706de02a206d33f7406d133fa06a471e50694c23506939a87068b2e440686615c0684a5df0674bcee06733841065df0bb0630c5f60630021d0612365d05f6b71805f1fdc805f0603705ee75d505eb793805e8d63605e3644805df5b2805d2cb9505b79d20059bca5b05783e26057799600573298d056af0ba0567fa51056404970544cdf6053be41f053af48b04b6e49204a90eb5047e8d1504715e160460bdd00458ae070431f9f904297839041986800402104d0400d1a603fa650703f5a31803e863b503e0152903df157e03d6fb0403bf0e2d03afd08103acc1c1038afb1303887dd80371beab036a9062
  | 7, 2 => 0xa9470930a7966a10a75aa570a5db90d0a51d1c70a5133e10a4a18090a49c2db0a4889b70a3643350a2d480b0a2c3ff30a200d4a0a0eeb570a0778440a0328840a01adfb09e0494209c8d28f09c81ff709b635a209ad6c7409a8b188097b206e0964659509565891094cec42093db6800931d263092a2dc5092119c3091fc18c090ca4c6090422d808e3b35808cb9ce108c8ac2b08c85c9e08bd92c008ac27ef08a584ed088ec9d5087d45640870341a086df8bb086ada430869cb9a0844e06f082cefe8082cbfe40821c880081475360812e9d2080ece3a0808ff0608028ac808024c2607983db60784074c0761163c07540f08074e4c2807493bb10733f3af
  | 7, 3 => 0xe1717010e1170b10e0b84730debc1390de9b3c40de2daf10de1f81f0de050250dda55010db61f350db4d9920db3a33c0daeef0b0d7789570d4b6ee40d359d660d2f75e70d23ea8c0d152e4a0d11308e0d0a69c30cfdf2310ce919930cd494d50cd3e9650cbb9b490cac52380ca8603b0ca6130f0c9328990c8d604f0c8a7e230c76b2fc0c4e5fdb0c4d96010c4acf6c0c2d57650c26dbed0c1f09b30c1de1fe0c11c00d0bd38b9f0bae5b370ba8a9e60b9668420b8bbf6b0b70e1e80b6f2f220b6a0d9f0b66943c0b5d6d290b54099e0b486ca20b24a2690b236e970b1fc7dc0af970610af1588d0ae213d90ad15a180accf95f0acc9fe20ac0be340a9cd305
  | 7, 4 => 0x119004a51171a556116d726e115c781d1149f222112e0729110fc78210fafe6d10f945ef10deced510d79c5310cf4a2d10ceaab810ab7c4910987933108dfb0010873aff106e2b61106ab6c3106602d21056c74b1053aab3101cf3101002d8c10ffd599a0ff3adc60fcf05c80fcc143d0fb89c5c0fb5a8b10fb172a50fb14d190f9e4f870f99453c0f8f22d10f8e768b0f7d0cdf0f747f2a0f5e139a0f573c4f0f44efe30f4449ac0f342ea80f2689620f250b2c0ef660410ef4123e0ef0143d0edabba70ed51c0e0ecd7e060ec14a8e0eb8509e0eabbbcd0e8ab2870e86711a0e7b5b730e68f5ce0e5684bd0e4d53920e4468b30e412b550e2bde830e193046
  | 7, 5 => 0x154ef37815459a961531d44e15303b88151d519914fb6e2714df93dc14d1b9a314c1c47914bb663f14b3df7b14b3ce6e14afea8514a31b911487069a147387c8146dd6781460b59214498cb91425a526141f8fdd1410a821140ddc3213fda56313f695b113f3fba013b4922613b478a213ad7a4213a6654e139d4ec0138eec7e138bc72e135c55a71345c7c5133bd655132e966a1318a14113181fe31300569312e4a74a12dd98a112d14cd912d12eb212a5b21f1288b04612839db912819f61127ef21a1255565b1238304e1229b727122391de12235b8f121b41481218d9d3120cca601205153611fe757911c1c92211ac345011abb53011a63a901194d57e
  | 7, 6 => 0x18786d7f187627b31863ed87185a6271184b91ca183e4131182077a417ec8ed517e17fa417dadb2a17d900ce17d58bc317be51cc17bc20f01783d36c17802805177fd37d1769b970176707ad175b54e0175a856e17496d5617426b1e1714a0de170f83a9170282661701e07616fd86d616fac19316f8c3a616f1fadc16a7a1ad169ad4dc169aceab1682538b167ebc1d1674e95d166d087c16697583165a2db31656f99b165680a2164bbeeb162c9eb5161b607615f9d19d15f4499915e3d4b915e0b7d915bf0bfb15b8d2ee15aaf6f5159e41e5159de6ef159c89ed159b56a615962b021585bdc915613a26155fc4db155cc95715574912155737d015554fd0
  | 7, 7 => 0x1b67bfdb1b60776d1b249c4c1b0c122d1b086a1c1afbbe891af7262a1ae777391adb9ef91ad3b1b61ac426e21aa2be9c1aa077081a9d137b1a8db47d1a8c40601a5cf2ff1a5b00211a57e9971a528cec1a507ec01a4bbb151a30dd4d1a2448241a1196c91a0c6a941a0a201f1a0397ba19f1274919ed676819e4b47719d6e25419ccc41819c2d80519bce44c19b9c86819b45c2419b15e6819ac22b5198da03b1984e83419813543197692e619729319196a6d81196926bf1964b2f5194d07b419324a89191c880718f7b2bb18f4e10a18e0f11418da7e6718cdc6c018bc18ae18baa09918b98c2018a297e5189d6d1518927098189246be188289411881ebc5
  | 7, 8 => 0x1ed7802a1ec8cee61ec8714f1eb906901eb180c41ea89fbe1ea11a031e96e8631e85d81f1e82e74f1e6e6ef41e56cbc31e2227861e2098c81e1b2e8b1e0807f01df5c4f81df24ae61de210981dbf2e791daf8ff81da432d71d9638b71d34ad891d2962ec1d1e25bd1d1a31a91d14779f1d0e39401d0d8e921d0839f91d05f3ec1d0150791ceeaed11cd131811cc681a61cbc6c011ca711891c9338fd1c92106b1c7c854d1c7573231c711fd81c6d03511c6686f61c54452b1c4478291c249df61c24138b1c1160c61c0377111c02e4e51bf4b44a1bdb1f341bbd51051bb8628c1ba9074c1ba767941ba6da851b9b06e31b8f8cf31b8240731b7dd38d1b77905d
  | 7, 9 => 0x22060c26220099e721f40ce021e3ed0d21da66e821d6d25821d64afc21cf548b21c06e8b21c04385218c77bb2185dc37217ea905216e73c52168378921677a512161cccc2148853b2146d9af2146bae82144933e2142aef32125b167211d57642118d8ca211250652111219720fbeb1e20fb4f1320ece70e20e5768320d4aa5020d3d93220d23b7520ce3f9320bd10b420a0f1a9209dcd8e208cb324208660b7202fc8462029837b2016bee32014b8841ffae1ea1ff874121fec7aff1fe31a881fe205301fcef5c61fce16b31fbb4b261fa9b9161f9cec261f90ec081f8fdbce1f7fc9261f7be59c1f6865f61f601c511f45831e1f1122261f0e6b781f020d2d
  | 7, 10 => 0x2529f37d2525ce5d251c3a1e25029ba32501288924fce11724fc8f4624f1d90e24e01f0f24db783424d5ba0324c4815c24bff09524bc32c924b28a9424aacf5524995a4724946f0f247d85ed2465f4e22461748c245dbecd245634cc245478e624367901242a74e02424fbb6241bd9ec24073ecf23fa4a1723e95a4623e5f4a623e1233a23df2d0123d67e5123c83e5b23b2167023b0b50723a5583523a12dde2399309c23868f51237b121b2371f15e2363757d2314fdb22308cf9f22fac33322f2b39022edaba222e787b822e111cc22d95e1822d0667e225f9e292254b62c225227cd223fc74c223ec96b223769d3223014f222272e9b222383cc221bd38f
  | 7, 11 => 0x28997e9b2898a3ce28988d05289037b82885da4d28708577285eafc8285367de2841347c28318577282e0aca28218987281da14c28141b2727fcaa7f27ef97a227e45fd127bf8f0327bcf2f727b0b5e32794709c2787b39d2787791c27872db9275bd9e82755b49f273eed2127360ac12730f4cd2709b68a2700e36326f3c2d426f3a08026ebfa1426d85d5126c74c0626c65b7f269d04852675e93626720488264e1b39264570c0262b00a1262ac84b261adf5a26144d362613f6fd26057a5825fb5ca025d6519225cd4ba525c7bf3b25c6c31e25c5372925bbaabe25b95dc025b7586925a71505259cd98425836aef257d279f2579079a25492096252c37e2
  | 7, 12 => 0x2c3a514c2c35d6762c2fa9972c2c2a242c285d1e2c13df762c06a9392c05dd8b2c002f4b2bd221472bc4046a2bac739c2bac5f352ba6e0212b9f72c22b88a3632b77caf02b6462c62b55b7142b5379482b4529312b351a482b3290202b2a190d2b15f77a2aff1c0f2ae868082ae40dc42ae3339f2ada82fe2ad2ef212aca669f2ac991032ac5b9242ac35ac42abf74ef2aa950482aa788db2a8116392a71ab6e2a6951e22a6115a22a469d852a42f57129f7564d29ebfa5729e09a2c29de0b2229c9f84529b3104c298caa25297400f829676491293e105d293b7e3b293af780293993f82936524828f2496d28e8dcd028ddc17728d7154c28c3c51828b9c5e4
  | 7, 13 => 0x2fbca8982fb4080e2fb2927d2fb12bd72fae3fae2fa75c792fa0d4092f903c322f8464912f57be142f52df4e2f4cd03b2f3c42e02f33f4072f2664432f244e602f04aef82f03ee1d2ef725142ef590472ef501342eee210f2ee5f83b2ee11b4d2eb70af52ea3657f2ea07b222e9119ab2e80ed852e73ac012e646d4a2e5ab8872e4b4d2d2e4778302e2d1f6d2e1f778a2e19d2062e1313d52df8a9bb2ddbe4da2dd5e4112dab107d2da7fb5d2d9b9f0a2d8bbf992d81375d2d7195362d529a652d189d522d0b08af2cfda1512cfd4cb22cf191502cee43b12cec799c2ceb381e2cd598532cc6b4a22cb917f12cadaf6d2c9d909e2c9c3fd02c6cd8722c41a66a
  | 7, 14 => 0x32c69f3432c68dc532c2068732be679b32b6afdd32b0148932ac8e81328ac9b6328aacd032887c6f3278a3aa32681bf4324c546a324b579632178036320e33a331f3ad7631ef11e031ea7dc031cf710831c427d731c32ec331c2120a31bdaf9d31b30d7c31b2eccc31ab0996318eb2df318e383a317c7878317bab92316e3c87315f0dca315dcac2314383873135b7cf313507a63107d3ae30fab30230f8fd8130f28d1230f1c3a630efd47d30ec4ec230d3ff1530c2219f30b4684030b123c530a649a330a120d9309c69a13092400b308f3f3f308ead5a306461c7304cf6a43044b91030341d6c303247ff301c9a44300c253e2ff0c8502ff00c9c2fcea723
  | 7, 15 => 0x3578c84e3574f68835747c4035652e67354c0f9d354adb58353ffe8935389f973535d36d350e8d43350a59ac35075c9235017f8434f515e434ea9d8534d3ac5d34d1c21a34cf50ab34c7ce2534c7a8c834c730bd34c3851934bd92e334b3dda734a4da4f349f5943348ee9a3347b000a346f952c34647388346188ab3457b942344e166f34493dfd341c5d50340e40b13409b2cd33fa941033f8bf9833e6e1d133d026b833c8045833c1281c33b9b7a933b8069c33b7fae033b2c29e339bda72338c9ad23380e31e33725b2e337098c0337026a6334f1c033344a17a3331e99a3318b5dc331102a833036e713302781332f5b1f632dd0b8732d4864e32d0cb10
  | 7, 16 => 0x38f9c63438f32a2038d2815e38c12eb938aaebca389e3ae4389b0376389430a438879a073872f20838673a983839e430382d8f77382ce5f437f1b43637e92e0f37d0704f37c08b4037ba5ddd37ac804e379a023e3799ffed376a4f6937223166371be021371bd762370fdbdc370c89a93705812c3701774c36fc90e836d786f036c0b59336b7fef8369a5a4a36948cac3693ef8d36936f68368109a1367a3852366587a2365e186a365b88e63651a62f364afb8b363b156f362828663626e7873620a0303600263635fa329535ef337535db239335d968a535d3146a35b6e27935b6dd3635ac22d83592eb5735907712358f846f358f6ee535895b043588daac
  | 7, 17 => 0x3c1ca1753c1234763c05e1c63bfa67973bf705f03be89f973bd5ea863bd23dc43bd1ee373bbb8b303ba453603b6671ed3b5fe5fb3b58f2743b5254473b4f29b83b41294f3b1fa0fa3b1437703b12909f3afc922d3aefec363ae2a9193ae0775c3aca73853ac40a993ab58db03aa1e0f53aa0f6463a9deb413a99cd023a8e31643a87e35f3a76391a3a728eb63a6372fa3a5868a13a5731083a38a9443a36cad53a1fbb533a1ccf353a046aa139faa42b39f2135639ed5a7039e89b0539e2597d39d4ef2839c2e4c239b1686d39ad638a39a4d20d399389d43988b30239737e133963a4d1395f96ae395c8367395780d4393fefff3928b26a391f6c3e3918d838
  | 7, 18 => 0x3ea623b93e9204e53e832efd3e51fe3b3e4848ff3e40604f3e3ebb453e294fff3e2909bb3e209aba3e19f81b3e1439d73e098a5f3e0301fa3dfd3a643debe8a53dcf396f3dccbcab3dc25a793dc1ee473da2a8383da22b0c3d964f053d927cff3d90978b3d8f133b3d7b1e3a3d75fd263d71fd593d4d45463d4b1aee3d4337b83d3cea533d35d18c3d3209773d277efd3d1bf2473d0ae1263d084ce73ceaa2313cd7c5123cc98e253cc6935d3cc208833cc117773cbb43653cb9507a3cb7623b3caff5e43ca896f23ca51e343c7eb0e93c7780fa3c7753ed3c6977bf3c5fea2a3c5cd0913c54033b3c4d33f53c4b2c0a3c2d8a3e3c2cf4da3c23d5023c1fe1e4
  | 7, 19 => 0x41c3487d41bf15a941be98b941b7690441acf3d241905702417ae7e74178af684177f911416690f741588a44414e7062413bc90741163ed441055e2c4101164340ffb32940fdf0b840fd5c8940f15e8c40eea7a740eab5aa40e7045440e5222f40df7ef740d524be40d19f5740c5f53c40ba3bb340b872d140a8dbb440a1669c4093097a4083594440811af04074dd6340677ecd405c9bd0405a1921405809e44053abe3401a8ac93ffe79263ff21efc3fe68c4f3fe16c1f3fd89f2f3fcfecc43fc6f07c3fb35e723fa1e0ef3fa021c53f9f06203f9e967e3f78c0463f7518323f5fe1ad3f4ff09c3f4bef103f36e8fe3f313b653f0d3cfb3f081b8b3ef2c930
  | 7, 20 => 0x45e12de845d63c9845c9387e45bfadc545bd00e645ba6fa24591ff1b458408bd4576dbd1456cd12f4566e49145661be645646ac04561370c4541e848452f0932451526ee44efaef644eecb5944e4b53e44cda9d344aae86244a22449448b58424488eff6447f5f9c446609b6442c5ec6442947d54426bc564421a80f43ff470e43f9671443f8662a43e12dec43db200343cf6b8543bdd24743b50de243a70ae543a00a7f439cec35437f917b433fa33f43358d1543327a6c432e5ede43174d544314b33e42ed00d242bfc82842a809fe429d17f4429d04e14298d5fc42774b7a4266f78e426118cd4258c7cf42334ca54222f01b41eec1fc41df900c41d34391
  | 7, 21 => 0x49c16cfa49b6faac49b03c2b499b524549969649498aeb904988577f496451b7495faea74926880b492238204909972048efca7f48eaf00048df894f48bfad1f48a2bb8148a0c9da489e7dbe4876c43b48724d8e486b9cc54869a69c4860daab4855145b4852601f48240f184806a90f47f98a4a47e55ee647c2ddf347b9f59247abcb2047a7bf1847a3798547991333478a6e5d47878ea0477294e647631563475e86e9474f189347308869472f49f7471a06f2470193c946f3f1d646eb3efc46e50f8d46da15bd46d7173946cfadf846b17d4546a6e0594697f60b466217a946548687462698db4625c7c7461c0ba2461458fa46090c5445eb319d45e428f4
  | 7, 22 => 0x4d9deeb74d7d314a4d5fb2384d5e53024d2885244ce69ba94cd3f7294ccf2af44cba213e4cae6cf64cacc4fc4ca0b7c64c8d80f44c7de44c4c7d50514c333e8e4c2c35264c2b379c4c1adfbd4c1937c34c0ca2c24bfbeabe4bea604e4bce85a34bb6a0f34b9c124d4b979ccf4b9779ef4b93100e4b7eba714b6d7f204b685d854b5a26174b550f714b4ef6a84b4ea58c4b4480574b36c4a04b1d6ea34b18b73a4b0b8b664b0a2f084afcfe734afc9a304aee95694ae809a44aaf9a9a4aacdde34aac3dc34aa53e7b4a74d1b44a5fe4354a4f72b44a4d8f334a4cd7ba4a40b0044a3c7c6d4a310bbf4a2738a54a0bddcc4a07ce474a058ddf4a04c69849e742d5
  | 7, 23 => 0x513f899f50fcb6f250edadf150ebe3bd50ccd47650cb4eac50b00b3f50af841c509f8ca3509cfade50909ff3508bf315508168075073a025506f7319505919fb504b97f05047ce8950429db550129a1d500d7a315008758d4ffb3acc4fe0d6344fcde3704fc054254fb750c94f9cca964f968dac4f5b60db4f1d7d8f4f17b6734f09552f4ef8dc934ee60e444ee29ddf4ee201a54ed160d14ec6e29e4ebdb7684eafe4014eabf50f4eaa869d4e91b96f4e7332bc4e622fc94e5dd13e4e5aaf8b4e3c11704e3b44e64e3913c14e31041e4e2ff7f04e270ff14e226b744e07ed664e05424a4df9f4364defa2b84deb64974dd6015f4dc38ab24dae62e54da55946
  | 7, 24 => 0x53ed427d53dc75bd53b79f1453a92fe25396465d5395b0f5537f76e653756e9b5372c9bb5370e47053701c43536d4d26535e365d535b431e53561912534bec195348a834533d603a533bad205339a9a5532862f053272c7c531f29fd530dd69552d4e87352d27e1452bed35b52b2351452afc25752aa721f52996d67528cf08452862178528577355271f78f52652dd5525e8cc4525ccee852504350524b30b6523d03e7523c843952368d01522c2f29522087b8520b52db520551e451fb152a51f33a3851e984fc51e1ba9751db4f1a51d54e5151cea8ce51c5651151bb968e51ae033551ac9de2519e4745519b9a805174bdf35169512f515204a55148472e
  | 7, 25 => 0x571071d557106ce8570607de5702d8b156fb2fd856ed834756cdf0e356cb583656c28bb956b59cc556b30d8856b1551d56ac910056abf8c156aad229569e151f5679d043565a3d7756572be556486195563aaf18561e8f4b5618d38c5618a06b55fdc57d55f8209255e7a0d655c08f4555bf66c755af346c55a73dd5559fef4b5593c9de5582580355784b9c557784d6556da6c7555e780a55590dfe555672e15539a68b5522f610551b39c655073dee54f61d8054f4926e54f2320954e022fd54d4ddf754bb1162549ef25754920a80548e179a5478803b547155cc546f02b9546ea09854617bf9544656545438ec195431b23f541cbc57540efd8e53f8e5f4
  | 7, 26 => 0x5ab5abb15aacd4df5a9fbe915a9cf1fb5a9359cd5a910ab55a8cae4b5a889fcd5a79a54a5a799ce85a7095f15a69bac65a3cffa55a1effc55a1734ea59f313b859f0e1f159e1eeea59d8d2e559d2e09259cc2a8659c5ddbf59bb281159b5c8c659b1825d599d706c5976ef67597460c8596f80cb595bb8d4593169cf5922ec46590e083a58fc930758fc5c9c58e5b5ac58d6963f58cb110658c2ef5958bcfd2358a0143c589b9a1a58988a3b5893e7bf5884b1ee58814a3c5867afd65867512558612ef1585ccce35850979058443b17582e775e582c129a580aba2258039e4a57c4634857be0d5257af25ad57991a4f5790cf04578258d0576b32275718f8f7
  | 7, 27 => 0x5e278f0e5e02f9755e0044cb5df820a75df5006b5de69a595de42d3e5dd47c0b5db7a25f5da924665d9e8de65d89a8245d72df175d6ed9405d470a605d4631575d3edab75d1815015d0c7e285d03b9ec5cf326195cf0a9455cb2738c5c90af7e5c8048ac5c69bd405c50d2c45c46243c5c4617e25c060c965bef74535be877965be3a0065bca18cc5bbb23a85bb9c0fe5b996a2d5b9966485b96d7675b78f32f5b7860305b7810a35b6d297d5b62bd445b60eb4b5b5840ee5b4c7f215b3983f85b27966f5b26af105b212d615b1d545e5b1b4a615b1760205b10def85b04eb6c5af14ec55aef23a75aedf30a5add230d5ad0232b5abecab35abe66855ab8b30b
  | 7, 28 => 0x61dee7bd61d9161e61c7627361c09c8e61bad42a61b265a161b0ce8d618c4b07616dfee36158bd6761330ff5612e0d7f60fd5a8260fb4c5660e5b79460c081b7609ba710608f01096085a8126076eb3a60656e9f60605e1f605c2bfe603fd012602ebcf1602cf47e60273d5c601d50b9601a2c65600b42b26006ceba60060e935ff7d54a5fefbc7d5fef18d95fecffb25fdec53c5fcd3a315f8feac15f7d4ca35f6bdcae5f66e6445f51c0685f4c913f5f4b38035f48864b5f3b10ee5f16df6a5f13a1b05f12f1b35f0fe0325f0d19ab5efa21385ef7581a5edd0b6a5ed2ab605ed1d7c75ecd75065eb20b5c5e7bfcba5e74b1945e5e18185e531b045e2b0c33
  | 7, 29 => 0x65819eda657dcd85657ccbb4657bce9e656ef25f6564da556555e603655258d6653a984e652d5d8d652af4f564dee93764bf4ef864bb1a6864b7656c645e3d006459fc47643bf4796438425e6430b85d640cd66f6400a6d963ff7f4763fae43d63f0400763e93c5863dc693963d8096f63d0bb3c63ccff8763b60f3d63ae5c0963ac53e5639e88966394ee4563875058636b3682635b304e634d2d51633a10276321c579631b9b4d630785cb62fec6b962e1216e62d8cb5d62ce0a6862adb27b62a26b286296a66b6273fe986245d479623567bb623465e0622d5309622d0e09621984a86218be6a61fb068261f7222a61ebcadd61e99ca561e35eba61e08fb7
  | 7, 30 => 0x68fc426268e6746468ddca6368cdc73668bee2ec689e55af68952560686021f6685a9ab6684bb6fd683745516821124f67fd8aba67fb7ce467f8c41b67e36ec267e1e51867dc94e067d81d7267bd3c8767bd1bc6679b7107679b211f679a9a756785dc5d67826611677efbbb6773c1ad675e66dd6742a7d3673d759c67287a976722c0136722ad00670425a966e015ce66c490a266c18c7966c0728d66bb724e66b3d96666a96d15668c78806678e4496673126166704cbc6668514d6661719b66606e586658320f6653a3d9664d02c5664adcf26640f86d663c2b09662cd32f6624a083661f5eb765f1537665e93dc065dd7ad365b9390e65af630c659a5792
  | 7, 31 => 0x6ba2e3c56ba20d2a6b97f7d96b8641e36b7a5d706b58ac7e6b504f2a6b4e82d36b3804a96b3017626b2a43536b13a18c6b0e7ff16afb3f026af75d956aefe1a56ad97ffd6ad5748f6ad542766ac5ec9f6ac5079d6ac4e77d6abc9c646abb4c916a8d10a46a7bb2e16a6ebe146a55e1356a3bf1df6a3a5f1d6a38ec4f6a2d75566a18a62f6a0ced6c6a0b08e569fdfe6a69f2fe8569e6cfa969e01d0f69d7167669d4566969c1909169be6e3d69bc6b2669acb95069a3ebe3699d8126699d4a646991695b69904ec9698fcf9b698f8f776986998d6984f93d697e6e45697c5b60697828dc6963d5006954d60169548d24694edf1869415288693e0e7b68ff83c2
  | 7, 32 => 0x6f0af5a66efc04706eec8df16edf7c9c6ed3404e6ed13d906ec0f3946eac48236e991aae6e9604b16e6d050a6e6761c76e50a9096e47cf636e30a92b6e1abd2b6e0c2cba6dff1bfb6de044176dc7a70a6dc5812b6dbdca856da035b16d8eefa46d6cbf2a6d5d4dc16d567dbe6d4f0de56d4cc7806d2896db6d2479296d1b550a6d19a2926d05ba946d025b646cfbca986cfba4ef6cfa59176cf10f6b6cee2f236cdf737c6cd1684b6cb058c66c9d54e86c89352b6c6b07056c6767be6c55edd46c4a4ff06c3d6c836c383a706c33a3606c24c4ee6c195fe56c0fbfd06c0445ca6bf6f4116bf616126bee9c076be1a7606bc406c96bb6c94b6bad69396ba8875c
  | 7, 33 => 0x7206812871fe46de71ebaa3c71e3fb2171da6b0e71d3a02871cfa26f71cee00e71c71b6c71afb552718803a17168899b7162bd45715adeae71541dde71519d7a7134096a712f594d7124adf0712065747114f9d6711403f87108289171045df270ff86d270f57a3e70ed466970e8ab9670db175f70d8105170d1106770cd5ae470be612170ac39d170ab15f070930e0c707dcbb870767187707653cd704b1802704a659070397887703930d670176ec0700e5ff36ff442ca6fe1c87b6fd9346f6fcf14bc6fc727d96fabc8ea6fa45a446f93c2616f7a8d556f6efb416f6d0f5f6f658ee36f53468b6f508a4a6f4a1e5d6f45fdfc6f43ea976f42ed026f339aa0
  | 7, 34 => 0x75a337077590c5d1756bfef4753c1a0575374540753578867533b3fb7527fdbd7510e7fd74f8aee274ebb28b74e4177e74dfc8f774df0af474cc570674c6a80d749470847483e3297480d247747aa90c74653a047450cb7a743c0a8174391d8f7438a3987419a07b74193d227412504373ff5c9c73b7125c73b1119373ad63de739f2b39739519307389c67773609e99735fe387735d6ad27334bc72732cb95173241c627323852373164fff72fc5f3572eecaa072ebfff972dc8f7572d87a3472d0b0a772bc21e472ba3b1172ab5f4f72a7aeda72a6417172a6222272800926727dfab1727d876d727b0adf726759577243ca2a723f8fd3722f6230721819fb
  | 7, 35 => 0x78f793c278ebe05e78e4f5a278de9bf378db4aa878d2b4a078d0df78789e7b0c789de8b6789d0a56786dfc59786dc403786911c57862d6897860e639785ddb127858a2f1783d523f78249ad0781d55f17813442f77e64b2877dfd53c77dbdffd77d8b58c77d62f1f77cbd18277c708b577c666a777b942fa77b2125f77b0dc8e77af7d4477af50a9779a8f9a776cef35776a85b477628f3d7751bfd677496a0977397528773025fb7729aa9f771e7005770282c076e3013076cc466276c081a576b68f5476b13fc476a9de0e76903062768b955476883f0f767a284576790efa7669dadc765f42f5762b996975f83f6675f2a47875e78e8a75c4b1b775c245ad
  | 7, 36 => 0x7c85f1297c74ca947c5b00977c5a9d587c4d21757c3f68397c3a52057c2fad4a7c2e85b57c25581e7c2395e47c2203bb7c17aa447c14ddb87bee208f7bde17317bdb8fd67bdb22907bd8a2127bd6da417bbe9b417bb3add87bac4d1a7b8acdea7b7c8fb07b5f89e47b31925d7b2ee3df7afac6a87af2a18d7ae6c1c97aba2e2f7a9eb29b7a822e5f7a6bf5b27a5716df7a453b297a3ea7287a372d217a32935a7a0b8ded7a0b256279fd2fbd79fc07f679f15f8f79ef6f1079e7095579c81d3079bcff06799f598b799c71007998cd99798ccf51798811567976ef1679758b36797367dc796641d9795af538795752d27953bfa77941415e793ef930790df74a
  | 7, 37 => 0x805199b4804dee4d80458e7c803bcb2f803b18af8032d81280231ba08009fcb17fed6f527fd996ed7fca39d47fa5a5fd7f9e142e7f8b9f887f84e7a87f8349fe7f6c93bd7f6b0f107f34c9357f348d087f2d59fd7f2cc9a57f295a5c7f1dbf9e7f18940b7f0a86f57ef15a6f7eee8de77eeda02d7ec1f25c7eae7e217ea0af847e9f37be7e9e811e7e7ba7e07e6b005c7e62c7897e54dba47e4c27237e387f3f7e1cd9bf7e151cff7de629e77dc7732a7dc3c7c37da917f67d9567e67d7659a77d752d6f7d6b8e997d460e067d3b9cc07d291a647d22d1117d1144557d0c8cbb7cfb163b7cf70da37cd8a32e7ccd93c87cb55eb97ca259337ca027e27c91203a
  | 7, 38 => 0x848eec4d847305c0845b963e84574fee8437cefd84310318842e2731841ff6a4841e33b9841cbaf984013fe783f73f8a83f5e88483f3a88c83ee054e83e4530483cbd3c083b3418683a7f6e483a106a98369a80983665084834e0e8c8341e6cc83114e2f8302b3d682e41c9182b59be6829a5eec828ac9e3827719248252ae7c824f20f6824ebd76820db74b820da6568200dc4781ff291b81f3a52c81c8c2f481a29664819c32b2819b4b08819ab9cc8170c2f181704eb88168cc8a8166befa8147aab08130b7408128f3f38121403f8119fa028114214f810ac0a18103242c80fac72880e3c6c680d42feb80c5100980956617806c43f7806943d1805bd7b9
  | 7, 39 => 0x87f329e787f2185f87cdf41f87c248c387ba31dd87aae0e187a82a1f87a3ad268778745f87592602874f8de9874a584a8744881887428a31873d6cca8738119c872bfec987299de4872633628715db33870c485c86aa481586a48463868c39b5868b04e4865f7def865c8e3286519f6a8651125b864f43ae864f2f8686453eb9861d8340861b739b861a5c818618a37a860c2be685f6bca685f083e285cf5b4385c3ded685b1d8b385a4cbd185a4a12685a3bc0f859b2116857f37778577d8858574e552854573cb85437c8085327a358515b8cd850b95fe84fc086f84fab69684f94a9a84f3169584e3490d84cdc56e84c8f40284b6a26a84adc4fa84a52c19
  | 7, 40 => 0x8b04dcb88af91e358ae474e18addff2e8ad99f648ad639ce8ac1d3288abc62618aa94f158aa2abe88a9de2f18a962e7d8a5a207e8a58178c8a3b11f38a34afee8a304b448a1fe8d98a1656d289dd480289d2c2c289cf4ea789c21aea89b463c28998ffc9897085be8967b2fd895dfe568952d794894e9e1a894b51d989469bc48944730488faaf9088e9351d88e3345488dd4a2e88d4431e88c8f86088c3fc3f88c3bb4f88bf205088bbe93888b703e688b6d63c88a9727788a59d3f88a143d8888b0dc6888486d18882c86f8869664f885da740885bec33885b19828856635b884b8d6b88432cab8840b5e5883d2e4d883bf9678833f551881ee4ff880a9cf5
  | 7, 41 => 0x8eb6e2ca8ea58a9d8e98649a8e902fad8e6a85208e5c4e468e4b49138e3d634f8e3c73528e3c271d8e3337608e26e5f78e10beb48e0d0afe8e032ec18e0302398dcf754a8db72a9c8da633a48da5d4788d9ceb668d96fa418d9225708d8425078d7ea7078d7aed198cf889688ce4dcad8ce1bde58cdd34a38cc3903c8cb5433f8ca1c75b8c96b8dc8c82d77a8c7b8cca8c79a40d8c6e68098c6c5e0d8c6c2dc88c6c29718c550b0c8c491a168c47312b8c3afb688c36af918c1523f18c0b847c8c0605448bf682a68be58ad68bd6858c8bb2b8e58ba622f48b9bfd9d8b9aefbc8b9a7c8c8b793b1c8b76bbc28b414eb68b3b80918b3625d88b2d69678b226ac3
  | 7, 42 => 0x917d6985916748739155d7be914fbd7e912fa40491248d7d911fadd9911957579113ee3f90f46bf390e97ad990dec3a290ceedea90ccfe8890afc033909b9caa90970273908ece02908d554b9073fab8906c05739061903f90525c3d90443a799033b524903256f6901bee02900f2a109007e3a19007a5c38ff96af68ff47e2c8ff3586c8fd0d55c8fcffd1f8fbfa2c28fb464b68fb451208facd3798faa2cc78f9862928f8b65ae8f7b5de48f710a6e8f6f7fe28f6a7ab58f69047f8f648a5d8f55072b8f4ddcde8f295bc48f2390738f2191d18f0950aa8f0805b78f006ca28ef96b888ee86bba8ed3aa658ed340a08ed0cc8d8ecc8e8d8ec451bd8eba4fa5
  | 7, 43 => 0x94d036ef94b70a6994ad781794acc952949410e394901383948a39ea948722919475b1e3945c2a6194574e729437159c941fa722941f45fe941af6919413414f93db5acd93d89eaf93d352ba93c669ee93bfa21293a98caf9394ea4a939314a6937ec4bf936babcd93593a8c935864a69353153f9350940a9340ec70933aba079336f6349336a7449331a35f932db1629323bdfe92fb6e8992f9ae4292d6053292d1721092ca3ece92c580cd92a750309289fbce9274a52892646ea3924c63dd92477111923924e79237841892352ad99231eb73922930649228744b922628d2920b519791ffdd0791f2313691f0135a91e1923691d7069f91cac90e91b813ea
  | 7, 44 => 0x985f075a984f0df398440b229839f57d9836ef26982a83cc981bcd0c9811ba8398075cab97fec55d97fd6b5a97eea95497ed392e97d1d21e97bb039a97af51b2979e95799784d13d9778eb8b9773f4429754ba519735636497314bdc9728c2da9709d55196fce5c696fae5b596e4c09796d8fbda96d481b896d294f496b97274967edfc89677bd2a9667cfd8965c9589964a49dd9643a1c0963c85e89635ae23962c2147962b57129608812995feb81b95fe6b0e95d69c0595d6492b95ce48c695c62ad995bb406e9570bdb9956af0e495546bd09553881e954c91e4954a07bc95495973952a0fc19525917395225003951f69179508b3e094e23c7194dbd1b4
  | 7, 45 => 0x9c3dd2539c31e4e49c224ca49c13384c9bd4a9df9bca85189bc290909bb392f69b7781649b5bb1f19b53791e9b52b2589b4c7f429b4c72869b4565c69b3a6fd59b345e369b2678409b0132a19af3a5179aeb76b19ae5ef729ae20b659abbbe959abae1599ab180269aa70c819a91b62d9a7f96a99a759f419a3db8bf9a3c86029a31aaa69a22056d9a1dcd2a9a156bce99e4bddd99c5d28899b7a33f99b147ce99a6111b995d02aa995097ba99487aa8993a66329937be1a993636ee992c9f8b99280b4599232df499205edf991bada2991a12f1990e95b29909388398fd6fd798f5fe4c98f0690498ea6f1298c30bb098a6ec6898a4197098a20661989a6e7d
  | 7, 46 => 0xa0004a119fe8dfc29fd8fa7e9fcd5d299fb5b7039fa6e6819fa3366c9f75beff9f5d3b859f57d0349f0c24059edaeba19ed629319ecb228a9ebe8fb09eb1c3c19e7b41be9e6f30de9e59eb029e5912e49e56811f9e36b0469e3553f49e33d4ec9e2dbe589e0665df9dfc23f69dfb72369dfb40999df4f9a79deeebfa9debb0569deb9d439dcf7e389dc2edb29dc0a26d9da56a379d8e14769d7c221c9d7a5f019d6869949d6618129d4ec4509d4e037f9d3e8f329d254ca89d1ecbc39d1bdcb79cf8b2539cec30729cebfdea9ce83a339ce2885c9cd703d09c926e6c9c8e5d689c6d66999c6d2e439c6a345d9c65d4a19c5bc0a59c5909559c464a4e9c44bee1
  | 7, 47 => 0xa375a935a371f62ca33be304a333f748a32c9765a31b06e1a317fe4ba304b735a2f38b05a2dee76ea2ded25ea2b0c9c8a29f09e9a28a69a4a27497a3a27129fca26fa34ca241a4fda23d3a6aa22151bea214873fa2066a62a1f4e361a1e76600a1de28c2a1d908d0a1d18e73a1bcf586a1b9a330a19bf849a17945e4a1745b98a1607947a14a8c27a1492d27a13deac6a13bd84ba13530fba10bf6fba101dc92a0eca533a0c6eeada0c6ceb9a0c01c6ea0b62e74a0b0d0eba098813da08f5b06a0855b69a0840dbca07a6a93a0737177a06e4f59a06a0ba9a065f5a7a05bb1f0a039bc45a028f3c7a028cb9ca0208cc6a01eb416a011fdbca00f663da006866a
  | 7, 48 => 0xa754f5c9a742c4d9a7352dc1a73369e3a72e5568a7231eb5a6fcebcfa6f6df54a6ea9da8a6e386d1a6bea662a699bdbfa67b0d35a6768364a651d09aa6513371a64e8b36a63f4fafa6375980a60eee3fa5ef34eaa5ef21d7a5eb6125a5d302cca5cc6a95a5c927e6a5c07eeda5b24e52a57de989a5773f25a5765d3aa5695ebba55ba7b1a55b949ea5592595a5435d03a54213c6a52559e3a51dfaf1a51841d6a5111b15a50738fda4c7070ba4abf9ffa47fff9fa451de7ea44b4e85a4484375a435e450a4234630a406231da401b8aaa3fa867aa3ec86a5a3e292d5a3db5ae4a3bebdf8a3bd8ff3a3b74bbea3b4b63ca3ac4ce7a3a86329a3a12717a39d61f6
  | 7, 49 => 0xaa8ba3f5aa7319c3aa6f4d85aa6baa8baa687f22aa4f8b80aa48ce54aa452991aa396a82aa303209aa29db81aa0d8957a9ed8289a9c34916a9b94552a99d0106a9907e58a9892bd5a987160ea9775949a974f4a6a9744f92a9536d8da944de0ba944cd73a940276aa930a090a927f774a9128d23a8e6f272a8cd2faea8aceb64a89a1b07a88b5d4da888922ba87daad0a871d3eda86f31f2a86f1acca86de80da85b9c23a84c5cd9a84315e6a836e608a8304dffa826f6dca82101fba81520e7a80feb7fa7ff01ada7f552c4a7f3b818a7df1306a7c5fc06a7ba6418a7b5d4dca79f1c77a78d74c2a78974f5a77709d8a76199bca75add60a7584b93a757f6be
  | 7, 50 => 0xadda0e1badcd0863adbb5be8adbb0c5badb23f2dad9e7681ad9cdc54ad7ee59aad4fc582ad4fb26fad43dd44ad430dd2ad3fac64ad397f6cad31ac4fad210f85ad13ee5aacfbaec3acd4081bacbf819aacb391a9ac9defa9ac8c31a1ac86f3eeac7e3138ac77f2fbac613662ac5fab60ac5efcdbac204cd4ac139c47ac0970d1ac08d977ac03a6acabe61769abe1faf9abe11dd4abd72b04abd61055abc121e9abbac71aabb8bae8abb1a6e8aba7945fab8eb84aab7e2dacab78be69ab65e7feab528a30ab49c28aab377bdcab1cd5c8ab17e77bab0e0fa3aafbbee0aaf860f8aaf36980aadb85f3aab8de38aaaa4cddaaa3eea3aa98f8b4aa9488bdaa8c54ff
  | 7, 51 => 0xb15dc574b14b4412b133e235b129fa8bb1200722b107a79bb0f50982b0ec7e09b0e446edb0e12fb9b0d183e5b0bd8805b0b06ff8b0859bdfb084d519b052e304b0443e12b03e1077b03b1c5fb0316723b01ce2bfb00c87c6afedb434afec201eafe37ca7afdef203afd72561afd5efccafb5dacfaf9eea97af99e6ccaf88ed45af7e5c2daf78aea8af6a54ceaf359018af2def3daf196d51af15ac8baf0a244eaefd9f21aee9c600aee5216faedd696eaec69a73aeb8f7e5aeaf7316aea402e0ae93540bae7a9d69ae79ccd1ae6c4ac7ae61e737ae619b76ae49084eae448bcfae3e33f2ae341a2eae1444a0ae08364cadf95653adf62d26adf473f8addc392f
  | 7, 52 => 0xb49eb14fb4982a93b49043bcb484ec52b4734b87b46b6fb3b466e83ab4660b32b4659c05b457cd60b4265a72b41f3c63b40748eeb403b48eb3e3e682b3da3498b3d6fdccb3d5dde5b3c24a54b3aebd22b3ad647fb398d7d8b3842a74b3680949b35e9826b353406fb33dffa7b32ed7b1b324fe99b320141eb313de72b3129c5ab2fa0401b2f9fb01b2f89d8db2f700ebb2ed23ebb2e2d239b2d72346b2cefb01b2cd5eebb2b9b9e5b2a359d7b2a179deb2a00218b28f99edb27bbd58b26c8bf7b26a3914b23ccd8fb22c085bb21e20abb21b0712b1fcd682b1f1e989b1eaed52b1ea3e9eb1a9a3eeb19e29acb1918fb0b18896bbb1838f47b176d427b165918a
  | 7, 53 => 0xb7aa7e56b7a8f6efb7a5b3efb79af21cb791368db753747fb749d50ab7401fceb7310d9fb73008afb72f4b60b72d1ba2b72bfc32b71533abb6fad8c9b6f40975b6d59dc0b6d56f72b6c4937ab69bbe27b691c51ab68d3f41b6700d87b66db2f5b657f013b6497adcb63e8ff7b6376ec3b6376367b633ff53b62d6e66b6187b80b60754e6b5ff4747b5e9c42cb5e1844eb5e0fc76b5df9bc7b5d1797eb5ca4c10b5c668b8b5b94823b5b77e2ab5b461f1b59e2c06b5902909b58b1f69b574c2ceb554a760b5449823b53b688ab533f09fb52bb7ccb51967d1b5111350b4f2b450b4f02a28b4d5592db4d3a14db4ced778b4c8726fb4bbb986b4b63368b4b615a2
  | 7, 54 => 0xbaf2a1aebae435a9bad4d3c3bab76194bab6b44ebab4727abaa8cd21baa52b5cba9c640eba987382ba91991dba743687ba6894e8ba506113ba4a6497ba49ebecba47a138ba3e134fba3a7919ba395bbeb9f78960b9cec865b9ca7d3ab9c7b565b9b21282b9858bbbb985498cb97a6636b9720104b96455b7b95bf854b95247afb9487eb1b93a9098b93845deb936f22db8fa157bb8f64ab0b8f461bab8db78a7b8db3bf4b8bf43d0b8b4c543b8a23c8fb89c1be1b88ffe7db87b6d95b86fcee7b86b004fb86683b3b84f911cb836d9f6b8329afdb8110a2fb8110090b80431b8b802dc33b7fafb32b7f96484b7ea4c53b7dd1192b7d447e6b7d3b0e4b7bc432a
  | 7, 55 => 0xbe04ba19bdfcbc5bbde508e2bde2a21bbde1a13ebde10f89bdd9f758bdc4de85bda57b5bbda3f6aebd75a0a4bd6af3bebd569d44bd5324bcbd517ba9bd481cb7bd341396bd3004cebd2dda18bd277585bd197d31bcf98975bcb48f7ebca7825cbca3e7fabca06b93bc9baf27bc922056bc8cd216bc885194bc7e4ed6bc5e719abc4e049dbc3e1591bc1d1430bc138905bbfcd59abbf2c6b6bbefd740bbecc5edbbe6e79bbbdea910bbddb92cbbd376a8bbc7133abbc57ad1bbbb2494bb9f5d81bb92d206bb70a784bb6bf353bb697c41bb5f66ffbb5abc40bb5a3989bb4a2bf3bb35131dbb31e145bb2157abbb214498bb151e4fbb07baebbb067030bb05258d
  | 7, 56 => 0xc23b429cc22ee1b1c1ff52e4c1fec366c1d9b175c1baa9abc18ac36bc185e8bac157bd32c144bb2cc11a504dc1183a2ac11499b9c0e82d6ac0e7a473c0df4715c0c3705dc0b58cbbc0b195f3c0b000c2c0ae4188c0aa5d7fc0a7fd53c093a4c1c091d8acc0699e9dc04efcebc03ea3a9c0324461c02871debfea1328bfe5d187bfe09626bfd31a42bfcca165bfb346dcbfb0bb14bf8fc338bf851e63bf774c52bf76a8f0bf75efa6bf7262babf6dea7dbf6b8d43bf4d08edbf43a83fbf1f539ebf174ebcbeee72e6becb0aa5beb770adbea58f36be9f0fa5be8849f2be769f18be672923be4929dbbe48f185be3bf042be3104aebe1d0191be159bfbbe14a030
  | 7, 57 => 0xc6459ca7c6357f08c631c44cc62acd25c629c73fc61b87aac5e292b9c5dd7becc5dbc5b7c5ca4838c5be154ac5b48db1c5b0e1c9c5a7e8ddc58eebc9c58dfe2bc58aece5c5825014c5792538c53e1ac2c53da3a5c53d52fac532c1fdc531c658c52c1dadc5240bf5c51c6308c51114c4c4e571b1c4dff209c4cca2acc4be0697c4b98e87c4b85152c4aad169c48f4f70c489c356c4828b8bc46975e9c45d83d5c45b15b3c44253a6c43bc065c3f04a81c3eb1aa6c38bd864c3827a75c35a0575c3583e79c353aa7fc34ea06bc34759aac342c211c31d1cb9c30e42ffc2ef53cbc2d474bfc2ad61cdc2a65918c29ce6f9c27ec8c1c26e9b1ec2680f2cc23da4f7
  | 7, 58 => 0xc9c55d56c9ad816cc99bdb61c98e47ffc98c62efc966dd57c92b194cc92a3b87c91d7bb5c90933c3c8fabac6c8f98b0cc8c589dfc8bf4a13c8bad4eec89d7b8fc8964421c87c4895c85246a6c84f3e70c84d79bec8195b3ac808bf5dc807ad6fc7e4a5b2c7c72467c7c09c02c7b9162ac7b58e37c7abb727c7a6738ac7a0b93ec796669ac791e483c78dca68c789b6fac78785b8c77e063ac776afb3c775e74ec76ab8eac75da8f3c75136a9c733972ec72f9761c72a8082c722d832c722c4afc71fc81ac71d1013c6e25a15c6da919fc6d98c4fc6ca0f67c6bcc5edc6bab97cc6b6c4bac6b1d57fc68f4af9c68acfd0c686c8f2c677c7a3c66f7865c66c1ee5
  | 7, 59 => 0xcd813366cd66305ecd52d7cdcd43454dcd359d45cd2585cccd1efd67cd168054cd13e5cacd083060ccffafb3ccefca68cce6e03eccc52a17cc94ffa7cc7d1510cc7a28d9cc760ad8cc6cc5f3cc684041cc67d89bcc65a406cc616e21cc4e89a5cc48b5f8cc407f03cc32a41fcc2b733ccc2a050dcc0b3171cbd0007ccbcb0d0ecbaa415bcb9f0c58cb7d4e04cb7a0fdfcb76685acb50d9e6cb5012d4cb4b1321cb3a78bdcb349801cb1a2b04caea07e8cae7dc61cae684b2cad7f953cac2f834caac0d7dca8e62d6ca802be9ca611a55ca5dda8dca58af00ca446c1aca32776bca30e3fcca175787ca011952c9fb379ac9f8ee7ac9f3d846c9e39e8ac9c932d0
  | 7, 60 => 0xd10ba971d109683bd1072e93d106b24ad0ff6571d0fb1903d0f3126dd0eed897d0eea763d0ec7e28d0eb3043d0cfa936d0ce10b0d0b92cb0d0b2fbe9d0adae20d09e1614d09d5641d07fa50ed06fa9abd062548ed06121bed03fff4cd031c461d00fdd70d00843b7d000bef7cff609b7cfed907acfe432e3cfd785f5cfb93b24cfb83305cf93d6a0cf91bb8acf7d47cdcf3d96becf352890cf2aecf3cf26d599cf247e99cf1ed114cf073097cef660d3cedaf033ced1b316cea39575ce9c234ace9bbdfbce9a77ddce95b829ce8b43dbce87419dce846d20ce8368cace777943ce311c47ce16f6e3ce13228fcdef810bcdedf44fcdb8e0f1cdacaf7fcd8357a1
  | 7, 61 => 0xd43a869fd430d163d41e742ed41890d1d40a27d4d3ff0dd7d3eac63ed3e45aa5d3d3e2c2d3ca8f6fd3c5c492d3b5450fd3a9bab2d3a8e0f7d39ff413d388e184d3833cf2d37b4c9cd37b1446d36d52f2d363276fd35f5289d358ca24d3571d07d347bebcd338bdb8d31e59f0d3172ba3d30cb086d2f274dfd2e65fb5d2e04dfdd2d4b27bd2d200f6d2c00a2fd29d2357d281ea23d27a3f78d24ce525d24a03a1d248728ed23889ebd21dd0abd21d77dcd21ac315d21a4e1cd207a687d1d4b423d1cdd1e8d1c7e360d1c44317d1bf0716d1bac628d1ba769bd1aafba8d1a2f8eed1967357d17fd6a4d1654fb1d1644545d15e3226d1345627d1231b07d10fdbed
  | 7, 62 => 0xd7b8ce6bd7b7ad4dd7b6e0f7d7a8fe9fd7806269d7477d50d74112a8d73f0427d73c146ed730e627d719f753d71460e3d6e7a459d6e2b88bd6e1b064d6e1497fd6d98d7ed6d8e7e8d6cc8efcd6c6c233d6bdd26dd6b9f68bd6b13ff8d6a04de8d69eb6ddd689dff3d6827ea1d6683848d65bfa0ad655a816d64c4e03d64732f5d631ba0ed61a4d78d5fe0fffd5e40261d5d51448d5ba5b61d565fa6fd5646722d558a97bd5443201d5340983d532849fd5226876d5220327d51f7162d512b8e7d4f194c2d4f171c4d4f0f799d4eb7512d4e7262dd4e3be7bd4dfb9a3d4c51439d4b0a4c8d4957d27d470aa0dd466f399d45e380ed456f126d451013ad44ab61b
  | 7, 63 => 0xdb3dab48db24685edb0feb6edb0f9eaddaf1b18fdae88803dae3d806dac5c427daba50fadaabc717daab47f9da868036da7ea9a1da7c2b47da6c3fcbda61dd2cda5a94e6da211020da1a3f7eda167963da067d68d9fa4268d9e6a8ded9e0ee8ed9c9b650d9b59298d9ae803cd9a14ef6d99d9646d98f9349d984ba31d982c8fbd96efa81d96a2915d95b6233d959f241d93d87e6d9226d42d91af303d9137c0cd90cd0e1d908dee4d8ed43cdd8e17f45d8df48fdd8d69c0bd8c3bfbfd8b7b395d8b63777d8ac13ecd8a037e7d89c90c3d87dfcf2d81da57bd80e38fad80abb2ad809fbf4d7fdd228d7f502eed7e5e446d7dd9946d7d55096d7c3a15ed7bcbfb8
  | 7, 64 => 0xdeb1fadbdeb163c1deb0d72fde9849e3de83f433de62cc22de61b33ade579bb4de54f0b0de53bb01de4bb1a2de49630fde3f5106de3a34dcddfa0742ddf16cd4ddef4c47ddaadc85dd95662add926bb2dd8b140bdd846967dd70ab49dd5c7139dd580b4fdd450ba3dd44ebefdd2587bbdd193586dd1606e5dd09d483dd076004dd06e3d7dcf94728dcf66048dcc9e4eedcc2d6ebdcb4295cdca80a0fdc91fa82dc8f68bddc851221dc7a461adc54faf3dc508e93dc46d9ccdc350b94dc269dd2dc240b61dc1cc0e6dc15be7adc085175dc054a56dbfbd550dbeee8aedbea5838dbaaaeb5dba378a7db98e922db92e859db6dff49db657adadb5cefe6db43c94d
  | 7, 65 => 0xe1e47322e1da0eb5e1d015a8e1c1513be1a3dc52e19bce63e191d67de187d3eee1842f02e16bbef4e1667ee2e1560784e150e5e9e1469ddee13a6838e10c9b80e107e125e0f74a87e0e0bbd7e0d36f7fe0d12f19e0ce06f0e0c072b9e0b2b63ee0ad7f41e0a57a9ee08a5211e0823595e07f22d5e0763318e06992c9e05f096ce04d6edde0448e40e0431105e032063ee00de424e00dbdb6e00a1c14dfec8c63dfd4239adfce52b2dfb96348dfa83d6ddf8942cadf85cadedf739b43df705132df604d6adf541587df4f26fbdf4ac80fdf38302cdf382235df333c13df2b40cfdf21d78fdf1c1212defb5591def95fb1dee4c313ded551a2dec4d7f6dec06ac0
  | 7, 66 => 0xe53ca5cfe533ba15e529538ce5281812e50d3a86e4de2998e4db98e8e4d8e469e4c4917ee4c28574e4b843a0e4af6b02e4aea01ae4a9c7bfe4a63fcce4930f01e48f5f95e476582fe46b7003e450f3d5e446a8d6e437c9cfe414a759e40bfd58e405ac2be3f32db7e3b9be23e3b6d127e398d376e3971031e3966cede35521e4e3412cc1e33caf68e331fad0e3106e12e30f5862e30df211e2de9862e2d32023e2d1c9bae2b57a62e29bc2b2e29557f5e28aff25e287ab1be287a60ee283c095e2808961e27a972be2785dd5e2760958e27552aee26d9beee26c0d58e257a88de244b55ee214bd8ae1f74cd8e1f67791e1f35799e1f09bdde1f0335ce1edd638
  | 7, 67 => 0xe8391ceae82f92fee82b1c81e81e900be8149b85e80b65fce8008769e7f22cf0e7e5d496e7deeac6e7d82b47e7c993cce7bffdace7bd6f55e7bc1e00e7baf5ffe7aa5eb8e79d5b38e78ddb80e78dd143e78c552be77db511e75621b1e74840b9e73ba6c9e7311744e7253829e71e39bfe71705cde703cb5fe6fa0621e6ed781be6d3c175e6cd35a2e6c9bcbee6c8900fe6a81990e69551c9e689499ee669c3c7e66072a9e65bb776e645392be6449e4fe6417406e63dafc2e6334511e61e278fe604fcffe6029dcae5fd9163e5f93c5de5f2c308e5eb4f71e5e1b3ece5de7765e5dd1d52e5c8a0afe59d96b3e58552fae5728106e5570435e54ed277e5420031
  | 7, 68 => 0xeb116ad0eb076764eafe163ceadea5e4eadc87a5eacca4d1eac5193feab44034ea8b3a97ea8af7dbea7e1bbfea77d118ea7654c2ea5d0618ea41c115ea348542ea31a50cea2dda97ea245e3aea20e6d9ea00f266e9ea8e86e9d3fe5de9d0ea74e9c79fe8e9c71df6e9c4d5cfe9c3c2e1e9bfc200e9b170b7e9a376e3e9942c9ce985868ae984f115e9840b59e96f829be964c3aee963f38ee95c5000e94bd022e94ab392e9435bdae93b0ce9e935373ae9314896e9313098e927bc4fe915f6bce9060583e8d13bb8e8c7fbc5e8c459f6e8bd70d7e8bab8e2e8b32ee1e8a78d9de8a202a5e89f75b3e891754ae881f5cbe8764198e86cf0ede85a7ff3e843adcf
  | 7, 69 => 0xee813f2cee80ce0bee803053ee60f2f9ee58d852ee459ecdee3ef3a2ee3b01a5ee36c9a5ee343295ee33f0d4ee21ebdbee18b783ee12c54dee091011ee08beccee00407dedf34286edf00c4cedacebaceda33c6ced95a377ed8d83bded8bad61ed8629efed7dc820ed6973f8ed105b43ed09f100ed03d35fecfead04eceee279ece2a26cecdc5d87ecd30ed8ecc51fd3ec9c46f6ec72facaec663512ec5d1c84ec58a0dbec489e51ec452fadec323df1ec314009ec306a44ec1d97a3ec1226f1ec0717afec0546f3ebf44386ebe840e4eba52384eb9e1ad9eb7a28aeeb7955b6eb5f51f7eb5ea95aeb5aa787eb584f55eb576e8feb406b8feb222eefeb1a9bc8
  | 7, 70 => 0xf23c9c2cf21bf636f1fe0360f1fb31f2f1f56646f1e64c1df1dfc445f1deac57f1a6f290f195bf85f183bd6ff17ad68ff1784439f17420e8f15f3f41f1475439f1411580f13c95c3f1350785f11de759f1195156f0fa3e68f0d59b68f0c49457f0bfb9bef0be3d76f0b6b375f0a4ef4bf09b91cef0939f61f0914a86f08f4c22f0857a5ff07b02c5f0784facf07657baf04f03a7f041bfecf02d76b9f0296f4df023263cf015cc17f0029d09efca774eefae6c75efa2a6e3ef9e2f1eef8bcdfbef82c92eef7db586ef49f1d1ef2f2c2aef2e9b0fef122e32ef0b74aaef015542eee0a2fdeede5f57eeb6dcf2eeb4623aee9c833fee985603ee8c1502ee894606
  | 7, 71 => 0xf574dc78f56e4c46f5607dcdf542c7dcf5373f08f533c067f52b5c6af50c1cdbf50475d9f4fd7b18f4fa9005f4fa1d32f4f73e89f4e8dec8f4d0f0ecf4c930adf4a4c9faf4a423e9f4971a05f48e01d5f4857ffdf46a52edf4437a13f42bd9dcf42435d0f41c0488f40cc879f3fd03d9f3f82decf3ee0630f3de9898f3caa704f3c7c120f3b6be2df396896af39639ddf38d8efef37a052ef36d449cf36c579df362ba4ef34f0363f325ddd4f3216f08f3181916f311152cf3031826f2feec90f2f55546f2df8832f2d6dc45f2d02965f2cbede1f2c80788f280ddebf27b317ef2751edcf26e0304f26d6205f257aa7cf25261f5f24e026ef2469f4af245a6a0
  | 7, 72 => 0xf91c22e6f9158fc7f9042433f901849ff8ffd0fff8dbc959f8c88faef8b99e78f88948b1f869e22bf84a8b11f8456696f82e5cddf82ca004f82530ccf821a1bdf81aa65df813fce3f8037aa5f7f54a0af7eafa20f7dd5dcff7c46fa3f7b5e356f7a3d856f79fbeaff79cbb55f795dc08f768559bf760f6a9f75cf226f75ba0adf75b3d8ef7568747f73f81a2f71695e3f6fb34a4f6f4ac3ff6f4507cf6f1dafbf6eef222f6edace1f6df3c68f6d37512f6af865bf6ad0987f6a9cb55f68e4a3df66671a5f65e2a99f64e272df644b462f642186cf628a10df61649e1f5f16f3af5e05daef5dbf51af5c74da0f5b82fb1f5b4f1e4f59e44bdf582bca8f579076c
  | 7, 73 => 0xfc5bbbc2fc4e747bfc49288efc3db86cfc2cf7f1fc2c86cefc2978a8fc20dd5afc02cecffbecfc38fbe92245fbddfcdcfbc7748afbc60337fbc38f2dfbc1bc8dfbb45d77fbb3721efbafb367fba57992fb9c1d90fb795988fb775becfb6d2ecffb6cfb34fb668744fb50f6a5fb3e6e67fb31eed1fb2be108fb2abd33fb185e60fb13d6adfaf397f8fae284f3fac3d065fabf7c7efab21684fab0dfb1faa4bae6faa3a2ccfa9cc423fa97a439fa7457defa5b25cafa56b6befa546e3bfa350ebbfa26a1acf9f779d9f9e36ca1f9e1e603f9da0e89f9c5922bf9c44b15f9963cc4f98d80d1f9715120f96dfabbf9611aa0f9552142f94b341ff93c4d6af92dd199
  | 7, 74 => 0xffb03e80ffaa18f5ff949e93ff8c7447ff8906a9ff86098aff703f49ff640b3dff635062ff58e3f3ff57afedff4da10aff3d1588ff1f3eceff17c595ff123350ff0a572aff0402b5fef6f890fee73185fec52e67febb539efeb95951fea4321afea2a718fe9f3493fe971ab2fe8d21b8fe8bb79bfe82066dfe7e7e7afe770e46fe6faf54fe6b2bfffe554becfe534461fe3e6c4ffe30a46dfe24198cfe24086ffdf4a2a0fdf0164bfdeaed64fde6131efdb3f8dffd9f70e9fd9d02e8fd93ab53fd6e64c1fd68f276fd682a30fcfad091fcecae0dfccf7df9fcc3aa8ffcbd4b15fcb0afc1fcaa14ddfca924f9fca2ea8cfca20f20fc8bca0cfc6dc98afc68f957
  | 7, 75 => 0xfff69ef7fff39149ffe93371ffb3ea6b
  | 8, 0 => 0x12a036a6128177ed122bc8a9117fcfcb116093e1111d5c611101c9f510eee49c108a8de8108a262d0f970d4b0f52f7e70ef521b50eccb7400eb2ba8a0dbed9ef0db6ae630db3a33c0d359d660d31a8270d2e3d660d2c2e290cda57470cd4669f0cd29d6b0cc27f900c0c577e0c041eab0b8bbf6b0b8161930b486ca20b203b970af1fed60ae68dfb09efeca509d69a710970372308cb2a350801277907f0d0240790ca2a07852a5a07540f0806940e550626d89105c078cc05a02dba04e56c6204be9b5d0499b2c10460bdd00451cc9a0426a5410402104d03e5727602f5fddb020fff7e01c0cf2f019bcd0d01737d88011dc73700f8abef00a44afd002f4827
  | 8, 1 => 0x2209c1492205790021b4474221a9023c218c77bb2136416c204508b51fbe639e1f505e561eaec2be1dbf2e791db36f6a1da0f8bb1d43fbd41d42c60e1d3ebfa81d22f2e51cc1ea541c7f660e1c3bd1d81c02e4e51b9b06e31b54b30e1b36540e1ad3e37a1a88425f1a52295d1a51558f1a507ec01a3039c419edd2a919b15e6819959b0d1983ef5b1972832319570811194d07b41917953718ed5c0818bc18ae1867ad141803566017c0281517a485a0179ba5681742223f174164871703b38d16ff67ae16c885cc169f5cd9167ebc1d167506e11658ec56161ad833159b56a614c25be714755aa7147387c814445611133606d9131d3b5412d88d1712cc21d1
  | 8, 2 => 0x380b1a5e37a1d1e4376a4f69375c328c36aa15773661bf2536209e1535db2393358f846f3578c84e352b3a5934bca48e33e83ed833dbc03533ac49493387c5c433513a6032db8bcc327c9e7a3263f9b831c32ec331c2f66d31b30d7c31b188cf313507a630b17a1b30a94148307f0a6530797d6f3069bd2d2ff1212a2f21b87a2f1583e82ea7d59d2e7627092dbb214e2d7c3bfb2d6782ad2cf45da32c8995d12c33b3742b5379482aa950482a5066c5293de185292e66d92900b4f727928aca26dddbc725e008592564f23a2547379b25029ba3250036df24ba3ed6249d63ef24923197248349f2241a19e723fc0e4423937e852358f6eb22f2b3902232fccd
  | 8, 3 => 0x479295b94716cec646e757da46d95771463a0f1745db6409455fb1d04541e848452bb7f644efaef6449d41de448b58424433319843fdcee443ee7c4343cc419643a4cbbe4389e258436b49e5434d744142ed440f42de074342a809fe4299a56e4298d5fc424b4c7341cd32dd419260b740fd5c8940f62fdf40b9cff8409f8ab4408d4406400015073ff9b6cd3fe16c1f3fc0243e3f521ef63f1911403ef2c9303eca17bc3eb72f933e9aa6353e22f7d83e0da1cd3d9f9c853d9cd9ed3d88f5423d4b1aee3d41059b3d0bb5b13ce7d84a3c394efb3bcc4b8e3ba453603b9517d93b6b92a33b41294f395780d4392a121938f32a203889bf72387f886f386dc675
  | 8, 4 => 0x58652e3d57c46348572b3dcc571071d556a65876567ab1f4563d6c9d562852a0560409b255fdc57d55e7a0d655da718055bf66c7552f3dc75516b86d5514da2a5400b90d53ebb6ee53e9ff7853ad13b65391b86c532b31af52fb438552d41b9452c6dafb527d3daf526f455b52377d0751b439c45169512f51529dc45123e0195111b38450c1bb7d50ba5f8b5046c4424fed6a864f4e6d214f1d7d8f4f01e97c4e31041e4dcff4e94d476b1d4cfebf194c86d5c94c82e3cc4c50a0f34c2b379c4be20cd84bba97004b550f714b36c4a04b0d46544a93910d4a0c99e049e5240849dfd61949c137dd490e14d748bfad1f482cc711480f820f47e5621747aec13b
  | 8, 5 => 0x6d42739e6d16df326ce0bd3b6cd46e566c96dad26bf88c416bf2d3266be3cd786bd02c766bbf6b7e6b58cb236b3d020a6af4746f6aeac5db6a866f276a75398c6a314b076a0e5a8069904ec96986998d69415288690b8184690b0d396874221a685bd80f679e3ab86716b47367108e5267103ec56650e12d6608c41365f3de3e655e0be1655be55d6430b85d63ff7f4763ce023662a89ff7621b7fc5620d6f8d61fe340661d2dd3a61b0ce8d6131850560f5b64260965ffb6091d258608a602b603fd0126001d5a75ebd6c475e4f53365e471a635d017f515c6c86d75c5597f65bcd8fcd5b8b47325b7badac5ab5abb15a9a336259bf3e13595bb8d459428c4e
  | 8, 6 => 0x7f82a65d7f1e4fa97ed5e67c7e86f8c27e67abc27e1339017dd7bdf57dc3c7c37db0481d7d57e2b57b9abeb87b4367897af98ef17adb1b247ab727867a7938dc7a51c3047a05332c79ff8fe979fc07f679e8d72b7985c0977937382478d7caf177cbd182776a85b4773a3b4c76e1ad9c76abcfae76a6ae137663a7c6764401fc76374ac775b7bbb075a33707759045d87584e273752fd481749a204b745985b3742c1b03740279ad73f742fa739f2b397391a15173793d24733d135672f58c2c724ff73c71e530e771801e44712a2db970e422b0708219686fef2b266f9675c96f36b6b86f321f156f1f7e7a6ef35e706ee55b736e3ca8b56d97aec66d5d4dc1
  | 8, 7 => 0x91ffdd07917f8e9791505196913e368f911bcb6190970119909436918ff96af68faa1b9f8f66a91b8f3934cb8f0252678e6a85208e349d828d8425078d4f66ca8d452c7b8cfeed1c8cac4f718ca877188c6c5e0d8b9a7c8c8b3625d88b1d15ca8a89889189941c668969c3558911bc2488f2ca4188c3fb8588a3b6dc8899f1fd881c49d687a8462486bb2776868acfaf8646d6de861b4d85861a5c8185db428985cf5b4385a3bc0f857f377785203f7884d0ab2d84613cd48402ce3784013fe7836cb1a6836a9b7e83490ab08302b3d682fc9636824ebd7681f4635f81a2fbbd816c4ed8815cdfd98124f5e7811ec7de8077f71980346e0e80067e947fbb0c1d
  | 8, 8 => 0x9f36c9de9ee8568d9e626cf09e34edaf9de491ff9ddb52d89dc0a26d9d717a869d3b975e9cee05e09c6b500d9c4dfd449c33cacc9c26fc249bed4a379bea8a5f9bca85189b87d20b9b4c7f429b237b579b0d654a9a80d3c49a7af97c9a02cdee99d4553f999e3acc99661cd8991cda3d98c8770b98a7fe43989ed467988b180e98440b229839f57d97eea95497a2ad88979476b89790a9e0977c745d97181da996f519d9966e67f096608734964fc4fc960bbbd995b97c5095a70165959b5dd2956af0e4954959739542aab194ffe11f94e23c7194dbd1b49492ddb294213f90941af6919406f9df933bdb4893080b4c92c42ceb92bd4609928a057692427637
  | 8, 9 => 0xb4f2b450b40748eeb3ef6d88b399a266b35ff266b25ec8e9b1f1f8aeb1838f47b158ad0fb14a7c74b141b29ab0bd8805b0b62913b0316723afe37ca7af99e6ccaf8e44b8af359018af1d0a4eaf0a244eae6ff2a8adb8d1c0ada97aa9ad70b361ad1f9a1cacd99b96ac584a90aba7945fab858806ab75d046ab7128a0aa7319c3a96bd003a9536d8da92e1f67a8fdcabba8f48ae1a8dc75baa8845e94a7de7870a7787976a7420870a6ea9da8a643b4c5a6251257a5dd0329a5c07eeda54975f0a4c92733a4b3dbc4a4234630a3dc3944a3bebdf8a3ac4ce7a396f37fa304b735a184c90da0e18795a0bdc985a07a6a93a04f388ba022680c9f9b20929f574e1a
  | 8, 10 => 0xc7fd48dcc7abb727c77d5d96c74aa3c2c708d5a6c6dc9e7ac68acfd0c6457565c629c73fc613a061c5af49adc5742e9cc5547d17c52d073fc492f2f4c43bc065c3827a75c3753fb4c33bcbb0c242cba7c181f24ec169a7a0c1522335c0edcc81c0a94172c08ae272c088584ac060a091c016ba9bbfd6d0e9bf942fc8bebd2cbbbd95ab3dbd541193bd15572dbcc844cbbc41653bbc1d1430bb70a784bb553d6fbb0f25eabaf2a1aeba47a138ba2b822dba11faf3b981579cb97ac3e0b9653685b940c30cb93140c9b8db3bf4b8b93da7b836d9f6b800f691b7acf0edb7aa7e56b7794bf6b750509fb749d50ab6b375dab5e0fc76b5611d4db535655eb5111350
  | 8, 11 => 0xdab6ff36da8a437ada70651bda2371fdd9e2caf7d99ad6ebd97c8480d963f390d7fdd228d7c1c93cd753c3f4d71460e3d6a4388cd676da41d65b2656d5f72ec6d5caa58dd58f793dd544585fd519e096d5053b33d4c65289d4b5a9d7d48d31c6d428db12d3f99519d3f12e28d3ba0645d35f5289d358ca24d304bc80d2cbc550d2c7c583d277431ed271ba71d23eabb7d20f18d0d175aa0ed118e234d111535ad0bc3a17d0ab1f49cf54f589cee4c42bceb7c1d8ce904c00ce16f6e3cdc8ba32cd79adfbcd52d7cdcccd458fcbd6d1cbcb884e68cb694c08cae5370fca965058ca93785dca8c625dc9ad816cc972257ac92fe007c9123a57c90dcec6c82a4e78
  | 8, 12 => 0xed03ec8becf3ebfdeccf062fec9f0221ec85e6b5ec663512ec58a0dbec01c0ebebf3dd49ebeba476ebe13684eb8687baeb6b0ca8eb5881baeb500845eb1c83beeace13c6eac36ef1eab44034eaac3b0beaa4dc92ea5d0618e9e3dfc4e9b88a37e9877a69e9430aa7e892c0b4e891754ae78c552be7311744e72b167be7125d9fe703cb5fe6a7cccfe6a45857e6918e0be6527f1ce643761be5f2c308e5563db7e50d18f3e4386609e3cc9162e3a3bb46e3412cc1e286305de1c02f6ee03fa7b4df0b1436de7c5035de355179de2570bcde139a83ddce86eeddae2572ddaadc85dd5c7139dd3b2710dbff73e2db7c6105db747efcdb2c04c2db1575efdabcacbb
  | 8, 13 => 0xff257e59ff123350fee73185feceb7ccfeb99d2afe971ab2fe96364ffe87aae0fe09dc14fd76da79fd1304b1fcd4c3e5fbcfa734fbadfa39fba0a51cfb8cf931fb3c38d9fb25dc2ffb1f7172fabb6945fa34b161f9554771f92dd199f8efc2edf85d4df5f8437cc5f8037aa5f779aaaaf6b22f67f6b00b97f61649e1f5ccb364f582bca8f4c886ecf46969daf4643038f3c7c4c5f3c7c120f36e4cfcf2feec90f29bf981f28c5bebf24622c7f1de1c4af1af9c79f198da04f179c596f13196a3f0ef3257f0715766f071128bf05ab396efe921f7ef2e9b0feeca28f2eeb98278ee9a4055ee18b783ee12c54dedbd194fedacebaceda65fbaed71f1d3ed070007
  | 8, 14 => 0xfffdfc59ff89d50dff652815
  | 9, 0 => 0xfe971ab2f9554771c708d5a6c68acfd0c0a94172b158ad0fa0e187958302b3d662a89ff75d017f514e31041e46d9577144efaef6448b58421957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1800310000000000004002001c40000410022040009020100000000284080020004400001044020000000620810008410080000200144000021006200001800110000104028806302a90060800100c0200002106290025440018c14000608040000410022018c28a041820000000840800090804000005884205001a0201000000000000c004218040a00100062000018020100500d1210c01222000c600401400a300
  | 1 => 0x824210280104028810002098040000214402000012220100000c4008808006088040000215042010002442100000c14108040042180400004100e204000824210024404018c000060908400001400e2000028082102000d12108000042004400041400a300001a203100000c41008032a6420860200059042040010807102800c94108100082180408003100a202000000000000084038800008018a400401500a305
  | 2 => 0x822010280091018800008a81440a00400852000018a62102800d10088000040180400000400e200001aa03102800c0018810004200c40a000280620000102401020000000001400a010a40a00000021010008003102800c90088100080192400000000000200280421028010420480400809084000031081202001022010000081310808004200440a0013040200ca918821808008531080800629084000043040200
  | 3 => 0x308120504200c10000600c400000000a101001020410200006028814000a01440800304c020000180031028000a038800006a80440800314c42000012020900000c0200800000000c200004004920000004031020005002880000001082000034081200000800510280084100814000901840000140c02000000c0710000002028810000301440000000c01000002460100000c002880000000000080000040100
  | 4 => 0x1a82010280000210414006000440a00000021000018803100000d4104814006002440800300402040029062902800d010480000a281040800354022050008001102800c0200814004280c40800134402000008007102800161008140001024409154100a3040000082080800c5018800000101c4000014002200000000908080140434810000008020a00058c02050022a0710280011018800000000c2020045402205
  | 5 => 0x2806490280000300408002608240000214c02000022a0310200094104814000501c40a003000a204000280710241002038c10002600440000000c11010001a6010000000028400004a80c40a000000e1020010a03100000800288100000080204000080e2040010a20102800020388140005024408005108120400182601028000031440000240044000015002205002808490200002028800006001440a0000006105
  | 6 => 0x1805100000c4008800002a01440a00350812050010a0510200014038814008600a400003140a20400102401000000c104800000001c200001040e2000009a2610000002018800000301c40a00000411000010003100000810388000042890408001500e2050010a621000004102880000a010a408000080a2050000a031000000600880000648144080012440200000982410000115018814000100c40a0042005200
  | 7 => 0x820040518200051300800002401c40800150022040008207102800841048140028804400003241220400188031028010c10480000070244080021041200001800110200049130800004800c40000000c010500090031000004d120800008a1024080031002205001802010280055200810006201440000120c02000018a0110000081410804000a80c40a000000a10400008601000008c410804006081c400003140a200
  | 8 => 0x1a84090246055300c10002a8244080034006200001802090200000008414004281c408003040620000202801020004d300800006298040000000c4100000820310000048104800000301c408000280e204002120110200081018800006210840000500c520500082621000000c008800000000420800400c02040002426100000c5100800000500440000030842000000040880000411308000048804400002040e204
  | 9 => 0xc0510200000010409aa8200460800058c4205caa0860182000850388000002818400000340e20000082011000010403880400648044000035085205001024010280000410410006020840800254022040008260102800c9018800004080c409040500e304001a04290000048028810002080c40a00300812040029884902000810088000086012401043000a3040028062902000d4214810008009a4000013006200
  | 10 => 0x1028210200081048810008a80440800420412008aa0801182000850088100062804408000240c2000000c0110200094018814002610840000250022046c10282182000800088000020890400004204d200000900710000144024810000201c400001040a2050010a01100000810288100064208402004304920000102601000004c0288032a8210060800300082040018205100000812108012a0801c6000001404200
  | 11 => 0x60a086018241016300c10006210840a0012002204000820110280114024810000818a400000100a200001a801102c10c0008c10008610a40000314062040018a201028000e018800006080440000450022040018805102800120108000005004409040280e3040021260102001094208119264208608004008d200001a00110000004018800006208040a00350062050009a07100000c5038800002018040a0030085204
  | 12 => 0x1820310280084048814000001820000414c0205000002088200000300410000008220a000000e105001920310200085300810004001c40000038022000002003100000550088100020808400003104120000202601020008102880000060084000020402204000246210000048300810008610240000050852040010a4210280085010800008481440800010842000002042900000c41048140004810408000340c200
  | 13 => 0x648800014c404814000010220a0050105205000002688000000214414000018220a004240220500000628820000e04881400002122080000085100000006288280081300814006281c40a0000006104000006088000000120400004280440a000281220500000070808010d028810000008020800000c910400000620828000003841000000082000000080104000008688200000404410000001420a0000012104
  | 14 => 0x22a6010280115300810000302440a004040e2040021260102800c9320810006280c40a0015402205001000910200000304410006400c40800000091000010a601028014c414814000021020800154c0204000008008200104200810006081440a001040e2040000042882000c8410810000010020000000c81010021a0110280055028810002a98040a003041220500000040820000204881400001022080010012205
  | 15 => 0x40082800c5210814008080c40a000008d100001900910200081038814000011820200304c0204002020510200115200810008281c40a00058c02040000006880000c5028814000a81440800304062040019207102000c50488140064014408001040a204001820710200101038814008481c40800434c02050018809102801141048140000098200003500a2040000064882800c1210814006002440a0053101204
  | 16 => 0x1026010200085018814004a9804080000048104001804010200101210814004082440a00104122050018a0110280105028814006298040800434c02040021a07102800001244000060a084080032412205002020510280000014400006a814408004240e2050010203102800c1048810000a00c40a00200022040010a0710280094038810008280c40a00350412040021a01102000c9018814006080440a003040a204
  | 17 => 0x848828000032041000649804080020006204002026010280080038810004080440a00434842050018220102800c503881000a420a40a004340e2040012a0110280105008814006081c40a00324022050022a051020010d02881400608044080040402205000826010200101008810004282440a00314c02050021a03102800c8008810006a0044080000009104000820110200105210814008480c40a0000005104
  | 18 => 0x908280000414414000021a20a0000101105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200400
  | 5, 0 => 0x1c0405815050110001301c070480f00c030441003c0e0340c01c0b0280302408018070180501003
  | 5, 1 => 0x841a0801d0600c07c03078060501704c1d004160180c0700b04c0c06c13068190600604c0605c13
  | 5, 2 => 0x581d060040042a090290181201c230a02706026094160901d00c0605c0301c2201c1708c1f05822
  | 5, 3 => 0x542c01c0c0300601821068170241509c170102b0901207c2a050110242906423090140482107c1d
  | 5, 4 => 0x58150d8350b8340002d0481803811074330c8160c418054230c0160002f074230102e0102d00c20
  | 5, 5 => 0xf41f0dc1203c1f0f0190583b0101601c060842a0040b0e81f01c090e4380101f0ac0e018110a837
  | 5, 6 => 0x542800c4410c420e818030130a041074230b41608c060e8120b41704c060c0400183f01c120f83a
  | 5, 7 => 0x300c3701c2212c16128350782312417080370640a01c480d40700c4703c420184610045
  | 6, 0 => 0x1805f178591743e0185c16c5213c5a1645801857068561542315053148511404f08c4e1344c05c1e
  | 6, 1 => 0x168641cc6e13072168711c06f1b86d1b06b08c450246a160691a0671846614c0a1945d1906318861
  | 6, 2 => 0x204801fc7e1f45e1f06d1d05a10050190741ec7a1e41518478004131dc131d80919c751a85208c74
  | 6, 3 => 0x2347c2301a22c4c13030228891b8500781019c770708813487068862148405c4d20c820184c1f04c
  | 6, 4 => 0x18c602685e2649825c0a25895250161cc9324807244041686101c712402323c8e1e01e2103d07853
  | 6, 5 => 0x29ca62947d290a308ca2130a116816180a0060651302b1f01401c9f180632789c1d49d1789c26c1a
  | 6, 6 => 0x2b40a22cac070ab1c40f2a8822a4030d47816830220641b4741e01e2182b1d8a81d850190520f45f
  | 6, 7 => 0x210b2270b1018502c04f1309f148172bc5a2586716861010230b4180781e028611489e1304c13cae
  | 6, 8 => 0x2e0140604c2dc180304c1dcb62d44c18458078512d04c140b31309c1d44c0b42304c7f280661301e
  | 6, 9 => 0x60520f8532f4bc05030148bb1fc6d2d41d2901e0d4a929c232e85a2e4642a87708c212a02308c7d
  | 6, 10 => 0x1f0843100f05c06154300581e03cc33086713013288c116806088823001e1b806068bf2b0be14074
  | 6, 11 => 0x168811b05e06804018b80784e22c8631cc6178301885e1541322c601cc522241d314b70545818088
  | 6, 12 => 0x1986108c4c27050258523389c1d418060612a4cd13086078cc04c5332c1a0f8bf268ca32434160c8
  | 6, 13 => 0x18c183505205097050b81a8a334c6d3484c18c751e81e1784c3441f340c81845e180882606133c6c
  | 6, 14 => 0x1d4601e023368a8364d82d0231d822180d707422258b9178af190b708cd422c6b0b4d63540506061
  | 6, 15 => 0x37c7526cb01c4de35425270941d0dd370db05c0a0f85f0608901026190ac1305108c601ccdb1c406
  | 6, 16 => 0x3886a148e138067140600d05a04c761b4880ac1e11064154940181e0747f264231b8551306506896
  | 6, 17 => 0x1304c23c231c4e914ce817ce42585e08c61148d207c1539c0a39c7f168e6394e42ace31902706061
  | 6, 18 => 0x3c41a0587c094dd3c00f09cb43bc1b3b8171805e3b47505c2308cec0b4ba0605a22ca3168743acea
  | 6, 19 => 0x3d0c1160e52384515465068711944c2c81319c7f18cf3350352005e3c89417c9d01c8908c441b81e
  | 6, 20 => 0x6806308f8168f72a8233cc6b1e04c078663d83e1d8c12789d190f518015068c92a01a078642e06b
  | 6, 21 => 0x3fcfe1686e018591706a350ef3f4fc270fb0786003cfb264262340f3e8ed130091149f130f91781e
  | 6, 22 => 0x3d45240c4c018232e5021785e0109d1705a060941e81e305012348b08d0018877078230885e3dc8e
  | 6, 23 => 0x329050946d1841801caa1fc140680607887410b01f026078531e4230781e08c4c3a89f2b0bf19873
  | 6, 24 => 0x3cf61b10817c60130a317c4141cd218459338da418b12c45c308221c4151784c390230788b08c1e
  | 6, 25 => 0x2e4651cd0d1480c0a813430b02a83e0590b22c3007c1c01c1b1310a1850906071284063546020418
  | 6, 26 => 0x1808b3a81f22c234487c2202b05d1114865048dd4410f258e41fc670acd61302306c671d50e1bc64
  | 6, 27 => 0x1a88134818194610501808508010141b47a28c2b074503cd13450710186d44c841781a3b489178a3
  | 6, 28 => 0x180060ac611601e258b016c5e1a8d21988518cba04c5e0283c0887408c162c41a0686001c0a184da
  | 6, 29 => 0x1b0041d4671d88907ceb041160885f2507420421290604541d1481f018b5324611c4ef13060148fe
  | 6, 30 => 0x22c75468731842317c36019191544d06867069180d48b0783e190ab450b008cb018c1e14c191e117
  | 6, 31 => 0x470521b8771d4b508c641dcad1bd1130875130510481713d1b2709a078c918cf50c05e1480923c5e
  | 6, 32 => 0x15133445a2749c3ad084846e4804505cd228d1f3b45c1e0b826c16170554786018077474760cc2d
  | 6, 33 => 0x19427190141484c19c503546c078f408c6d1fc061d4b048c2b22423344062fc992244c488a720806
  | 6, 34 => 0x4a0c435d270741a3444c27c23268680f02308d26050c14942314094130162e8750c06e490181480f
  | 6, 35 => 0x1dc1e1f0844988b054b125077278e118082018c93512b44cb8320f34a8514a46004cad4a41a1d46e
  | 6, 36 => 0x3c102c11e061142e4d14b41f1b4064b082114a0018aa1846e3241e060f50401222c13180d01f014
  | 6, 37 => 0x134d74cc2322c8b2dc220185028896018f601932148230193108d301686c4bd2e3506629c6a2a41e
  | 6, 38 => 0x1c460180da0685e1806e1688b0184c4380a2949f4d5342c0561fcb028c611684d08c5e1301e29c1d
  | 6, 39 => 0x5c6604d3820462168734dc89305361305f4487305cdd3c0a50787c250391603008c6d0600604c18
  | 6, 40 => 0x15c1f2e01e348074e8150781822c1704c221c8522c0ca08cc2104ca07cd14e50a019100301e0304c
  | 6, 41 => 0x1dcdc00c5232477225234f894178632885e05c60178974b84c4f50d1481e010d01846105d3c4ec23
  | 6, 42 => 0x1314101878198be4400601860500611e0152002b1d8234fc7522522354801789606071050b22581e
  | 6, 43 => 0x690c39c6c2254413016168da08c7d1147c2148950cb7194d21b94205017130a8068600107320458
  | 6, 44 => 0xf0dc060a91cc5e13c172c01f1b0275144c1dc612c1103741f4d84c08c521ac1f1c45636c8b36823
  | 6, 45 => 0x1f0b71949c328962e4813749421c4c40d464780f450a21fc2d2d05e0493f2085e08c51168de4ec1e
  | 6, 46 => 0x218d2520ba08c0f160d22e8b02789c08c09234f50d0b41805f51c823cc1e1dc60084be1781b0290a
  | 6, 47 => 0x3281803c6c0cd4c2594c52c4c179472246d168641314a1807117c3505c8824c731813f3d4ea1f149
  | 6, 48 => 0x540061dd132e09c53c1b4281f21c9d238da1d04c1808b180161840405d0647805538b1534333544c
  | 6, 49 => 0x1305a0289a3041808c60268ba0181704c532a417325320703d370b92042d0188f190580182301918
  | 6, 50 => 0x504e440f6060503a11f3085223806300601311322452058221f0602dc522206107803258870d06d
  | 6, 51 => 0x787508c2317864320da2b096078192f85a0180f178f74dcb822c712c8d501045130180f4312dccc
  | 6, 52 => 0x394611d5184b860019523ac1a1848b2e84c1fcd205d51194631f08d404f55245e171281a89d07885
  | 6, 53 => 0x4fc271e06119155348f6204060b45e0b5541d8d11880932075374e4148941f0a254ca32a8d239013
  | 6, 54 => 0x7cb12f8185686e3d423284611d55956157284232c05e02423140af1001852c1702814054b155833
  | 6, 55 => 0xfcd228ce41300a324523b43f270213782305487568b1130c901cd81307c0710c0d0d214406210b8
  | 6, 56 => 0x22c101f0e51808025c1a19ca71d045078df078820181e0cc852e49c2206533115068231d55b018a2
  | 6, 57 => 0x2c46919c6e04c6b1306209d0c394a14f4953695e160f0188235747c05cc53c07321c653481e2255c
  | 6, 58 => 0x440607c82160185801f2948019060148172650c2c0750846457c231c46c1689f2e81e4780f1304c
  | 6, 59 => 0xf95f21d1c1106e16845029611c4a2019142587a288bc3ac5e250890405a1c47c1b45e180eb2040a
  | 6, 60 => 0x34858084151e95c08c582687359473068613b0531d0ea1d4970616419c1423c7307563230185880a
  | 6, 61 => 0x27005504653b1671b05a1b06150c1e18006058ca1dd661c4643c0602942505c2213035078b10b417
  | 6, 62 => 0x4403d04c06328c934433018051311e2a409148d122c4f2907815c2301568028c80785e184733bc9d
  | 6, 63 => 0x19045ac1e3ccd20601509ce5050da5a81a2a85a23c2d2587c029692581a06003018161401614930
  | 6, 64 => 0x2703528494148120856c1b49c4805630823060dc1c459130990507f2c4c9308f3178751304c3d440
  | 6, 65 => 0x8c642a45a2884c2f1210f85a50c8008c601b81f2886a2141c130351309a1c005258065b4d52841e
  | 6, 66 => 0x4dc1f1840a0744d160521481e184d1214f81f01e3a86423887031102b16e1904c018642c08949806
  | 6, 67 => 0x2a01e028062001a08c601684c2885a0742d188a907c9c5bc55308670b5313201e130614dc8b07864
  | 6, 68 => 0x1f02321c55425115c00601c170181e21c4d0f88b2c452018232504c178822a0613087a2505f3ec81
  | 6, 69 => 0x1b85822d01160312b4ed0ac33184191f08907894288dd1b4ed22c8818c2317858018131fc9c22c16
  | 6, 70 => 0x5c9322d023180060f80a19045364890288b5c4181d874348232686c0501c1f06124c871f07807930
  | 6, 71 => 0x168a32744c3409c08c1a20021184621685f030675d05b188234405e5cc331cc4c130b70191e22c2b
  | 6, 72 => 0x2904c158214dc522a88b344b50601d1807f200ad1601e06006028de13445184062747526d5b1d565
  | 6, 73 => 0x1b804228092882d15cc92288922c8227c312a02b2f8065d483210be5702d190b0184824301f180d2
  | 6, 74 => 0x1697a5e40a3dc501b4a15e04c1489d5dc742a45f1f08b1c45d3c08725d3f258230197630c5a3304f
  | 6, 75 => 0x1306b13165160230784c4dcf3374732001e5f052018061c57b1cc8d3dd7b0283003c4c208030284d
  | 6, 76 => 0x1544d1f06c20c7c1481e1f0171308b07c4c0305b2e0c20182d084770d4505f45a130671808b1684c
  | 6, 77 => 0x94ac14c573449c1483e1fc0a48c8b4d57e1d48d08c771803e148090acaa028133940617c4c13023
  | 6, 78 => 0x14858270221681e078954997f258061b85e17947130582e8962a41c1b430248522c8642382d08cce
  | 6, 79 => 0x1dc5e08ca6178ba0f49909cb71f03d0f450214874690c338235184c270063dc4c0781e3245e29d67
  | 6, 80 => 0x1684c08c6f521824407c2a8611988714862190353481e130d2044c9180030d4061b4882848b60580
  | 6, 81 => 0x68712093507464238ed0181726823190f9368d40680622413010f328cd1029832208e140523f8c2
  | 6, 82 => 0x2c871350251cc1e1685e5407816c640b47c4c14f1905c1f45a018031784c1d46008d2208c73600b1
  | 6, 83 => 0x1ccaa08cd2178a2168210b4640644c08d85258a81941e22c5e4fc05441841d45e190121e0601681f
  | 6, 84 => 0x1901361c52130641695a22c1818423348641646523cb822d861707f4bc7f22c6a1690a3ac631784c
  | 6, 85 => 0x4fc8507c942ac3d1848d15d1d01c744ac0604c841e188274b108c07028581304c4241314c760141e
  | 6, 86 => 0x6867080061306248c502889914821480991b45c110d32e418019892091c1b04c1300c2c4613301e
  | 6, 87 => 0x8c3d2b55c6281e4bcc15892f3546b054e02c4e05541e14804018610784c17c9d3b452190963a8a3
  | 6, 88 => 0x130f9028c14fc9c0186c0610720071130601785f0d51d174231301d1818c18d8b3f85e2700616023
  | 6, 89 => 0x3cc0f190870280f264061e01e1e0231d0cc29c6404cbe2845d190211d1204c4751d850060c21b85a
  | 6, 90 => 0x19c613555c270f50180006c8d34850140731545208c5a1e8c9130845c40617c5a1784c274234dc17
  | 6, 91 => 0x14823130144e91d171371901a074b11f05a14925368a7320646386b23d4725c641f18d19c0651c6c
  | 6, 92 => 0x8c942e05222c643681f130061c41f1fcec0605b248641481e0b4611689d1b0064397d23c0a0609d
  | 6, 93 => 0x344751e050370341401f640131b8221306129096438441b8230785c0787c1685608c52050170798f
  | 6, 94 => 0x9c0a1609c2f593304aa0546619050160062006e1f044019714d40f1486164803130606442a0790c
  | 6, 95 => 0x6804074ef104070ad2e08c23351942502708c150608b1306052c1e2dcb11945f0d4230b4582646d
  | 6, 96 => 0x181652c51a1802b370231306003959130610781f374a318813060ec0d4812a4231a80305841130ed
  | 6, 97 => 0x1687317c940604c028172e4610486417cb90f0124805f6581e190712881f6551d44c5b250ac190c1
  | 6, 98 => 0x13a35c1f264a21d01e1b5973ac9a1f023078674c422
  | 7, 0 => 0x2841e185981b4a62a8e43919c3c09c1802366cea6684c14864664a01802366060660d52e461304d5
  | 7, 1 => 0x130f90944c68d09069a23c1a1079a0184602e19f02861340811f19e280d03c19d21c6d320e4270d0
  | 7, 2 => 0x19109425a6205092987168057390872791403ce46646167485019a5148cc40c4c270f01b5a40789c
  | 7, 3 => 0x3544c22c1e66071078a92c871190b269c9c1980a08c6d1845f199321fc3408c4c1b8da214551841e
  | 7, 4 => 0x1c47921ca61b46d69c56079aa08d32270043705c6a0d5450d52b0f02784c6a471675a1661a866d9a
  | 7, 5 => 0x3c132281ac0189c341ab130b20789e354a01909d2346d1901e22c641301e1489e1841e148561304c
  | 7, 6 => 0x6c1af3404c1b5321480a08c4c6b9a5078a01c5a73c09c08c181847c6b51a050742141e08cd81908d
  | 7, 7 => 0x340521499a078b26cd036c860275a60689e271a64692f130853c0b2079b11311469c8b3c06113127
  | 7, 8 => 0x6d41e130231859b3904c148716d09e6a023190f0079a6390d53c0061c4b808c7c19d032043e6bc9d
  | 7, 9 => 0x6601c1786168c1e08c9c1809e1b4e42809e16c9c194612e1091408b6d813298712c9b76d86007871
  | 7, 10 => 0x2710908ca6281a5391a56e01e6745e078a0250d52144c08c4c130f0190230702b08c063409c6847c
  | 7, 11 => 0x42423210232b8b147dba2a89c1b9090789c181a62811a079b966464340d108c710791a6cc611b509
  | 7, 12 => 0x1846421c1e1842348d9d184b71905228085669b0130d2184522c1bd078522107c270b16f0276eda8
  | 7, 13 => 0x6f8a72781e468f02e59940cd007860680b91c41e18c664444504c5e665b32c87128122665b314823
  | 7, 14 => 0x3c1c16d01e5291a4504c6841e354d54549c21d1a684f56609c668a73f852690603c1c040c1e6fd9a
  | 7, 15 => 0x198d5130f00791a70c801f0611e0be149090106408cdd0785214806131ba278e51d8896e5c2149b4
  | 7, 16 => 0x715a72709971109279096859821daf1c49c18060699c121ce4390521b41e468612c49c66881665a0
  | 7, 17 => 0x18c236840639110179036adc7019a013023680236d08b40d986cdc63c04c181142c81e05cb06e8d5
  | 7, 18 => 0x149bf355a41adca1b5a157c851409c1c4c169c751848d078774247c7259e6e5c81b41e2141366060
  | 7, 19 => 0x131cb280646d598078a127198184b2078526adb61d91a6d11427061148712c89c6e852079096fc8b
  | 7, 20 => 0x8c50281032087f0781e148236cdc13906d08c752704c4c81a72c1e1d47c1481e6bc1e1b5cc1c478
  | 7, 21 => 0x784c190231b48708ca0355ce28061734711482b181b405c2314c81078c90941e3dcf0699c3140d5
  | 7, 22 => 0x35461278716cc4c2708569d9a04c642e109061a745061078f04c9a1130144fcda2e00a4505f1c471
  | 7, 23 => 0x14806149d108cb22649c21cdc299d0690641b44c1b4a00701e73c23130b01304c0708149871724d0
  | 7, 24 => 0x74c0a3c089271a0425a07481e05499190e10789c07860148b239064019b5079a014852270ea6e8b2
  | 7, 25 => 0x6f9d548871078712dc612709d6681e1801e180b70187f148a02d07c1c41e6c1092c9a466088149d4
  | 7, 26 => 0x35460390711319a184d46d81e18c4c07823178276d5b4148d519027130523c1d61c5223541e22c6d
  | 7, 27 => 0x3a8f06688b181a72044c08c1e1301e088235dcd01302305dd773c9c1f01e278230799a2702327861
  | 7, 28 => 0x6604c7049c390aa08c067681e308787641e191d84c8642c8604d5981840a6ac641d806669d114825
  | 7, 29 => 0x6c01e0789a2504c771db40c52191991b4944c9273541e450b26cd1a6d01e39025079a7130d0450d5
  | 7, 30 => 0x78647745a7789e079034c885185d0775c82146057864149ab46884130642c4ac23d9a1308b39039
  | 7, 31 => 0x69d191c41f27071235a069dcb684641419a08c06079df665326805035487215af271ba2c5a119110
  | 7, 32 => 0x606d7209c088a71c4717391a3c0601b41e180641c41e131a4680b91a89e28c1e08c2308ca018485
  | 7, 33 => 0x340f0780c11d4f01901e1fc7c704f0194753c1a508c1e6841e1c4d5468063541e2e1b54e8051fc61
  | 7, 34 => 0x19023131dd08c710781e1bcb178d03789983c1036b861179b0691e12ac85354b208cf0068610799d
  | 7, 35 => 0x3401e680646bc1e08c9c2707a1853f6fc06184f0191b56991a57c1e2152742452028f040c61685a2
  | 7, 36 => 0x4c91a0784c2a44c1c4a64688573d146981e2c1ab0713242423660640551a270d0669e46608722c7a
  | 7, 37 => 0x1b49e1849c141d11847c7a10369023194d279c6d18109744941b42379852281e5078711c4616841e
  | 7, 38 => 0x66999468a01482322cd072c6d6d061131cf661e307861778e414877058991c4600789c0788535452
  | 7, 39 => 0x184641f1af1481e425ab744644247c0784c1c5e51806408da73c08b47c8b0d02379509424640781a
  | 7, 40 => 0x1849c2704c795ea4691a4248b7a5a047c230f052425e5148e42c89c191ae1e85e660856c1a21901e
  | 7, 41 => 0x690a0078a04459a7add6720ea774610886535485180523a99a1c4a669c52149a85501e05c7c698b2
  | 7, 42 => 0x1306d355b9689c114825279a6180e41306d280600959851c236849c2c81e131ec200646fc642c84c
  | 7, 43 => 0x131b9079a1278612719878ded3541e08c231c4617200608c4c130d51c4aa06823218e41907107823
  | 7, 44 => 0x21c1e08ca466052741cb09c1e019a66bd094c9ef7b99a6d04c04c23149cb279d2668526d0d5299ae
  | 7, 45 => 0x1d471051af69da1079cb469a8681f0424e422da43cc616cd03271091801e13198450520784c4691a
  | 7, 46 => 0x27050180a064c5b270ac7c5982706d1308b6c1cb3909c1d4233d464078b20181e2c9187581e3c052
  | 7, 47 => 0x39071155bf0999a3c07f6f47149c0635406759a7724a0181271844c2c861185a23911a271030789e
  | 7, 48 => 0x26850270716e42370c871319a344d5079b00781e699c866113774616e9971dc5f79416298f01545f
  | 7, 49 => 0x69f5451f4061bc1842339103668d508cd06d4644250905087078237cd1a11406391d67c8c97081e
  | 7, 50 => 0x6b052069981c4a01801a271bd78cc1425f6190251c48521423280a617922740b927064195326a052
  | 7, 51 => 0x3c06628c4f185f86bd03405d040dbe705f7720e408c713c04c1909c08c1e079ac08c4c1846168034
  | 7, 52 => 0x181af08d1f354603487120485078dd1805247c77184b24b84c08d14270d0424d040c5529864684b7
  | 7, 53 => 0x781a08cc80505008c712c0526682308cd01301e1311a1e8061805622c1e6a006698db69c1e1b450
  | 7, 54 => 0x2786d130061c48521dcb204644444c069a4468a069c872706d1c5c1290af40d1106075190646d0f0
  | 7, 55 => 0x8cdc1481e251e3131af1481f66894668606a4773c05208cd57e41e270642a4601c4aa450f0149b3
  | 7, 56 => 0x2a9b4574e4288230184c3a8fb2c823271da688a0391bd1845269c6d191a721c9e08da1078613684c
  | 7, 57 => 0x681993411a14885078644684c6610933198148e4281096c0a01499a2a81e698a03c1fa424f018460
  | 7, 58 => 0x7864160641d4f03c06d1b41e1c5fb2c9a0191104508b19089450d02c0812989e2144c1b417019a8
  | 7, 59 => 0x724060789e22db32701e1306d24c3e7d050698d5079146601e28cf02811a0f875130a07f023450c2
  | 7, 60 => 0x2c91a468603c0501c460390b24241e1811419071078a0354643dc231c4640786c4244c029981301e
  | 7, 61 => 0x3c061354233c1b7079ff3245f698e44244c08c617f8c9079fd795a1271b7271a46141e299ac6c1e0
  | 7, 62 => 0x7801e2746069c232159d6909c0613f148502241780052131a0079990784c3c0141849c4c8712707c
  | 7, 63 => 0x1c59a191e113052758e470d1a678f03c1af25199280060799e08da6214b21c4607284c6cc611fc60
  | 7, 64 => 0x674f3450608047c2991a1301e1409e0787108dbf148711319a29c60661097406108c6407909589b9
  | 7, 65 => 0x154e4019c20786022cc516d091919a191032146108c5269d9d2c0520686d130526d598028601901e
  | 7, 66 => 0x6849c72c1a18503680641c51a1699d6d02367598115431c461149e56fc1e17c572c1a56c0a03c023
  | 7, 67 => 0x148d1215b91c5b073c060789c210732c909224b16f423271b3078611c4644c89c1308d700f0809bf
  | 7, 68 => 0x6607128423079bc6bc1e27023131d26688b078b266823184a018603131cb3401e0151466de12a464
  | 7, 69 => 0x4687c2dc50688173c04c0b5da185591905229c233c06d1c5da078587947108c5b68cb96bcca6b071
  | 7, 70 => 0x6e4d07941e669a3674b267464181e1690c86fc172e20469ca029823131be685bf1c41e3906119061
  | 7, 71 => 0x469a04246b271a16dcd53cc9c224d51f09c1e910071e36a1141b532442051f01e185f80288501864
  | 7, 72 => 0x288f3818d5078a40784c0789c19da62704c3cdbf28c3e281bf340f028109741a1185d61484c28c96
  | 7, 73 => 0x3d59e181e008d1a355b0140610784c178b2130601b41e185a042423140850791a6d04c6e4f042423
  | 7, 74 => 0x27050451b06c01e1486078caa6fc7c0791408ce42c861468a069c4c19207180b27809e688b74684c
  | 7, 75 => 0x1c41e305bd0791a79cb11b51a078b113006188234fc7f820d54699a1487c661e51913f40c4c13023
  | 7, 76 => 0x698e46a04c08df4178e46f6092701e1b41e66cf0131b31f1cb270f0444713704c6681a4316434932
  | 7, 77 => 0x2801e30485079bf391bf1860b1f0c10d04c07888631bf078f0829291801e08dff355e508c52355a1
  | 7, 78 => 0x66875425b74241e2781e3549c08c4c0782342509355a67e0a01fdd0190a00c4502ca0c148e513019
  | 7, 79 => 0x1304c3401e131b519d9a2c0d0184d51801e251a61901a1808b838f0354d50189c49e0d2c45b148d2
  | 7, 80 => 0x9c640cd9e08da0424f0148640146168464079036bcf83ac7c1c485299bf7581e6d04c451a17946d
  | 7, 81 => 0x4685a744d5844f0281a2840c1131141309e085986944c270582741e3685083c641909e4408117875
  | 7, 82 => 0x29d321806d1806427850768f069dbf270e41151a215c96bdb6078a02788866103079a414998185b9
  | 7, 83 => 0x8dd06c1a608c82190d53b19a1309c1a84c281b72709c1484c34a12660d52c9090299814871079a1
  | 7, 84 => 0x1c42d07853078f3228526d0d06b8600784c21c600ac4c6f5d01311a0787c08c17271a708cd0390d5
  | 7, 85 => 0x131ae21c8442461684b108c601809c078616946408c992809684d3f19132068f3324a0079b707826
  | 7, 86 => 0x214616608b424d5391a6298640786d6d1bd29a14181ac08ce42086d00cb273c1e3681e3451a424f5
  | 7, 87 => 0x130352805229cf0855a1078f0190606dc1e2141e078a007806130d56c0570788b13199215b03541e
  | 7, 88 => 0x1486408cb27949c340947509c3a81e668522506d6e4640791a6d4d21409c3c08b0191a18452078d5
  | 7, 89 => 0x354b7668522704c1787a2c8256981e1481e181f43449e390611481e7d1a8185983906422c851f1d2
  | 7, 90 => 0x149b37086d6c01e8588b0d04c08cb208c1e1804c0d0233919a338811c45021c9e72c7c1804c341a1
  | 7, 91 => 0x130236745207909675e5168e4391a14244c08dba4501e21df885c9e69dd06944c2141e215f8740d5
  | 7, 92 => 0x271c22c4601484c660f01809e018d58604c1841e078f0425a6278812246034871699bf0681e3c06d
  | 7, 93 => 0x340603c1af8711a6adaf689a86c21b08e1a4c8b21fcac185bd1c4233c1c2355a018110186196d5a0
  | 7, 94 => 0x7830131b7140e4878b06bc60018641301e270522a59d079a4450d522c1e1c40608e1d1c59907c1e
  | 7, 95 => 0x7a1f6fc716688b281a62e8b20786d298502159814887704c83041a1849e4500678052374234501e
  | 7, 96 => 0x2c91a25cb2530f36684c07a042c4601306100e1c4686113077180236749c0787f3549e6602308c77
  | 7, 97 => 0x778603548d22c344246d078710782307871278233907c321a06810907cc8880646699a1bc194c823
  | 7, 98 => 0x1484c6e8d505c06668e4078a6078601605e288da1841e0f88575914184641849c27052468231b4d0
  | 7, 99 => 0x1c4616d11a1491a1ddab2c9a72981c36871278a016cda08c9c3c071660e41fc85795a63c006885af
  | 7, 100 => 0x44460130601905814006794613c0711b5031c450674713909c46823724f02001e028d11c49a69d1a
  | 7, 101 => 0x3c064204d50785f07932681091541f4686d0799a6d59807866699b469c74450dc1306401823371bc
  | 7, 102 => 0x708a2018a0468a6668616762227071298b23c0a03c06d1901e1306c661af140a0181a2204f014850
  | 7, 103 => 0x7860425cb354dd08c4c2801e27061758e42781e892230781e6e5324686708da1469dd6986d280a3
  | 7, 104 => 0x664616809c185be2a04c69c7169852270e42500a660712790908c9c769a101914280a0380716d887
  | 7, 105 => 0x19bf0787529a276741e340f066052185ff1b464079146c1a31fc9e185a708c23898586687c1c625
  | 7, 106 => 0x787c190d528061190d51486c2a5a1661981481e27114185a0680063c01e191c801a113c006184a0
  | 7, 107 => 0x7871215a1018451488128053288711e0641c4616d0e46c09c250236dc1e1c46e6605a6b8b025109
  | 7, 108 => 0x7861131c1468c908da71c4d06bc6070cd5168d5299031c5a63406d759a35c4236a0f0190233d423
  | 7, 109 => 0x66a2966a043c09c1806178db98a03f4c9b01301e14823132041b1091c47c6c0a008c9e0782366423
  | 7, 110 => 0x2a84c0781f391376fdc2140b0131a714c9d661a06bd9a068456844c2706466064681096d19a08c45
  | 7, 111 => 0x2875699a41f023785bb0f817784606602d6604c7961c0783e43852451e34c8184c99a0782319071
  | 7, 112 => 0x1305a2805208c0a271c81811a1900a1b4f00d1bf794521481e4684c6d1a6130a22c871130e414c52
  | 7, 113 => 0x6f4d01604c130771c5981306124c4c148d03909c8a909018d5069a619cd5348e472c642c81e08dbc
  | 7, 114 => 0x3901e0b4611b1b61c4d0355c9078c81b55a3c1096d08505cd51f1a0130852702369d14274664d452
  | 7, 115 => 0x3081a271a4149af758a1185a40781e2702301806874a62846d07860271a61305652c9e08c6018427
  | 7, 116 => 0x1c5e36d05a22c1e6604c6fc9d68064190a968cd56849e190602646413041148646fc6129d2e079b9
  | 7, 117 => 0x2c5a6018e46fdb94244c1906028110078b208c1e810232c89c69c8e018d52806204db0444a0369b4
  | 7, 118 => 0x40cb22041e1c5ba2c9a708c711307c0189e424641f11a2151a680a3468f037052131ba468d51844c
  | 7, 119 => 0x1305f281a1660b227023190f01c423468ac18071078f022c1e680b80b41e4c9b0148062b0601c598
  | 7, 120 => 0x18f01f0f018da78101e784621781c1f0b2169ba4683e130644c01e68dd21311a7491a6c04c0f865
  | 7, 121 => 0x1c46e6bc1e078a06bce4168601c41e6dcb2391a0068a61851a3b1e53319b6853f469b32722b21ddd
  | 7, 122 => 0x341f8684641e04c1486428109214232041e07a2c4c876668091c4714506443c23425a7078d58744c
  | 7, 123 => 0x1c47c148b2184e4018ed1bc5214ce46622d21c066742d1b5a1131a02719814c6f281a640c742801e
  | 7, 124 => 0x1481e019986809c4246d21cb0019a46e5031c44c08c06468521802369460190b21c4d56d0b166094
  | 7, 125 => 0x7940a08c781808b390d540c4c469981c49c2c86014823269bf08c6d7062f2704c2709a08c066fe2e
  | 7, 126 => 0x354524684c1804569d09684b26602340cb213861258643c0d0149323c01e6d061299ff131324507a
  | 7, 127 => 0x3546122c0564a300788f1909c014b04884c4689c190060188b4241e698711c44c13064280a02c861
  | 7, 128 => 0x1c4350782346817131bd1c4616d5a33c08d181d608c602a864130b1131ff355ab0f5e16bc606904c
  | 7, 129 => 0x78d50789c078f008c71078233c0d11c4b21806d1899a40cf01806d13061685326659b660603c023
  | 7, 130 => 0x304852701e258b04241e40d1420450394060281e3419a130b2758061306408cf0130718c47f274e4
  | 7, 131 => 0x390232506408c9c08d9a27094018a02804c28085184236f49c1b4f33ac4c215034246d6984c63c1e
  | 7, 132 => 0x8c9e6599908db4356333d414204d50780608c7614064320e42b0a20786d280b82b0178c885355a7
  | 7, 133 => 0x6f235848743544c08c646b8bc704716c0e4440718d1320743528023224601859b1681c21db328514
  | 7, 134 => 0x3423669cd0018e4795c1181992c87f21430019091484c1588508c6d130ad215a3280a0184647049e
  | 7, 135 => 0x2144c1808b391c92dc9e280502163708df3214713c1c16c10966017298611302307861028f00889c
  | 7, 136 => 0x781e1bce4149a4298061b5a0184503c0e4354061bd9a72485154d5019223c09e681dd029031c460
  | 7, 137 => 0x1688508ce4029c969c526819a668522c11a0d0f0079ae27823270f06a0711b45e1306d08cd51844c
  | 7, 138 => 0x78f008c646f4e4425af148500788b6d5d22709c1c44c22c4c2719818238675a679514740501c49c
  | 7, 139 => 0x1484c1c4062c9092786d132392044c1402321c6d2807108ce4018f0681a20797b078b2078f001855
  | 7, 140 => 0x1e9a0660611c41e14866018f0078a072c6018023181af469986851a1f01e130961b4a00946113198
  | 7, 141 => 0x7fd98355326841708d9a180561863b2044c324520296b2823a6801e720660787f130601c41e07852
  | 7, 142 => 0x1848b2c8b2270560786d469f82783507823354640185b685a92985a1405b2720e6c19b19c6114864
  | 7, 143 => 0x268a6190e4468710799a39132299a10799d078741d4813c1b4269d66919b684d540de56fc186c052
  | 7, 144 => 0x130a06f0e42c89c354846ddaf191af1301e0781d6bc52424d16e86418452345bd195a4401a71488b
  | 7, 145 => 0x785f148f0019090159a4ca3d6d1a119e3c469b646885699a64c81e1f0226f02d08c1e2b1a61b460
  | 7, 146 => 0x131e33901e6f9a6191141f01e08d1f6f823299ae468852805a1486139c231808b660714681e1f052
  | 7, 147 => 0x271b7028dd1684c07874468991304c3901a2c503078613c0b208da11b41e7941e6bc713409c3541e
  | 7, 148 => 0x6c0b20788519064355b96611a204e44689c08c711c46e40c52281c14b5096887c675a4374d1130f0
  | 7, 149 => 0x668712707c25067131a6685ba280611c5a808da1079b01306113da408c4c3545108da61b9a03d46f
  | 7, 150 => 0x6cc771901e
  | 8, 0 => 0x8c1e35423131af149a86e9a0660231489c08e3e08c52278611846168c4c66c23185af1842318452
  | 8, 1 => 0x72d1a08c611484c186409004c660234c8521301e685a669852078d0270236d0236699a280231863f
  | 8, 2 => 0x68c611481e469a340c52280a066c616bd9b6cdbd2141e6f41e07823078526c071079b09041e08c61
  | 8, 3 => 0x69c52668711859a40da7664a0078236a2426e4236a1b3130233909c3c01e0785214871148231491a
  | 8, 4 => 0x40e40185b508da11482366ca0270061805208db4130611486108d1413023341031848508c5227023
  | 8, 5 => 0x1481e4681e08c52281a008c1e185bd78c2308c611850918452270233904c39061184521c42369823
  | 8, 6 => 0x1859808c23078d008c5208d99184528f9c17584c4c8239081e08c231841e148643c1bf3c02308c52
  | 8, 7 => 0x8c231482314861130d590c526e85208c6007a3f08c526d41e6d4063909e191a41486108dcb78c23
  | 8, 8 => 0x784c468526cc23079a208d983c0231482308c6190423078526801e148521845208c611842318461
  | 8, 9 => 0x6dd09078f072ce4185cb130d508c23184a6185b43c0230781e08dba4c9b96e93208c611486418423
  | 8, 10 => 0x6c01e078a008c521844c078520790913109130230781e131a6698526d00608c4c6e41e6a02307864
  | 8, 11 => 0x4501e900d0184617581e1305269db469d996642368c231481e1c41e1845266c5208c2308c521844c
  | 8, 12 => 0x18642468236dc4c450a03401e69998079a6079bd668231801e6e91a0788508c8508c52149a866052
  | 8, 13 => 0x78de30786172c9e90c1e08da2299b908c520785214823185a608c4c6d4601859a185091485242452
  | 8, 14 => 0x8c606dc5208c61425a10781e424523901e078711851408c61340e4079d66fc237581e08c6108c23
  | 8, 15 => 0x782308c610784c08c1e14a3f14a3f08c23354851305214a4018598660b208e4208da7149bf6663f
  | 8, 16 => 0x668520784c6fc2390641184526fc4c148231481e468f014823078d508ca0215b5185a2149bd68852
  | 8, 17 => 0x3c0231484c185af180a678c236de4108da06dc23425b3425b3278e408ce41841e08c61184231844c
  | 8, 18 => 0x8f998469c108c641485208dcb07998184b2668232986118461078d54c84c1905208c1e1b4613c04c
  | 8, 19 => 0x78616e4a61486108c711846108c611841e08ca008ca06e86127052690068fc2308c71354e414861
  | 8, 20 => 0x184f01486107823668231b59a1485208dd669c236cdaf1c461131a21901e08c06148232801e904f0
  | 8, 21 => 0x8c71425a7185991841e148521491a900236981e0782308c6108c2390a421481e08c521482318461
  | 8, 22 => 0x8c4c681d61c5a1079a16c10308dba148524681e184a028023215bd1482308c1e69a432724090c61
  | 8, 23 => 0x2c86013023661a8078231863e7041e0782308c4c149a3185a47046108c52148230799b2c89c08c23
  | 8, 24 => 0x3c09e6641e08c9e08c2318452149a208c1e079a69086108c52078236684c184236906178c5214a43
  | 8, 25 => 0x7063e1c452705091486118461079bd40e3f214e4130231481e0791a148612c84c1306d6602390da7
  | 8, 26 => 0x1491a1851a35461904641484c1499869052661a408da308c231b5a11841e1849c08cf0391bf8f9b7
  | 8, 27 => 0x6e5b01841e1b4236d19a270611486118452148f078c1e3544c4c8521486108c1e699b32704c18452
  | 8, 28 => 0x66e5b5
  | 9, 0 => 0x8c521846114861148611482308c231485208c61
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 3 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 173 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 173 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1927 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1920 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1927 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)))))) (range_split (range_split (range_split (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 z6_1056))) (range_split (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184)))) (range_split (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296))) (range_split (range_split (range_split z6_1312 z6_1328) (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424))))) (range_split (range_split (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split (range_split z6_1488 z6_1504) (range_split z6_1520 z6_1536))) (range_split (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600)) (range_split (range_split z6_1616 z6_1632) (range_split z6_1648 z6_1664)))) (range_split (range_split (range_split (range_split z6_1680 z6_1696) (range_split z6_1712 z6_1728)) (range_split (range_split z6_1744 z6_1760) (range_split z6_1776 z6_1792))) (range_split (range_split (range_split z6_1808 z6_1824) (range_split z6_1840 z6_1856)) (range_split (range_split z6_1872 z6_1888) (range_split z6_1904 z6_1920)))))))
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
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2423 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 2416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2423 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)) (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 (range_split z7_1328 z7_1344)))) (range_split (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 (range_split z7_1408 z7_1424))) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 (range_split z7_1488 z7_1504))))) (range_split (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648)))) (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 (range_split z7_1712 z7_1728))) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808)))))) (range_split (range_split (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 (range_split z7_1936 z7_1952)))) (range_split (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 (range_split z7_2016 z7_2032))) (range_split (range_split z7_2048 z7_2064) (range_split z7_2080 (range_split z7_2096 z7_2112))))) (range_split (range_split (range_split (range_split z7_2128 z7_2144) (range_split z7_2160 z7_2176)) (range_split (range_split z7_2192 z7_2208) (range_split z7_2224 (range_split z7_2240 z7_2256)))) (range_split (range_split (range_split z7_2272 z7_2288) (range_split z7_2304 (range_split z7_2320 z7_2336))) (range_split (range_split z7_2352 z7_2368) (range_split z7_2384 (range_split z7_2400 z7_2416))))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 519 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 519 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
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

def target (x : Fin 6 → Bool) : Bool := (18442054963165093647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128590__k11_aux

theorem PEqualNP.Outside.V_meta_128590__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442054963165093647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442054963165093647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128590__k11_aux.upper, PEqualNP.Outside.V_meta_128590__k11_aux.lower⟩
