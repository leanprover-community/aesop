module

public import Aesop.Rule.Name

public section

open Lean Lean.Meta

namespace Aesop

inductive RuleTerm
  | const (decl : Name)
  | term (term : Term)
  deriving Inhabited

instance : ToMessageData RuleTerm where
  toMessageData
    | .const decl => m!"{decl}"
    | .term tm => m!"{tm}"

/--
Copy `stx` without its source information. The raw value of an identifier is a
substring of the source file, so it is copied as well.

This is similar to the private function `Lean.detachSyntax` in
`Lean.Elab.RecAppSyntax`, which also removes the references to the source file
but keeps the positions, as synthetic source information. Here the positions must
go as well, since they change with any edit that moves the syntax.
-/
def eraseSourceInfo (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun
    | .ident _ rawVal val preresolved =>
      .ident .none rawVal.toString.toRawSubstring val preresolved
    | stx => stx.setInfo .none

inductive ElabRuleTerm
  | const (decl : Name)
  | term (term : Term) (expr : Expr)
  deriving Inhabited

namespace ElabRuleTerm

instance : ToMessageData ElabRuleTerm where
  toMessageData
    | .const decl => m!"{decl}"
    | .term tm _ => m!"{tm}"

def expr : ElabRuleTerm → MetaM Expr
  | const decl => mkConstWithFreshMVarLevels decl
  | term _ e => return e

def scope : ElabRuleTerm → ScopeName
  | const .. => .global
  | term .. => .local

def name : ElabRuleTerm → MetaM Name
  | const decl => return decl
  | term _ e => getRuleNameForExpr e

def toRuleTerm : ElabRuleTerm → RuleTerm
  | const decl => .const decl
  | term t _ => .term t

/-- `tm` has already been elaborated to `expr`, so its source information is no
longer needed. We erase it since the result can be stored in an `.olean` file. -/
def ofElaboratedTerm (tm : Term) (expr : Expr) : ElabRuleTerm :=
  if let some decl := expr.constName? then
    .const decl
  else
    .term ⟨eraseSourceInfo tm.raw⟩ expr

end Aesop.ElabRuleTerm
